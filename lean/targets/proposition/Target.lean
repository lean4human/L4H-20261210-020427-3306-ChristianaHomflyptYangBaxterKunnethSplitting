import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin

noncomputable def HomflyptKunneth.normalizedR (m : ℕ) (a b : Fin m) : (Fin m × Fin m) →₀ Polynomial ℤ :=
  if a ≥ b then Finsupp.single (b, a) 1
  else Finsupp.single (a, b) (1-Polynomial.X) + Finsupp.single (b, a) Polynomial.X

noncomputable def HomflyptKunneth.leftMove {m n : ℕ} (w : (Fin (n+1) → Fin m)) (i : Fin (n+1)) :
    (Fin n → Fin m) →₀ Polynomial ℤ :=
  match i with
  | ⟨0, _⟩ => Finsupp.single (Matrix.vecTail w) 1
  | ⟨k+1, h⟩ =>
      let j : Fin n := ⟨k, Nat.lt_of_succ_lt_succ h⟩
      let jp : Fin (n+1) := j.castSucc
      let jq : Fin (n+1) := j.succ
      Finsupp.linearCombination (Polynomial ℤ) (fun ab =>
        HomflyptKunneth.leftMove (Function.update (Function.update w j.castSucc ab.1) j.succ ab.2) j.castSucc)
        (HomflyptKunneth.normalizedR m (w jp) (w jq))

noncomputable def HomflyptKunneth.rightMove {m n : ℕ} (w : (Fin (n+1) → Fin m)) (i : Fin (n+1)) :
    (Fin n → Fin m) →₀ Polynomial ℤ :=
  match i with
  | ⟨0, _⟩ => Finsupp.single (fun j : Fin n => w j.castSucc) 1
  | ⟨k+1, h⟩ =>
      let j : Fin n := (⟨k, Nat.lt_of_succ_lt_succ h⟩ : Fin n).rev
      let jp : Fin (n+1) := j.castSucc
      let jq : Fin (n+1) := j.succ
      let next : Fin (n+1) := ⟨k, by omega⟩
      Finsupp.linearCombination (Polynomial ℤ) (fun ab =>
        HomflyptKunneth.rightMove (Function.update (Function.update w j.castSucc ab.1) j.succ ab.2) next)
        (HomflyptKunneth.normalizedR m (w jp) (w jq))

/-- The left face moves position i to the left wall and deletes the first letter. -/
noncomputable def HomflyptKunneth.leftFace (m n : ℕ) (i : Fin (n+1)) :
    ((Fin (n+1) → Fin m) →₀ Polynomial ℤ) →ₗ[Polynomial ℤ] ((Fin n → Fin m) →₀ Polynomial ℤ) :=
  Finsupp.linearCombination (Polynomial ℤ) (fun w => HomflyptKunneth.leftMove w i)

/-- The right face moves position i to the right wall and deletes the last letter. -/
noncomputable def HomflyptKunneth.rightFace (m n : ℕ) (i : Fin (n+1)) :
    ((Fin (n+1) → Fin m) →₀ Polynomial ℤ) →ₗ[Polynomial ℤ] ((Fin n → Fin m) →₀ Polynomial ℤ) :=
  Finsupp.linearCombination (Polynomial ℤ) (fun w => HomflyptKunneth.rightMove w i.rev)

/-- The alternating difference of the two faces, with the paper's one-based signs. -/
noncomputable def HomflyptKunneth.differential : (m n : ℕ) →
    ((Fin n → Fin m) →₀ Polynomial ℤ) →ₗ[Polynomial ℤ] ((Fin (n-1) → Fin m) →₀ Polynomial ℤ)
  | _, 0 => 0
  | m, n+1 => ∑ i : Fin (n+1), ((-1 : Polynomial ℤ) ^ (i.val+1)) •
      (HomflyptKunneth.leftFace m n i - HomflyptKunneth.rightFace m n i)

/-- Definition 5.4 permits every cutoff, including an empty prefix or suffix. -/
def HomflyptKunneth.blockWord (m : ℕ) (A B : Finset (Fin m)) (n : ℕ) (w : Fin n → Fin m) : Prop :=
  ∃ i : Fin (n+1), (∀ j : Fin n, j.val < i.val → w j ∈ A) ∧
    (∀ j : Fin n, i.val ≤ j.val → w j ∈ B)

/-- A linear retraction in every degree, commuting with the boundary after inclusion.
The second equality is the chain-map equality for the restricted differential, expressed
in the ambient module through its injective subtype map. -/
def HomflyptKunneth.splits (m : ℕ) (A B : Finset (Fin m)) : Prop :=
  ∃ p : ∀ n, ((Fin n → Fin m) →₀ Polynomial ℤ) →ₗ[Polynomial ℤ]
      (Finsupp.supported (Polynomial ℤ) (Polynomial ℤ)
        {w : Fin n → Fin m | HomflyptKunneth.blockWord m A B n w}),
    (∀ n, (p n).comp
      ((Finsupp.supported (Polynomial ℤ) (Polynomial ℤ)
        {w : Fin n → Fin m | HomflyptKunneth.blockWord m A B n w})).subtype = LinearMap.id) ∧
    (∀ n (c : (Fin (n+1) → Fin m) →₀ Polynomial ℤ),
      (p n (HomflyptKunneth.differential m (n+1) c) : (Fin n → Fin m) →₀ Polynomial ℤ) =
        HomflyptKunneth.differential m (n+1) (p (n+1) c : (Fin (n+1) → Fin m) →₀ Polynomial ℤ))

/-- Christiana et al., arXiv:2502.20659v1, Conjecture 5.6. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (A B : Finset (Fin m)), A ∪ B = Finset.univ →
    (∀ a ∈ A, ∀ b ∈ B, b ≤ a) → HomflyptKunneth.splits m A B
