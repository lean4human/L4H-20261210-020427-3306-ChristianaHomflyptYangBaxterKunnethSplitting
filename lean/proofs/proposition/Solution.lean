import Target

/-!
Disproof of the Künneth splitting conjecture for two letters.

Take `m = 2`, `A = {1}`, `B = {0}`. Suppose the retraction family `p` exists.

* The 3-letter chain `c = [001] + [011]` has boundary `q • e`, where `q = X^2 - 1` and
  `e = [11] - [00]`. Both words of `e` are block words (cutoffs 2 and 0), so `q • e` lies in the
  block subcomplex and `p 2` fixes it.
* Every 3-letter block word is `1…10…0`, and its boundary is `0`. So the boundary vanishes on
  the whole block subcomplex in degree 3.
* Hence `q • e = p 2 (∂ c) = ∂ (p 3 c) = 0`. Evaluating at `[11]` gives `q = 0`, but the
  coefficient of `X^2` in `q` is `1`.

The structure of this argument and the block-word reduction follow the frozen declaration
`D5.S3.HomologicalAlgebra.HomflyptYangBaxterKunnethSplittingRefutation.result` of
the-omega-institute/trureturing at commit 127a4c4469f9961df7d842b65d95551a569210a7
(Apache License 2.0). Changes: stated against this topic's frozen definitions, the degree-5 witness
there is replaced by the smaller degree-3 witness above, and the computations are split into
separate lemmas.
-/

/-- The word `11`. -/
def ch_u : Fin 2 → Fin 2 := ![1, 1]

/-- The word `00`. -/
def ch_v : Fin 2 → Fin 2 := ![0, 0]

/-- `e = [11] - [00]`. -/
noncomputable def ch_e : (Fin 2 → Fin 2) →₀ Polynomial ℤ :=
  Finsupp.single ch_u 1 - Finsupp.single ch_v 1

/-- `q = X^2 - 1`. -/
noncomputable def ch_q : Polynomial ℤ := Polynomial.X ^ 2 - 1

/-- The 3-letter chain whose boundary is `q • e`. -/
noncomputable def ch_c : (Fin 3 → Fin 2) →₀ Polynomial ℤ :=
  Finsupp.single ![(0 : Fin 2), 0, 1] (1 : Polynomial ℤ) +
    Finsupp.single ![(0 : Fin 2), 1, 1] (1 : Polynomial ℤ)

theorem ch_hd : HomflyptKunneth.differential 2 3 ch_c = ch_q • ch_e := by
  simp only [ch_c, map_add, HomflyptKunneth.differential,
    HomflyptKunneth.leftFace, HomflyptKunneth.rightFace, Fin.sum_univ_succ, Fin.sum_univ_zero]
  apply Finsupp.ext
  intro w
  simp [HomflyptKunneth.leftMove.eq_def, HomflyptKunneth.rightMove.eq_def,
    HomflyptKunneth.normalizedR, Finsupp.linearCombination_single, Fin.rev, ch_e, ch_q]
  fin_cases w <;> simp +decide [Finsupp.single_apply, Matrix.vecTail, ch_u, ch_v]
  all_goals ring

/-- The 3-letter block word with cutoff `k`: `1` before position `k`, `0` from there on. -/
def ch_blk (k : ℕ) : Fin 3 → Fin 2 := fun j => if j.val < k then 1 else 0

theorem ch_hz_gen (k : Fin 4) :
    HomflyptKunneth.differential 2 3 (Finsupp.single (ch_blk k.val) (1 : Polynomial ℤ)) = 0 := by
  fin_cases k <;>
    simp only [ch_blk, HomflyptKunneth.differential, HomflyptKunneth.leftFace,
      HomflyptKunneth.rightFace, Fin.sum_univ_succ, Fin.sum_univ_zero]
  all_goals
    simp [Finsupp.linearCombination_single, HomflyptKunneth.leftMove.eq_def,
      HomflyptKunneth.rightMove.eq_def, HomflyptKunneth.normalizedR, Fin.rev]
    apply Finsupp.ext
    intro z
    fin_cases z <;> simp +decide [Finsupp.single_apply, Matrix.vecTail]

/-- The boundary vanishes on the degree-3 block subcomplex. -/
theorem ch_hz (x : (Fin 3 → Fin 2) →₀ Polynomial ℤ)
    (hx : x ∈ Finsupp.supported (Polynomial ℤ) (Polynomial ℤ)
      {w : Fin 3 → Fin 2 | HomflyptKunneth.blockWord 2 {1} {0} 3 w}) :
    HomflyptKunneth.differential 2 3 x = 0 := by
  classical
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, ⟨i, hA, hB⟩, rfl⟩ := hy
    have hw : w = ch_blk i.val := by
      funext j
      by_cases hj : j.val < i.val
      · have hjA := hA j hj
        simpa [ch_blk, hj] using hjA
      · have hjB := hB j (by omega)
        simpa [ch_blk, hj] using hjB
    rw [hw]
    exact ch_hz_gen i
  | zero => exact map_zero _
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul a x _ hx => simp [map_smul, hx]

theorem ch_hu : HomflyptKunneth.blockWord 2 {1} {0} 2 ch_u := by
  refine ⟨2, ?_, ?_⟩ <;> intro j hj <;> fin_cases j <;> simp_all [ch_u]

theorem ch_hv : HomflyptKunneth.blockWord 2 {1} {0} 2 ch_v := by
  refine ⟨0, ?_, ?_⟩ <;> intro j hj <;> fin_cases j <;> simp_all [ch_v]

theorem ch_q_ne : ch_q ≠ 0 := by
  have hc2 : ch_q.coeff 2 = 1 := by
    simp [ch_q, Polynomial.coeff_one]
  intro hq
  rw [hq, Polynomial.coeff_zero] at hc2
  exact zero_ne_one hc2

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  obtain ⟨p, hp, hc⟩ := h 2 {1} {0} (by decide) (by decide)
  have he : ch_e ∈ Finsupp.supported (Polynomial ℤ) (Polynomial ℤ)
      {w : Fin 2 → Fin 2 | HomflyptKunneth.blockWord 2 {1} {0} 2 w} :=
    Submodule.sub_mem _ (Finsupp.single_mem_supported (Polynomial ℤ) 1 ch_hu)
      (Finsupp.single_mem_supported (Polynomial ℤ) 1 ch_hv)
  have hqe : ch_q • ch_e ∈ Finsupp.supported (Polynomial ℤ) (Polynomial ℤ)
      {w : Fin 2 → Fin 2 | HomflyptKunneth.blockWord 2 {1} {0} 2 w} :=
    Submodule.smul_mem _ ch_q he
  have hfixed : (p 2 (ch_q • ch_e) : (Fin 2 → Fin 2) →₀ Polynomial ℤ) = ch_q • ch_e := by
    have hh := LinearMap.congr_fun (hp 2) ⟨ch_q • ch_e, hqe⟩
    exact congrArg Subtype.val hh
  have hzero : ch_q • ch_e = 0 := by
    rw [← hfixed, ← ch_hd, hc 2 ch_c]
    exact ch_hz _ (p 3 ch_c).property
  have hq : ch_q = 0 := by
    have hh := congrArg (fun x : (Fin 2 → Fin 2) →₀ Polynomial ℤ => x ch_u) hzero
    simpa +decide [ch_e, ch_u, ch_v, Finsupp.single_apply] using hh
  exact ch_q_ne hq
