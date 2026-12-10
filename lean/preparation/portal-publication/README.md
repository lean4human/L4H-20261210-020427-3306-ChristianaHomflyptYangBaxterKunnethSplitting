# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Christiana et al., Conjecture 5.6 on splitting the HOMFLYPT Yang–Baxter Künneth subcomplex

## Original statement

    For each $m\ge 0$, let $X^{(m)}=\{v_1<\cdots<v_m\}$ and $k=\mathbb{Z}[t]$, where $t=y^2$. In degree $n\ge 0$, let $C_n^m$ be the free $k$-module on length-$n$ words in $X^{(m)}$. On a pair of letters, the normalized HOMFLYPT Yang–Baxter operator is
    
    $$
    R^{(m)}(a,b)=
    \begin{cases}
    (b,a), & a\ge b,\\
    (1-t)(a,b)+t(b,a), & a<b.
    \end{cases}
    $$
    
    The face $d_i^\ell$ applies $R^{(m)}$ to adjacent pairs successively at positions $(i-1,i),\ldots,(1,2)$ and then deletes the first letter in each summand. The face $d_i^r$ applies it successively at positions $(i,i+1),\ldots,(n-1,n)$ and then deletes the last letter. At $i=1$ for the left face and at $i=n$ for the right face, only the deletion is performed. Extend these maps $k$-linearly and set $\partial_n=\sum_{i=1}^n(-1)^i(d_i^\ell-d_i^r)$ for $n\ge1$, with $\partial_0=0$.
    
    For every pair of subsets $A,B\subseteq X^{(m)}$ with $A\cup B=X^{(m)}$ and $a\ge b$ for every $a\in A$, $b\in B$, let $C_n^{(m,A,B)}$ be spanned by the words $(a_1,\ldots,a_n)$ that admit a cutoff $0\le j\le n$ with $a_1,\ldots,a_j\in A$ and $a_{j+1},\ldots,a_n\in B$. These modules form a subcomplex with the restricted differential.
    
    Does the short exact sequence
    
    $$
    0\longrightarrow C_\bullet^{(m,A,B)}
    \longrightarrow C_\bullet^m
    \longrightarrow C_\bullet^m/C_\bullet^{(m,A,B)}
    \longrightarrow 0
    $$
    
    split as a sequence of chain complexes for every $m$ and every such $A,B$? Equivalently, does its inclusion $\iota$ admit a $k$-linear chain map retraction $p$ with $p_n\iota_n=\operatorname{id}$ in every degree?

## Source or original work

    Anthony Christiana, Ben Clingenpeel, Huizheng Guo, Jinseok Oh, Józef H. Przytycki, Xiao Wang, Hongdae Yun, Low Dimensional Homology of the Yang-Baxter Operators Yielding the HOMFLYPT Polynomial, arXiv:2502.20659v1 (28 February 2025). §5.1, p. 18, Conjecture 5.6. Definition 5.4 specifies the block words and Proposition 5.5(1) establishes the subcomplex.

## Definitions and assumptions

    Work over $k=\mathbb{Z}[t]$ with $t=y^2$. The ordered alphabet has size $m$. The subsets $A$ and $B$ cover $X^{(m)}$, and $a\ge b$ for all $a\in A$ and $b\in B$.
