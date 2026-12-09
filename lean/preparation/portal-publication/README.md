# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nathanson’s least coordinate bound for ordinary h-fold sumsets

## Original statement

    For each pair of positive integers $h,k$, compute the least integer $N(h,k)$ such that every ordinary $h$-fold sumset size attained by an integer set of size $k$ is attained by a set of size $k$ inside $[0,N(h,k)]$.
    
    For $h,k\ge 2$, set $U=4(4h)^{k-1}-1$ and, for each integer $j\ge0$, compute the finite set
    $$
    S_j(h,k)=\{|hB|\mid B\subseteq[0,j]\cap\mathbb Z,\ |B|=k\}.
    $$
    Prove that the exact least endpoint is
    $$
    N(h,k)=\sum_{j=0}^{U-1}\mathbf{1}_{S_j(h,k)\ne S_U(h,k)}.
    $$
    For $h=1$ or $k=1$, prove $N(h,k)=k-1$. The computed endpoint must admit realizations of all attainable sizes, and every smaller endpoint must miss at least one of them.

## Source or original work

    Melvyn B. Nathanson, Problems in additive number theory, VI: Sizes of sumsets of finite sets, arXiv:2411.02365v5 (2025), DOI 10.1007/s10474-025-01559-7. §2, Problem 2, p. 4, second sentence and the preceding paragraph. Restated with h,k ≥ 2 in Melvyn B. Nathanson, Diversity, equity, and inclusion for problems in additive number theory, arXiv:2603.15556v4 (2026), §7, Problem 6, p. 6, second sentence and the preceding paragraph. The finite counting rule follows from Theorem 7 on the same page.

## Definitions and assumptions

    Here $hA=\{a_1+\cdots+a_h\mid a_1,\ldots,a_h\in A\}$ allows repeated summands. Cardinality counts distinct sums. Both interval endpoints are included. Each attainable size may use a different realizing set. Any valid endpoint is nonnegative since $k$ is positive. The indicator is $1$ when its subscript condition holds and $0$ otherwise.
