# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An upper bound of four for consecutive signed rooted forest counts

## Original statement

    Does the following bound hold for every integer $n\ge 2$?
    
    $$\frac{f_n}{f_{n-1}}\le 4.$$

## Source or original work

    Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park. On the Enumeration of Fano Bott Manifolds. arXiv version one, 2021. Question Four dot Five, page seven, upper bound for the forest ratios.

## Definitions and assumptions

    For each integer $k\ge 0$, consider rooted forests on $\{1,\ldots,k\}$ with one root per component and a sign $+$ or $-$ on each edge. Take equivalence classes under isomorphisms preserving roots and edge signs and the operation that reverses all signs on edges from a chosen vertex to its children at once. Let $f_k$ count these classes, with $f_0=1$ for the empty forest. The forest of $k$ isolated roots gives $f_k>0$, so each denominator is positive.

## Source attribution

Authors: Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, Seonjeong Park

Location: Question Four dot Five, page seven, upper bound for the forest ratios.

Cho, Lee, Masuda, and Park posed the forest ratio bound in their 2021 preprint. Eunmi Kim and Seonjeong Park proved the bound for every index in their 2026 preprint, using both parts of Theorem One dot Two and the initial forest ratio recorded in the introduction.

Previous manuscript commit: `f3449c229dbd9f08eacd663fca599a3a62e05340`

## 中文题面

对每个整数 $n\ge 2$，以下不等式是否成立？

$$\frac{f_n}{f_{n-1}}\le 4.$$
