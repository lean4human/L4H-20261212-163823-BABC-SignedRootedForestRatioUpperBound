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
