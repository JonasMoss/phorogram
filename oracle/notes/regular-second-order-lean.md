# Lean plan: second order for regular histograms

Paper proofs: [unit interval](regular-second-order.md) and [line](regular-second-order-line.md). Library: [RegularSecond](../lean/RegularSecond.lean). One set of definitions serves $\mathbb R$, $[0,\infty)$ and $[0,1]$, since a density on a smaller domain is a density on $\mathbb R$ that vanishes elsewhere.

## Stage 1: the tail threshold

Statements in [Goals](../lean/RegularSecond/Goals.lean), as definitions, so nothing is claimed there.

- `ThresholdUpper`: if $f\in H^1$ and $\mathbb E(\log^+|X|)^{1/4}<\infty$, then $\Gamma_n\le Cn^{-5/6}\sqrt{\log n}$.
- `ThresholdSharp`: for every $\theta<\frac14$ some $f\in H^1$ with $\mathbb E(\log^+|X|)^\theta<\infty$ has $\Gamma_n\ge n^{-5/6+c}$.

Both are stated for densities in $H^1(\mathbb R)$. That includes densities on $[0,\infty)$ with $f(0)=0$, and the example in `ThresholdSharp` is one. The version of the upper bound with a jump at $0$ is still to be stated. On $[0,1]$ the tail condition is empty.

This stage gives up the constant. It then needs only the one-sided bound: $\inf M-L(G)\le-D(G)$ for every grid. No KMT, no two-sided chaos bound and no comparison of maxima.

| Step | Paper | Status |
|---|---|---|
| Definitions | Setting | [Basic](../lean/RegularSecond/Basic.lean) |
| Lower tail of sums of nonnegative variables | Q3 | proved, [LowerTail](../lean/RegularSecond/LowerTail.lean) |
| Few large and many small pieces, Hölder | Q3 | proved, [Pieces](../lean/RegularSecond/Pieces.lean) |
| Gagliardo-Nirenberg on a unit piece | Q3 | open |
| Risk identity $M=\|f-f_G\|^2+\frac1{nh}-\frac1h\sum p_j^2/n$ | Q1 | open |
| Poisson counts, conditioning on the total, list bound | Q3 | open |
| From all grids to a list | Q3 | open |
| Shells and summation | Q3 | open |
| Very small and very large $h$ | Q4 | open |
| Measurability of the best loss | Q3 | open |
| The bumps, free phases, gain per bump | Q9 | open |

## Stage 2: the constant

$\Gamma_n/\gamma_n\to1$ under (S), and the pilot rule. This needs KMT, which is [vendored](../../vendor/kmt/README.md), and a lower bound for the maximum of nearly Gaussian quadratic forms. The paper cites Koike 2019 for the latter. That and Sudakov-Fernique are not in Mathlib, so this is the hardest part.

## Stage 3: $H^{3/2}$

There is now a [paper proof](regular-second-order-tails.md) that the order is $\frac1{4\sigma}$ in $H^\sigma$, so $\frac16$ in $H^{3/2}$, endpoint included. Statements in [GoalsHalf](../lean/RegularSecond/GoalsHalf.lean), again only as definitions. Pieces enter only through $x_i\le CP_i^{1-\alpha}a_i^\alpha$, $\varphi_i\le CP_i^{1-2\alpha}a_i^{2\alpha}$ and $\sum a_i^2<\infty$, with $\alpha=\frac1{1+2\sigma}$. So the probability part can be one theorem with parameter $\alpha$, and $H^1$ and $H^{3/2}$ special cases of it.
