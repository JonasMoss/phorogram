# Lean: second order for regular histograms

Paper proofs: [unit interval](regular-second-order.md) and [line](regular-second-order-line.md). Library: [RegularSecond](../lean/RegularSecond.lean). One set of definitions serves $\mathbb R$, $[0,\infty)$ and $[0,1]$, since a density on a smaller domain is a density on $\mathbb R$ that vanishes elsewhere.

## Done: the tail thresholds

All four statements are proved, with no hypothesis left and only the axioms `propext`, `Classical.choice` and `Quot.sound` ([check file](../lean/RegularSecondCheck.lean)). $\Gamma_n$ is the gain of the best grid in hindsight over the best grid fixed in advance, for grids with free origin and with origin $0$.

| Statement | Lean |
|---|---|
| $f\in H^1(\mathbb R)$, $\mathbb E(\log^+\lvert X\rvert)^{1/4}<\infty$: $\Gamma_n\le Cn^{-5/6}\sqrt{\log n}$ | [threshold_upper](../lean/RegularSecond/Upper/Threshold.lean) |
| For $\theta<\frac14$ some $f\in H^1$ with $\mathbb E(\log^+\lvert X\rvert)^\theta<\infty$ has $\Gamma_n\ge n^{-5/6+c}$ | [threshold_sharp](../lean/RegularSecond/Sharp/Moment.lean) |
| The first statement with $H^{3/2}$ and $\frac16$ | [threshold_upper_half](../lean/RegularSecond/Half/Main.lean) |
| The second statement with $H^{3/2}$ and $\frac16$ | [threshold_sharp_half](../lean/RegularSecond/Sharp/Half.lean) |

The statements are in [Goals](../lean/RegularSecond/Goals.lean) and [GoalsHalf](../lean/RegularSecond/GoalsHalf.lean). That the best loss is measurable is part of each. A human should read those two files and [Basic](../lean/RegularSecond/Basic.lean).

**Not covered.**
- The constants, that is $\Gamma_n/\gamma_n\to1$ and $2/\sqrt3$.
- Densities on $[0,\infty)$ with $f(0)>0$. On $[0,1]$ the tail condition is empty.
- $H^\sigma$ for other $\sigma$.

Build and check:

```sh
lake build RegularSecond
lake env lean oracle/lean/RegularSecondCheck.lean
```

### The proofs are shorter than on paper

**No localization of $h$ is needed for the order.** Let $g_\lambda(N)=N-(N-\lambda)^2$. Since $\sum N_j=n$,
$$L(G)\ge M(G)-\frac1{n^2h}\sum_jg_{\lambda_j}(N_j)\quad\text{for every grid},\qquad g_\lambda(N)\le2\lambda.$$
For $h\ge n^{-1/6}$ this gives $L\ge M-2n^{-5/6}$ at once. For $h<H=cn^{-1/3}$ merge successive bins into a grid $G'$ with $h'\in[H,2H]$. Then
$$L(G)\ge\|\hat f_{G'}-f_{G'}\|^2=\frac1{nh'}-\frac1{n^2h'}\sum_jg_{\lambda'_j}(N'_j),$$
which exceeds $\inf M$ for small $c$. So the noise is bounded only for $H\le h\le n^{-1/6}$, and nothing is needed about the bias except $\inf M\le Cn^{-2/3}$.

**One fixed rule for large pieces in $H^1$.** Let piece $i$ have peak $\varphi$, mass $P$ and energy $e$. Put $x=\sqrt{\varphi P}$, $\ell=\log(|i|+2)$ and $z=\ell^{1/4}P+e$. Then $\varphi^3\le8Pe$ gives $\ell x^6\le8z^5$, and $\sum z<\infty$ is the log-moment. Call the piece large if $x\ell\ge1$. Large pieces have $x\le2z$, so their sum over the whole line is finite. Small pieces have $\ell x^2\le2z$. No Hölder, no ranking of pieces, and the rule does not depend on $n$.

**$H^{3/2}$.** Only $\varphi_i\le\frac32\sqrt{P_ia_i}$ is needed. It follows from the second difference of $f$ at one point, without Fourier transform or interpolation. In the far rest the gain is at most $\frac{2\varphi}n$ times the number of observations there, for every grid.

**The counterexample.** The bumps are $30t^2(1-t)^2$ at powers of two, $x_j=2^{e_j}$. Then $1/h=1/h^*+\sum_{k\in F}\frac1{2x_k}$ moves exactly the bumps in $F$ by half a bin, since $x_j/(2x_k)$ is an integer for $k<j$. All $2^K$ grids are fixed in advance, nothing has to be restored, and the origin does not move. The bias changes by $O(h^3)$ per bump, by comparing pairs of points, with no aliasing. The noise is bounded below with random signs and Khintchine's inequality.

## In progress: the constant and the ranking, on $[0,1]$

Statements in [GoalsUnit](../lean/RegularSecond/GoalsUnit.lean), as definitions, so nothing is claimed there. $[0,1]$ comes first since it has no far tail.

- `HindsightUnit`: $\Gamma_n/\gamma_n\to1$ under (S).
- `RankingUnit`: every minimizer of a lag criterion has $(\inf M-L)/\gamma_n\to\rho$ in probability. That biased cross-validation is such a rule with $\rho=3/\sqrt{10}$ is already checked (`bcv_rule`, `bcv_share`).

The paper proof is [regular-ranking.md](regular-ranking.md). KMT is [vendored](../../vendor/kmt/README.md). For the maximum of nearly Gaussian quadratic forms Lemma 1 there needs only moment generating functions, a second moment and Gaussian concentration, so the comparison theorems (Koike, Sudakov-Fernique) are not needed.

| Part | Folder | Status |
|---|---|---|
| Lemma 1: maxima of linear plus quadratic Gaussian forms | [`Maxima`](../lean/RegularSecond/Maxima/Main.lean) | **proved**: `maximaUpper`, `maximaLower`, and the versions for sequences |
| Bias under (S), means of the lag criteria, localization, the ellipse argument, best weights | [`Select`](../lean/RegularSecond/Select/Interface.lean) | **proved**. Both goals follow from the statement `NoiseFacts` alone: `hindsight_unit_of_noise`, `ranking_unit_of_noise`. Theorem 3(a) is `share_le`, `bestWeights_share`, `bestWeights_rule` |
| Noise: bounds on the menu, Gaussian replacement, covariances | `Noise` | in progress. Its target is `NoiseFacts` |

## Also open

The general order $\frac1{4\sigma}$ in $H^\sigma$ has a [paper proof](regular-second-order-tails.md) only. So has the [ranking of rules](regular-ranking.md).
