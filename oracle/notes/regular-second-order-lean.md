# Lean: second order for regular histograms

The [selector map](regular-results.md) lists the exact hypotheses and benchmarks for each rule. The [aggregation guide](../lean/RegularSecond/Aggregate/README.md) covers the frozen empirical selectors, including the eight-phase search. The [sharpness guide](../lean/RegularSecond/Counter/README.md) explains the examples below (S).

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
- These threshold theorems give orders. The constant under (S) and $T_{1/4}$ is proved below. At $H^{3/2}$ and $T_{1/6}$ the endpoint constant is a [paper result](regular-second-order-tails.md).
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

## Done: the constant and the ranking, on $[0,1]$

Both are proved with no hypothesis left and only the standard axioms. The statements are in [GoalsUnit](../lean/RegularSecond/GoalsUnit.lean), which a human should read too. $f$ is a nonuniform density in $H^1[0,1]$ under (S), so kinks and $f(0)>0$ are allowed.

- [`hindsight_unit`](../lean/RegularSecond/Noise/Main.lean): $\Gamma_n/\gamma_n\to1$, where $\Gamma_n$ is the least risk over all $m\ge1$ minus the expectation of the least loss over all $m\ge1$.
- [`ranking_unit`](../lean/RegularSecond/Noise/Main.lean): for every lag rule $sT_0-2\sum_{l\le K}a_lS_l+\beta\frac mn$ with positive slope in the risk, every minimizer over the menu has $(\inf M-L)/\gamma_n\to\rho$ in probability, with $\rho$ as in (1) of [regular-ranking.md](regular-ranking.md). Biased cross-validation is such a rule with $\rho=3/\sqrt{10}$ (`bcv_rule`, `bcv_share`).
- [`share_le`, `bestWeights_share`, `bestWeights_rule`](../lean/RegularSecond/Select/Weights.lean): the best weights with $K$ lags and total weight $0$.

| Part | Folder |
|---|---|
| Lemma 1: maxima of linear plus quadratic Gaussian forms | [`Maxima`](../lean/RegularSecond/Maxima/Main.lean) |
| Bias under (S), means of the lag criteria, localization, the ellipse argument, best weights | [`Select`](../lean/RegularSecond/Select/Interface.lean) |
| Noise: bounds on the menu, Gaussian replacement with the [vendored KMT theorem](../../vendor/kmt/README.md), covariances | [`Noise`](../lean/RegularSecond/Noise/Main.lean) |

The proof uses neither comparison theorems for Gaussian maxima nor the Giné-Latała-Zinn inequality. The simplifications are in section 11 of [regular-ranking.md](regular-ranking.md).

**Not covered.** Criteria with an estimate $\hat B$ (such as the energy rule with a separate estimate of $A$), growing $K$, the spline rules, plug-in rules, expected loss of the rules, optimality among position-dependent weights, and $\mathbb R$ and $[0,\infty)$. Least squares cross-validation is covered as $\frac{2m}n-T_0$, which differs from the exact criterion by $O_p(1/n)$ up to logs and a term free of $m$.

## Done: all of $H^1[0,1]$, and the exact choice

Statements in [GoalsFormula](../lean/RegularSecond/GoalsFormula.lean), as definitions, so nothing is claimed there. The proofs use only the standard axioms, as [RegularSecondCheck](../lean/RegularSecondCheck.lean) shows. The paper proofs are [regular-formula.md](regular-formula.md) and [regular-exact.md](regular-exact.md).

| Goal | Content | Folder | Status |
|---|---|---|---|
| `FormulaUnit` | $\Gamma_n/\gamma_n=\Phi_n+o(1)$ for every nonuniform $f\in H^1[0,1]$, also in $L^1$ | [`Formula`](../lean/RegularSecond/Formula/Main.lean) | **proved**: `formula_unit` |
| `LimitPointsUnit` | $\limsup\le2/\sqrt3$, and one $f$ whose limit points are $[0,2/\sqrt3]$ | [`Values`](../lean/RegularSecond/Values/Main.lean) | **proved**: `limit_points_unit` |
| `GapUnit` | best and second best loss are not closer than $\epsilon\sqrt{m_0}/(n\sqrt{\log n})$ except with probability $C\epsilon$, in $H^1$ | [`Gap`](../lean/RegularSecond/Gap/Interface.lean) | **proved**: `gap_unit` |
| Proposition D | a realized share below one rules out exact recovery, including for fixed-lag scores | [`Share`](../lean/RegularSecond/Noise/Share.lean) | **proved** by `exact_failure_of_share_lt_one`, `exact_failure_lag`, `exact_failure_bcv` and `exact_failure_ls_leading` |
| `ExactChoiceUnit` | under (S) the spline rule finds the hindsight choice with probability tending to $1$ | [`Spline`](../lean/RegularSecond/Spline/Main.lean) | **proved**: `exact_choice_unit` |
| Sobolev sharpness | one density in every $H^s$, $1\le s<3/2$, with $\Gamma_n/\gamma_n\to0$ along a subsequence | [Unit](../lean/RegularSecond/Counter/Unit.lean) | **proved** by `Counter.sharp_unit` |
| Theorem E | on one subsequence the normalized gain vanishes, the winners agree with probability tending to one, and the plain spline's normalized regret diverges in probability | [Failure](../lean/RegularSecond/Counter/Failure.lean) | **proved** by `Counter.spline_sharp` |

**Scope of the examples.** For each fixed $c>0$ the spline example has $f\ge1/2$. Its slope satisfies the intrinsic Gagliardo condition at every order $0<\sigma<1/2$, is Hölder of every such order, and has $L^2$ translation modulus $O(\sqrt h\log(1/h))$. It fails (S). The probability bound allows any score minimizer to come within $M\gamma_n$ of the least loss over all positive integers, for any fixed $M\ge0$. Taking $M=0$ includes favorable tie-breaking.

**Not covered.** The sharper upper constant $\sqrt{\frac23(3-s)}$ in [regular-formula.md](regular-formula.md), the faster-than-every-power decay in [P6](regular-second-order.md), the rates $n^{-1/7}$ and $n^{-c}$ and Theorem C in [regular-exact.md](regular-exact.md) remain on paper.

## Done: the line and the half-line

Statements in [GoalsLine](../lean/RegularSecond/GoalsLine.lean) and [GoalsLineExact](../lean/RegularSecond/GoalsLineExact.lean), as definitions, so nothing is claimed there. All are proved with no hypothesis left and only the standard axioms. A human should read those two files. The paper proofs are [regular-formula-line.md](regular-formula-line.md) and [regular-exact-line.md](regular-exact-line.md).

| Goal | Content, on $\mathbb R$ (fixed and free origin) and $[0,\infty)$ | Folder | Status |
|---|---|---|---|
| `FormulaLine` | $\Gamma_n/\gamma_n=\Phi_n+o(1)$ with a log-moment of order $\frac14$. The lower bound and the integer menu need none | [`LineFormula`](../lean/RegularSecond/LineFormula/Main.lean) | **proved**: `formula_line` |
| `HindsightLine` | under (S) the ratio tends to $1$, with $T_{1/4}$ for continuous grids and no tail condition for anchored integers | [`LineFormula`](../lean/RegularSecond/LineFormula/Hindsight.lean) | **proved**: `hindsight_line` |
| `LimitPointsLine` | limit points lie in $[0,2/\sqrt3]$ under $T_{1/4}$ for continuous grids and without a tail condition for anchored integers. Some densities fill the interval for continuous grids | [`LineValues`](../lean/RegularSecond/LineValues/Main.lean) | **proved**: `limit_points_line` |
| Sobolev sharpness | a common compactly supported density in every $H^s$, $1\le s<3/2$, with zero as a subsequential limit for each standard family including anchored integers | [Line](../lean/RegularSecond/Counter/Line.lean) | **proved** by `Counter.sharp_line` |
| `GapLine` | near ties are neighbours, no tail condition | [`LineGap`](../lean/RegularSecond/LineGap/Main.lean) | **proved**: `gap_line` |
| Theorem 4(a,b) | nested menu bound and comparison of integer and continuous hindsight under (S) and $T_{1/4}$ | [`Menus`](../lean/RegularSecond/LineFormula/Menus.lean) | **proved** by `nested_menu_value`, `menu_comparison` and `integer_menu_hindsight` |
| Proposition 5 | heavy-tail examples defeat every deterministic polynomial list of grids | [`Lists`](../lean/RegularSecond/Sharp/Lists.lean) | **proved** by `polynomial_lists_half` and `polynomial_lists` |
| `ExactChoiceLine` | under (S) the spline rule finds hindsight over all positive integers with an edge at zero. The plain score also assumes $f'\in L^1$ or $T_{1/2}$. The off-diagonal score needs neither | [`LineSpline`](../lean/RegularSecond/LineSpline/Main.lean) | **proved**: `exact_choice_line` |

The [line example](../lean/RegularSecond/Counter/Line.lean) has a finite full-line Gagliardo integral for its derivative at every order $0<\sigma<1/2$. Lean proves failure of (S) separately on each domain. The stronger $o(\sqrt{m_0}/n)$ estimate in [Q8](regular-second-order-line.md) remains on paper.

**Not covered.** From [regular-formula-line.md](regular-formula-line.md): Proposition 2 (no tail condition) and Theorem 4(c,d). For varying families the expected comparison in 4(a) assumes the two gain formulas. Lean supplies these for the standard families under $T_{1/4}$. From [regular-exact-line.md](regular-exact-line.md): uniformity in $\epsilon$ in Theorem 1, Proposition 3, and Theorem 4 (the rule over all grids).

## Also open

The general order $\frac1{4\sigma}$ in $H^\sigma$ has a [paper proof](regular-second-order-tails.md) only. The parts listed under "Not covered" are on paper only.
