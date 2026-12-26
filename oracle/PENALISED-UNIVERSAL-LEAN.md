# Sharp optimality over deterministic nonnegative prices

[FastOptimum.lean](lean/Penalised/FastOptimum.lean) and
[FastUniversal.lean](lean/Penalised/FastUniversal.lean) close the
half-price case and the comparison over all deterministic prices.
The namespace is `OracleCount.Penalised.Extreme.Fast`.

## Theorem

Use the iid laws and [positive-density Model assumptions](PENALISED-SELECTION-LEAN.md#assumptions-in-lean).
Fix the fitting power $α≥0$, evaluation power $γ≥0$ and minimum widths
$w_n>0$ eventually. Suppose $nw_n/\log n→∞$ and write

$$
L_n=2\log(n^{-1/3}/w_n)→∞,\qquad d_n=(n/L_n)^{1/3},\qquad
C_γ=\frac{1}{2\sqrt[3]{6}}\int_0^1 f^γ(g^2/f)^{1/3}.
$$

Let the deterministic price be $p_n L_n$ with $p_n≥0$ eventually.
Take any almost sure one-unit near-maximizer of the
[empirical criterion](PENALISED-SELECTION-LEAN.md#theorem) on each sufficiently large row.
Evaluate the resulting histogram $H_n$ after mixing with uniform density,
$H'_n=(1-ε_n)H_n+ε_n$. For $γ>0$ allow any $ε_n∈[0,1]$ eventually with
$d_n^2 ε_n→0$, including zero. For $γ=0$ use $ε_n=1/n$.
Assume the scalar loss is measurable up to null sets on sufficiently large rows.

Then **every** such sequence satisfies

$$
\liminf_n d_n^2\,\mathbb E D_γ(f,H'_n) ≥ C_γ .
$$

The lower bound is attained as a limit by the sample-only
`marginEstimator` with $ε_n=1/n$ and explicit price

$$
(1+\sqrt{e_n})L_n,\qquad
e_n=\sqrt{\log L_n/L_n}+\sqrt{\log n/(nw_n)}.
$$

This is one sufficient choice. The proof does not identify a unique
optimal margin. For positive powers the same price attains the bound
with raw heights by `Model.estimator_power` and `Dense.sqrt_margin`.

If $\limsup_n p_n≤1/2$, the scaled loss tends to **positive infinity**
in probability and in expectation. This includes zero penalty, exactly half
price, and approach to half from either side. Divergence is on the $d_n^2$
scale. It does not imply inconsistency of the unscaled estimator.

## Lean statements

| Theorem | Scope |
|---|---|
| `Model.sharp_floor` | $C_γ$ is the greatest common asymptotic lower bound over the stated class. |
| `Model.sqrt_attains` | Explicit estimator with limiting scaled mean $C_γ$. |
| `Model.estimator_floor` | Any eventually nonnegative actual price passed to `powerEstimator`, with uniform mixing of mass $1/n$. |
| `Model.loss_escape`, `Model.expected_escape` | Divergence at or below half price. The first also applies on finer filters. |
| `Model.raw_escape`, `Model.zero_price` | Raw positive powers at or below half, and the uniformly smoothed unpenalised estimator for every power. |
| `Model.universal_floor`, `Model.expected_universal_floor` | Probability and expectation bounds for light mixing, allowing any eventually positive mixing at zero power subject to the stated integrability condition for means. |

Lean expresses lower limits by eventual strict domination of every smaller
constant, so divergent sequences are included. The loss is truth-first,
with squared error at power one and twice forward KL at power zero.
See the [empty-bin obstruction](PENALISED-FAST-KL-LEAN.md) for raw KL.

## Why half price is enough

1. [FastFree](lean/Penalised/FastFree.lean) controls the centred remainder
   uniformly without a bin count term. For lengths $z≥1/d_n$ the ordinary
   per-bin charge can be paid from $d_n z$. For shorter bins the variation
   bound and $d_n z≤1$ give a bound proportional to length. These charges
   sum over the unit interval.
2. [FastGain](lean/Penalised/FastGain.lean) bounds the unpenalised score
   gain $G$ in scaled units by $N/2-2B-1≤G≤2N+1$ simultaneously for all
   valid partitions with high probability. Here $N$ and $B$ are the fitted
   noise and projection bias. Comparing two near-maximizers at prices
   $p<q$ cancels their penalties. For fixed separation the lower-price
   fit loses at most one scaled unit of gain eventually.
3. Take the comparison price $q$ strictly above half and below one.
   By the [subcritical limit](PENALISED-SUBCRITICAL-LEAN.md), as $q$
   decreases to half, its limiting noise grows arbitrarily large and
   its limiting bias vanishes. For each desired bound choose a fixed
   comparison price first. Thus the lower-price fit must have diverging
   noise. [FastEscape](lean/Penalised/FastEscape.lean) transfers this
   conclusion to every fixed evaluation power.
4. For arbitrary prices, restrict attention to rows and samples violating
   a proposed lower bound $c<C_γ$. Clipping prices from below at any
   fixed $r>1/2$ and using the previous above-half theorem shows that
   these violations must concentrate below every such $r$. The divergence
   result then excludes them. Nonnegativity gives the expectation bound.

This comparison fixes the fitting power, width sequence and penalty form.
The [subcritical expectation theorem](PENALISED-SUBCRITICAL-LEAN.md#exact-expectations)
gives the matching upper bound when the price ratio converges strictly
between half and one. The exact critical window near one remains open.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedUniversalCheck.lean`.
