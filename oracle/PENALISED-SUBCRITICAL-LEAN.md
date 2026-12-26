# Fast-width risk between half price and the critical price

[FastSubMean.lean](lean/Penalised/FastSubMean.lean) proves the exact expected
risk and mean absolute convergence, building on the probability limit in
[FastHalf.lean](lean/Penalised/FastHalf.lean). The namespace is
`OracleCount.Penalised.Extreme.Fast`.
The proof includes the stochastic short-bin construction.

## Theorem

Use the positive-density `Model` and iid assumptions of the
[selection theorem](PENALISED-SELECTION-LEAN.md). Fix the fitting power
$α≥0$ and evaluation power $γ≥0$. Write

$$
L_n=2\log(n^{-1/3}/w_n),\qquad d_n=(n/L_n)^{1/3},\qquad
C_γ=\frac{1}{2\sqrt[3]{6}}\int_0^1 f^γ(g^2/f)^{1/3}.
$$

Assume $w_n>0$ eventually, $L_n→∞$ and $nw_n/\log n→∞$. Use the empirical
criterion with price $p_n L_n$. Any selection within one unit of the
supremum almost surely on all sufficiently large rows qualifies
(`PriceRows`). For the resulting histogram $H_n$, allow uniform smoothing
$H'_n=(1-ε_n)H_n+ε_n$ with $ε_n∈[0,1]$ eventually and
$d_n^2 ε_n→0$ (`LightMix`). Examples include raw heights and $ε_n=1/n$.

If $p_n→q∈(1/2,1)$, put $s=(2q-1)^{1/3}$. Then
`Model.subcritical_limit` gives the following convergence in outer probability.

$$
d_n^2 D_γ(f,H'_n) \longrightarrow C_γ (s^2+2/s).
$$

Here $D_γ$ uses the truth-first normalization of
[the power loss](PENALISED-POWER-MEAN-LEAN.md). At zero power it represents
twice forward KL on the event of positive fitted heights, whose probability
tends to one. Use positive smoothing to interpret the expectation at zero
power. The [raw KL obstruction](PENALISED-FAST-KL-LEAN.md) matters even
when the probability of empty bins vanishes.

The decomposition is informative. Projection bias contributes $s^2 C_γ$
and fitted noise contributes $2 C_γ/s$. The factor exceeds three throughout
the open interval since $s^2+2/s-3=(1-s)^2(s+2)/s$. As $q$ increases to
one the factor tends to three. The moving-price theorem below gives the same factor along
sequences with a sufficient margin below one.

## Exact expectations

Assume the scalar loss is almost everywhere strongly measurable for all
sufficiently large sample sizes. For $γ>0$ allow any light mixing as above,
including raw heights. At $γ=0$ take $ε_n=1/n$. For every deterministic
sequence $p_n→q∈(1/2,1)$ the scaled loss is eventually integrable and

$$
\mathbb E\left|d_n^2D_γ(f,H'_n)-C_γ(s^2+2/s)\right|→0,
\qquad
d_n^2\mathbb E D_γ(f,H'_n)→C_γ(s^2+2/s).
$$

These limits require no separate moment hypothesis. They are pointwise
in the limiting price. The constants in the estimates can grow without
bound as $q$ approaches half.

| Conclusion | Lean theorem |
|---|---|
| Mean absolute convergence | `Model.subcritical_mean_abs` |
| Exact expected risk | `Model.expected_subcritical` |
| Raw heights, $γ>0$ | `Model.expected_subcritical_raw` |
| Mean integrated squared error | `Model.expected_subcritical_l2` |
| Twice forward KL with uniform mass $1/n$ | `Model.expected_subcritical_smooth` |
| Sample-only estimator with measurability supplied | `Model.estimator_subcritical` |

For more general positive smoothing at zero power the earlier lower bound
`Model.expected_subcritical_floor` still applies under its integrability
hypothesis. The [universal theorem](PENALISED-UNIVERSAL-LEAN.md) handles
the lower bound for arbitrary eventually nonnegative price sequences.

## Controlling rare samples

The [previous expectation proof](PENALISED-EXPECTATION-LEAN.md) used
the noise bound $N≤3Q/4+1+T$ at prices at least one. Here $Q$ is the
scaled weighted count. To cover lower prices set $θ=(q-1/2)/8$. Eventually
$1/2+4θ≤p_n≤2$. The following argument works throughout this band.

1. In [FastBudget](lean/Penalised/FastBudget.lean), take the short-bin
   threshold at most $(1+2θ)L_n$ and the long-bin threshold at most $θL_n$.
   The pair bound charges at most half the total weight at the first
   threshold. The result is $N≤(1/2+2θ)Q+1+T$ with $\mathbb E T=O(1/L_n)$.
2. In [FastEnvelope](lean/Penalised/FastEnvelope.lean), make the relative
   count and centred errors small enough to retain a positive coefficient
   of bias plus noise. For scaled cost $x$, projection bias $B$ and prefix
   remainder $S$, the resulting inequalities on the good event are
   $θ(B+N)-6-2T-S≤x≤3(B+Q)+4+S$. Compare to a deterministic partition
   constructed at price one, evaluating both partitions at the actual price.
3. The resulting bound on scaled squared loss has the form $W+R_n$,
   with $\mathbb E R_n=O(1/L_n)$ outside an exceptional event of probability
   $O(n^{-2})$. The [power-loss estimates](PENALISED-POWER-MEAN-LEAN.md)
   control the exceptional contribution and transfer the probability
   limit to mean absolute convergence. No additional tail estimate for
   the search over short bins is needed.

## Approaching the critical price from below

[FastMoving](lean/Penalised/FastMoving.lean) now proves a joint limit.
Keep the same model, near maximisers, smoothing and measurability assumptions.
Take $p_n=1-b_n$ where $b_n>0$ eventually, $b_n→0$, and

$$
e_n=\sqrt{\frac{\log L_n}{L_n}}+\sqrt{\frac{\log n}{n w_n}}
=o(b_n).
$$

Then the following limits hold for every fixed fitting and evaluation power.

$$
d_n^2 D_γ(f,H'_n)\xrightarrow{P}3C_γ,\qquad
\mathbb E\left|d_n^2D_γ(f,H'_n)-3C_γ\right|→0,\qquad
d_n^2\mathbb E D_γ(f,H'_n)→3C_γ.
$$

As above the probability statement uses outer probability and needs no
measurability assumption. The Lean results are `Model.moving_limit`,
`Model.moving_mean_abs` and `Model.expected_moving`. There is also a
sample-only construction in `Model.estimator_moving`.

For the opposite sign $p_n=1+b_n$ the [upper transition](PENALISED-POWER-MEAN-LEAN.md)
gives $C_γ$. For example, at polynomial widths $K n^{-β}$ with
$1/3<β<1$ take $b_n=L_n^{-1/3}$. Both prices have ratio tending to
one, yet their limiting risks differ by a factor of three.

### Why the moving limit works

* [FastMovingWindow](lean/Penalised/FastMovingWindow.lean) tests widths
  $L_n^2 w_n$ in the same windows as the fixed-price argument below.
  This buys enough observations for the likelihood estimate with
  $δ_n=c b_n$ for any fixed $c>0$. With failure probability at most
  $5/L_n$, the fraction of missed windows is at most $δ_n$.
* [FastMovingBase](lean/Penalised/FastMovingBase.lean) uses the deterministic
  optimum at price one. [FastMovingMatch](lean/Penalised/FastMovingMatch.lean)
  inserts short bins and achieves proxy cost at most
  $3t/2-2b_nt+εb_n$ with high probability for every fixed $ε>0$,
  where $t=2C_α$.
* [FastMovingCost](lean/Penalised/FastMovingCost.lean) uses the existing
  price-one convergence of long weighted count $U→t$. Write $Q$ for
  total weighted count, $N$ for fitted noise and $B$ for scaled bias,
  all at fitting power. The noise bounds give $x=Q-U-N≥-O(e_n)$ and
  $y=Q/2-N≥-O(e_n)$. The objective satisfies the identity
  $$
  B-N+(1-b_n)Q=B+U-2b_n U+(1-2b_n)x+2b_n y.
  $$
  The deterministic lower bound $B+U≥3t/2-O(e_n)$ and the comparison
  above force $x,y→0$ in probability. The error in $U→t$ is multiplied
  by $b_n$, so no quantitative rate for that convergence is needed.
  This makes the excess $(x+y)/2$ at the fixed price $3/4$ vanish,
  allowing the existing transfer to all evaluation powers. The limiting
  bias is $C_γ$ and the limiting noise is $2C_γ$.

### Beyond the formalised margin

For the polynomial widths above, the sufficient margin in absolute price
units is $|λ_n-L_n|\gg\sqrt{L_n\log L_n}$, with the ratio diverging.
The theorem leaves $λ_n=L_n$ and offsets of order $\log L_n$ open.
A [local calculation](notes/critical-extremes.md) predicts a correction
of $+(5/3)\log L_n$ for one insertion with fixed exterior endpoints.
The [Brownian experiments](sim/critical/README.md) show strong grid
effects. A separate [global proof draft](notes/critical-global.md)
extends the coefficient to jointly selected partitions under the stronger
population condition $nw_n/(\log n)^3\to\infty$ and piecewise smoothness.
It places the nominal price $L_n$ on the threefold-risk side and leaves
a window of order $\log\log L_n$ around the corrected price.
The [order-one follow-up](notes/critical-tight.md) gives a paper argument
for the two limits whenever the additive offset from the corrected
price diverges to either side. A [fixed-offset calculation](notes/critical-curve.md)
proposes a Bessel-function transition curve. These extensions remain
outside the formalised risk theorem.

## How the short bins enter at fixed limiting price

1. In a window of length $1/(d_n L_n^7)$ test disjoint intervals of width
   $w_n$. For fixed $0<δ≤1/100$, [FastWitness](lean/Penalised/FastWitness.lean)
   truncates a product likelihood to a random variable supported on a
   squared standardized count of at least $(1-6δ)L_n$.
   Its mean is at least $1-2\exp(-δ^2 L_n/4)$ and it is bounded by
   $\exp((1-δ)L_n/2)$.
2. The product of likelihoods for disjoint intervals has mean at most
   one under the fixed-size iid law. A second moment estimate with
   $\lceil\exp((1-δ/2)L_n/2)\rceil$ trials bounds the window miss probability
   by $\exp(-δL_n/4)+4\exp(-δ^2L_n/4)$. [Dense.many_hits](lean/Penalised/FastWindow.lean)
   bounds the fraction of missed windows by outer Markov, even for
   dependent searches.
3. Start with the deterministic optimum at effective price $2q-1$.
   Exclude the initial knot and knots following bins longer than $L_n/d_n$.
   [FastInsert](lean/Penalised/FastInsert.lean) inserts one short bin at
   each successful eligible knot and controls the change in bias and
   weighted count. [Model.matching_shorts](lean/Penalised/FastMatchingShorts.lean)
   combines the estimates for arbitrarily small fixed tolerances.
4. The single and pair noise bounds force both inequalities to become
   tight in aggregate. [FastSubNoise](lean/Penalised/FastSubNoise.lean)
   transfers this to the evaluation weights using their nonnegative
   complement. [FastSubRisk](lean/Penalised/FastSubRisk.lean) controls
   the reverse divergence at the empirical heights on the relative-count event.

Run `lake build Penalised`, then
`lake env lean oracle/lean/PenalisedSubcriticalCheck.lean`,
`lake env lean oracle/lean/PenalisedSubMeanCheck.lean` and
`lake env lean oracle/lean/PenalisedMovingCheck.lean`.
