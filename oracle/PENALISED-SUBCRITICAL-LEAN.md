# Fast-width risk between half price and the critical price

[FastHalf.lean](lean/Penalised/FastHalf.lean) proves the loss limit and
expected-risk lower bounds in `OracleCount.Penalised.Extreme.Fast`.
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
one the factor tends to three. This is an iterated limit. It gives no
loss formula at $q=1$ or for sequences tending to one from below.

## Expectations and oscillating prices

Assume the loss is eventually integrable and $ε_n>0$ eventually if $γ=0$.
The following are lower limits of scaled expected losses. Lean expresses
each as eventual strict domination of every smaller constant.

| Normalized price | Lower bound | Lean theorem |
|---|---:|---|
| $p_n→q∈(1/2,1)$ | $C_γ(s^2+2/s)$ | `Model.expected_subcritical_floor` |
| $\liminf p_n>1/2$ | $C_γ$ | `Model.expected_half_floor` |

The second bound includes oscillating and unbounded prices. It is sharp
over that class by the [margin estimator](PENALISED-OPTIMAL-LEAN.md).
Equality in the first expectation bound remains open. The [universal theorem](PENALISED-UNIVERSAL-LEAN.md) extends optimality to all eventually nonnegative prices.

## How the short bins enter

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

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedSubcriticalCheck.lean`.
