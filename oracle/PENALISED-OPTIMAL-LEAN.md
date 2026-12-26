# Sharp risk floor at and above the critical price

[FastOptimal.lean](lean/Penalised/FastOptimal.lean) and
[FastEstimator.lean](lean/Penalised/FastEstimator.lean) work in
`OracleCount.Penalised.Extreme.Fast`. Use the positive-density `Model`
and iid sampling assumptions of the [selection theorem](PENALISED-SELECTION-LEAN.md).
Fix fitting power $α≥0$ and evaluation power $γ≥0$. Put

$$
L_n=2\log(n^{-1/3}/w_n),\qquad d_n=(n/L_n)^{1/3},\qquad
C_γ=\frac{1}{2\sqrt[3]{6}}\int_0^1 f^γ (g^2/f)^{1/3}.
$$

Assume positive widths eventually, $L_n→∞$ and $nw_n/\log n→∞$.
Use price $p_n L_n$ in the penalised criterion. The selection may be any
almost sure one-unit near-maximizer on all sufficiently large rows
(`PriceRows`). All divergences are truth-first in the library normalization,
with squared error at one and twice forward KL at zero.

## Lower bound and attainment

Suppose $\liminf p_n≥1$ (`AtLeastCritical`). Let $H_n$ be the selected histogram
and $H'_n=(1-ε_n)H_n+ε_n$ with $0≤ε_n≤1$, requiring $ε_n>0$ at power zero.
For eventually integrable losses, `Model.expected_floor` proves

$$
\liminf_n d_n^2\,\mathbb E D_γ(f,H'_n) ≥ C_γ .
$$

Lean states this as eventual strict domination of every $c<C_γ$.
The lower bound permits oscillation, unbounded prices and approach to one from below.

For $p_n=1+b_n$ with the [selection margin](PENALISED-SELECTION-LEAN.md),
`marginEstimator` attains the bound. It selects from a countable family using
the sample, width, fitting power and price. The construction is noncomputable.
`Model.estimator_power` gives convergence of the scaled expectation to $C_γ$
for raw heights and $γ>0$. `Model.estimator_uniform_power` gives the same
limit for $ε_n=1/n$ and every $γ≥0$. Raw forward KL has a separate
[empty-bin obstruction](PENALISED-FAST-KL-LEAN.md).

## Proof and remaining case

* When $p_n→q$ with $1≤q<∞$, `Model.bias_fixed` gives the exact limit
  $q^{2/3} C_γ$ for the scaled **projection bias** in probability. The proof
  also works along finer filters. It uses the long-bin count and a tilted
  deterministic comparison. At $q=1$ this alone gives no vanishing-noise theorem.
* When $p_n→∞$, `Model.overprice` forces the normalized weighted count to zero.
  `Model.escape_floor` transfers that fact to a lower bound on projection bias.
* `eventually_of_price_limits` combines the two cases. The cellwise
  divergence decomposition bounds projection bias by realised loss.
  Integrating a constant on the good event gives the expectation bound.
* The [subcritical theorem](PENALISED-SUBCRITICAL-LEAN.md) extends
  the sharp floor to lower limits strictly greater than half under light
  smoothing. The [universal theorem](PENALISED-UNIVERSAL-LEAN.md) now covers all eventually nonnegative prices.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedOptimalCheck.lean`.

## A conditional step below the threshold

[FastSaturation.lean](lean/Penalised/FastSaturation.lean) avoids a spatial
mesh in the transfer of noise between powers. Write $U,S,N$ for weighted
long count, short count and noise, each normalized as in the selection theorem.
For a fixed $1/2<p<1$, the excess at weights $a$ is

$$
E(a)=p(U+S)-N-(2p-1)U=(2p-1)(S-N)+(1-p)(U+S-2N).
$$

The single and pair bounds control the two terms from below.
Apply them to both $z$ and $Ka-z$ with nonnegative bounded weights
and bounded adjacent variation. With $η=\min(2p-1,1-p)$,
`Controls.transfer` proves

$$
η|N(z)-U(z)|≤K E(a)+2r(2+K(U(a)+S(a))),
$$

where $r$ is the error in the uniform bounds. Thus when the right side
vanishes, `saturation_limit` gives $N(z)-U(z)→0$. The [empirical construction](PENALISED-SUBCRITICAL-LEAN.md)
now supplies the matching competitor for every fixed limiting price in
the open interval.
