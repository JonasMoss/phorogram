# Sharp realised loss on positive patches

Import `Penalised.ErrorGrid` and open `OracleCount.Penalised.Local`.

## Theorem

[grid_risk_limit](lean/Penalised/ErrorGrid.lean) assumes an H¹ density on
$[0,1]$, positive throughout a closed patch $[a,b]$. Zeros elsewhere are
allowed. Fix $p\ge0$ and $n^{1/3}w_n\to c>0$. Starting at $a$, take
$\lfloor(b-a)/(Jw_n)\rfloor$ consecutive blocks of length $Jw_n$.
Write $U$ for their union. Omit the final incomplete strip.

Tile each block with arbitrary real cuts and minimum bin width $w_n$.
For bin $I$ use $m_I=N_I/n$ from the original sample and $g_I=m_I/|I|$.
[BlockMax](lean/Penalised/ErrorScore.lean) allows a total deficit
$\delta_{J,n}$ against every competing collection for the score

$$
\sum_I \left(n|I|g_I^2-pg_I(1-m_I)\right).
$$

For each $d>0$ assume that for all sufficiently large $J$ and then all
sufficiently large $n$ we have $\delta_{J,n}>0$ and $w_n\delta_{J,n}\le d$.
Any fixed positive tolerance works.

For every $\varepsilon,\eta>0$, for all sufficiently large $J$ and all
$n$ sufficiently large depending on $J$, the event that the following
conclusion fails has outer probability at most $\eta$. A qualifying fit
exists and **every** qualifying fit satisfies

$$
\left|n^{2/3}\int_U (g-f)^2 -
\frac1c\int_a^b f(y) C\left(c^{3/2}\frac{f'(y)}{\sqrt{f(y)}},p\right)\,dy
\right|\le\varepsilon .
$$

Here $C$ is `lossConstant`, the derivative of the Brownian profile at zero
tilt. The sample size tends to infinity first, then the block parameter.
For a strictly positive density on the whole interval, [positive_grid_risk](lean/Penalised/ErrorGrid.lean)
identifies the target as `miseConstant f c p` for fixed positive tolerance.
The left side still uses only complete blocks.

## Proof route

1. [sumError_small](lean/Penalised/ErrorBudget.lean) bounds the summed penalty
   and path errors using weighted second moments. [Brownian envelopes](lean/Penalised/ErrorEnvelope.lean)
   and [path comparison](lean/Penalised/ErrorCompare.lean) give
   [sumError_coupling](lean/Penalised/ErrorCoupling.lean). For fixed $J$,
   one high-probability event controls all tilts $|q|\le1/2$.
2. [Lower bounds](lean/Penalised/ErrorInf.lean) and [countable approximation](lean/Penalised/ErrorMeas.lean)
   justify measurable empirical infima. Rounding cuts down preserves unit
   spacing and eventually preserves assignments even at sample ties.
3. [Patch differentiation](lean/Penalised/ErrorPatch.lean) and the
   [Brownian sums](PENALISED-SUM-LEAN.md) yield the limiting secants.
   [empiricalSecant_limit](lean/Penalised/ErrorSecant.lean) transfers these
   to the original iid law. The common baseline cancels. An error $e$ at
   each tilt costs at most $2e/|qc|$ in the secant, so $q$ goes to zero last.
4. [The tilted cost](lean/Penalised/ErrorLoss.lean) of a fixed fit has slope
   $nw_n\int_U(g-f)^2$. [BlockNear.sandwich](lean/Penalised/ErrorFit.lean)
   uses opposite tilts to bound that slope simultaneously for all near-optima.
   Positive tolerance gives existence without an attainment assumption.
5. [block_risk_limit](lean/Penalised/ErrorLimit.lean) works for ordered
   disjoint covers with uniformly positive reference heights.
   [blockMax_iff](lean/Penalised/ErrorScore.lean) cancels the additive
   block terms and converts score tolerance to $w_n\delta_{J,n}$.
   Compactness supplies the lower height bound for the concrete grid.

## Remaining steps

[Gluing](PENALISED-GLUE-LEAN.md) now transfers the limit to the original global fit on fixed positive interior patches, including the residual strip and convergence of expected loss for the measurable estimator. The [whole-interval theorem](PENALISED-EDGE-LEAN.md) handles zeros and endpoints.

## Verification

Run `lake build Penalised` and `lake env lean oracle/lean/PenalisedErrorCheck.lean`.
The [audit](lean/PenalisedErrorCheck.lean) prints definitions, theorem statements and axioms.
