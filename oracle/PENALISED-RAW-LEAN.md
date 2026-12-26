# Expected counts of selected endpoints on a slope

[RawLaw.uniform](lean/Penalised/FastRawLaw.lean) gives the comparison
of expected raw counts in
[section 4 of the geometry draft](notes/critical-geometry.md#4-from-the-tile-inequalities-to-the-expected-short-loss).
It applies to the original iid sample and the partition selected by
the empirical criterion. Names below are in
`OracleCount.Penalised.Extreme.Fast`.

## Statement

Take the positive density and fast-width regime of
[the event theorem](PENALISED-EVENT-LEAN.md), with $nh^3=L$, $d=1/h$,
$x\to\infty$, $x=o(L)$ and price $\lambda=L+\tfrac53\log L+x$.
The fit is a one-unit near maximiser almost surely at fixed fitting
power $\alpha\ge0$. It has a jointly measurable membership graph up to
a null set of samples. This includes the project's coded selector.

Fix one closed [slope piece](lean/Penalised/FastRawSmooth.lean) $J=[p,q]$.
Its interior derivative extends to a Hölder continuous function $F$
on $J$ bounded away from zero in absolute value. The hypotheses
include the density, derivative and Lipschitz bounds on this piece.
Write $r$ for the positive continuous spacing given by
$F^2r^3=6f$, with $10\tau\le r\le R$ for some $0<\tau\le1$.
Let $v$ be bounded, continuous and nonnegative on $J$. Use the counts
$$
\begin{aligned}
 P_n(v)&=\mathbb E\!\!\sum_{I:\,|I|\le h/L^6,\ \ell_I\in J}v(\ell_I),\\
 N_n(u)&=\mathbb E\!\!\sum_{I:\,|I|>h/L^6,\ t_I\in J,\ t_I<1}u(t_I)
\end{aligned}
$$
with $\ell_I,t_I$ the left and right endpoints. These include
crossing bins whenever the indicated endpoint belongs to $J$.

For any fixed $0<\varepsilon\le1$ and $\gamma>0$, put
$\kappa(r)=r/(3\sqrt{2\pi})$, $u_+=(v\kappa(r)+\varepsilon)$,
$u_-=(v\kappa(r)-\varepsilon)_+$. Lean proves
$$
 e^{-x/2}l_n N_n(u_-) - E_{1,n}
 \ \le\ P_n(v)\ \le\
 e^{-x/2}u_n N_n(u_+) + E_{2,n}
$$
where $l_n\to e^{-\gamma/2}$, $u_n\to e^{\gamma/2}$ and both
$E_{j,n}=o(d/L)$. All four sequences are chosen before the fit.
Here $\gamma$ is the scan tolerance. The result holds along
subsequences. The errors are additive, which matters for $x$ well
above $2\log L$.

## Proof

* [RawSetup](lean/Penalised/FastRawSetup.lean) constructs a common
  buffer for [RawSite](lean/Penalised/FastRawSite.lean), combining the
  probability and geometry results. [RawEvents](lean/Penalised/FastRawEvents.lean)
  sums the inequalities with varying coefficients and one allowance
  for failures of local optimality.
* [RawMeas](lean/Penalised/FastRawMeas.lean) obtains measurability by
  projecting a coded valid subpartition. It must be the entire fit.
  [RawWeight.average](lean/Penalised/FastRawWeight.lean) applies
  Fubini to every fitted endpoint at once. The retained fraction
  does not depend on how the fit was selected.
* [RawCount](lean/Penalised/FastRawCount.lean) proves that every
  detected mark or cut supplies an endpoint, even on a failed tile.
  [RawRestore](lean/Penalised/FastRawRestore.lean) uses the converse
  on successful tiles. On the remaining tiles,
  [RawSparse](lean/Penalised/FastRawSparse.lean) pays for all bins
  touching the closed clipped tiles and charges the global exception
  once. The [boundary count](lean/Penalised/FastRawLattice.lean)
  is bounded independently of phase and scale.
* [RawTransfer](lean/Penalised/FastRawTransfer.lean) averages only
  the raw counts. [RawBracket](lean/Penalised/FastRawBracket.lean)
  uses upper and lower tile weights, with padding on the **interface**
  side. This avoids needing a preliminary estimate of $P_n(1)$.
  [RawError.errors](lean/Penalised/FastRawError.lean) proves that the
  total additive errors times $hL$ tend to zero.

## What remains

To evaluate $P_n(v)$ one needs the limit of $hN_n(u)$, predicted to
be $\int_J u/r$. For $x=2\log L+O(1)$ that limit and vanishing
tolerances would give $P_n(v)\sim d e^{-x/2}\int_J v/(3\sqrt{2\pi})$
when the integral is positive. Combining closed pieces also requires
accounting for shared endpoints. At a fixed point each type of
endpoint can occur at most once. Counts still need to be converted
to expected divergence, including exceptions and flat pieces.
The long-bin price response and coarse localisation are separate
parts of [the proposed price theorem](notes/critical-optimum.md).

Run `lake build Penalised` followed by
`lake env lean oracle/lean/PenalisedRawAudit.lean` from the project root.
