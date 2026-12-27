# Sharp expected risk on the whole unit interval

[estimator_mise_limit](lean/Penalised/EdgeLimit.lean) is the unconditional
critical-width theorem for the [penalised least-squares estimator](entries/width-and-price.md).
Import `Penalised` and open `OracleCount.Penalised`.

## Theorem

Take any absolutely continuous density $f$ on $[0,1]$ with $f'\in L^2$.
Fix $c>0$, $p\ge0$, $\delta>0$ and deterministic widths with
$n^{1/3}w_n\to c$. For $n$ independent observations, let $m_I=N_I/n$
and $g_I=m_I/|I|$. On partitions with real cuts and widths at least $w_n$,
the [sample-only estimator](lean/Penalised/Estimator.lean) comes within
$\delta$ of the supremum of the total score

$$
\sum_I\left(n|I|g_I^2-pg_I(1-m_I)\right).
$$

This specification applies for all sufficiently large $n$. The estimator
is a measurable selection by existence. The proof supplies no efficient
optimisation algorithm. Its histogram satisfies

$$
\lim_{n\to\infty} n^{2/3}\,\mathbb E\int_0^1
  (\widehat f_n(x)-f(x))^2\,dx
=\frac1c\int_0^1 f(x)\,
 C\left(c^{3/2}\frac{f'(x)}{\sqrt{f(x)}},p\right)\,dx .
$$

The integrand is zero wherever $f=0$. The signed slope matches the Lean
definition. $C(\theta,p)$ is the derivative at zero tilt of the
[limiting Brownian cost](PENALISED-CUT-LEAN.md). The theorem is pointwise
in the density and the tuning parameters. It includes uniform densities,
zero intervals and zero sets with infinitely many complementary components.

## Why the exceptional region disappears

Write $R_n(a,b)$ for the expected scaled loss restricted to $[a,b]$.
The [fixed-patch theorem](PENALISED-GLUE-LEAN.md) identifies its limit
when $0<a<b<1$ and $f$ stays positive there. The missing estimate is
[edge_bound](lean/Penalised/EdgeBound.lean). A single finite $A\ge0$
works for all fixed $0\le a<b\le1$ and every $\varepsilon>0$.
Eventually, with the sample-size threshold allowed to depend on the interval,

$$
 R_n(a,b)\le 64c^2\int_a^b |f'|^2 + A\int_a^b f + \varepsilon .
$$

1. [Insert the interior endpoints](lean/Penalised/EdgeRepair.lean) with
   arbitrarily small scaled score and squared-distance cost outside an
   event of arbitrarily small outer probability. The partition already
   respects 0 and 1.
2. [Refine inside the interval](lean/Penalised/EdgeCompare.lean), preserving
   the exterior. This charges the penalty to the empirical mass of $[a,b)$.
   Its [expectation](lean/Penalised/EdgeMass.lean) is exactly the population mass.
3. [Local Sobolev bias](lean/Penalised/EdgeBias.lean) and
   [local noise](lean/Penalised/EdgeNoise.lean) control the fine bins.
   Each bin starts in its own width-$w_n$ cell. The enlarged three-cell
   windows are clipped to the interval and count mass at most three times.
   The [window estimate](lean/Penalised/EdgeNoiseWindow.lean) also handles
   very small expected counts.
4. [Transfer the bound back](lean/Penalised/EdgePath.lean) to the original
   estimator and [absorb rare failures](lean/Penalised/EdgeRare.lean) using
   the full scaled loss's second moment.
5. Add the limiting risk integrand to the two envelope terms. At each
   interior zero the density is at a local minimum. Its derivative is zero
   wherever differentiable, and Lean's derivative convention gives zero
   elsewhere. Thus the resulting integrable envelope vanishes at interior
   zeros. The endpoints have measure zero.
6. [Dominated convergence](lean/Penalised/EdgeSmall.lean) gives an open
   neighbourhood of the zeros and endpoints with arbitrarily small
   envelope integral. [Subdivide](lean/Penalised/EdgeCover.lean) into finitely
   many intervals subordinate to this neighbourhood and the positive
   interior. [Additivity](lean/Penalised/EdgeAdd.lean) and
   [edge_assemble](lean/Penalised/EdgeAssemble.lean) combine the two estimates
   before taking the limit.

The proof bypasses the global tilted-cost hypothesis `BlockApprox`.
It establishes convergence of the expected loss for the specified selection.
Other divergence powers, variable score tolerances in the full theorem
and uniform limits over densities are outside its scope.

## Verification

Run `lake build Penalised` followed by
`lake env lean oracle/lean/PenalisedEdgeCheck.lean`.
The [audit](lean/PenalisedEdgeCheck.lean) prints the model definitions,
theorem signatures and axioms.
