# Lean status of the minimum-residual histogram

The [working proof](notes/intrinsic-histogram.md) concerns a concrete histogram
on the interval or line. Lean verifies parts of the argument, culminating in
a **conditional** transfer of the sharp risk. It does not yet prove the
end-to-end statistical result. Run from the repository root with its pinned
Lean and mathlib v4.37.1 setup.

~~~sh
lake build Intrinsic
lake env lean oracle/lean/IntrinsicCheck.lean
~~~

The second command audits 48 theorems in namespace
OracleCount.Intrinsic. They use only propext, Classical.choice and Quot.sound.

## What is checked

- [Selection](lean/Intrinsic/Selection.lean) verifies the ordered-pair score
  computed from counts and two moments, the comparison with another resolution,
  and the equivalence of minimizing the residual and jointly optimizing a slope
  on a normalized block.
- [Blocks](lean/Intrinsic/Blocks.lean) integrates squared affine error on a real
  interval. It bounds the summed squared error from averaging a line on $s$
  equal pieces by $1/s^2$ times its squared norm.
- [Geometry](lean/Intrinsic/Geometry.lean) proves the missing-component bound
  by duality for arbitrary orthogonally complemented real Hilbert subspaces.
  If $P$ projects onto trends, $Q$ onto mandatory subblock constants and
  $\|(I-Q)y\|\le a\|y\|$ on trends, the residual minimizer $H$ satisfies
  $$(1-a)\|H-f\|\le\|C-f\|+2\|(I-P)f\|+\|Q(H-f)\|.$$
  Here $C$ denotes a comparison histogram, distinct from the Brownian constant.
- [Risk](lean/Intrinsic.lean) proves selection_limit from a score fluctuation
  bound and comparator rates. It proves leakage_limit from a vanishing second
  moment of $a$ and a bounded second moment of scaled oracle loss.
  Theorem sharp_risk uses [risk_transfer](lean/TailCounts/Attain.lean).
  It allows random $P,Q,a$ and assumes $0\le a\le1/2$, the geometric condition,
  the two optimality comparisons, integrability, a scaled oracle limit $\ell$
  and vanishing scaled expectations of
  $$a^2\|C-f\|^2,\qquad\|(I-P)f\|^2,\qquad\|Q(H-f)\|^2.$$
  It concludes that the scaled expected loss of $H$ tends to $\ell$.

## Compact sampling and Sobolev estimates

[Sobolev](lean/Intrinsic/Sobolev.lean) assumes a continuous representative
with $f(x)-f(l)=\int_l^x g$ on $[0,1]$ and $g\in L^2(0,1)$. For each
$\varepsilon>0$, one continuous slope field works on all sufficiently
fine partitions. The summed squared error of the left-anchored lines is
at most $\varepsilon w^2$ for mesh $w$. The proof approximates $g$ in
$L^2$ by a continuous function, builds an integrable majorant of the
local derivative errors with small total integral, and uses Cauchy–Schwarz.
[Fine](lean/Intrinsic/Fine.lean) proves the corresponding bound
$\varepsilon w^2+C_\varepsilon\rho^2$ for midpoint values on subcells
of mesh $\rho$. The constant can depend on the accuracy. For the
comparator argument fix the coarse scale factor and accuracy first,
then send $n$ to infinity with $n^{1/3}\rho\to0$.

[Sampling](lean/Intrinsic/Sampling.lean) uses a finite alphabet of fine
cells with probabilities $p_a$ and the exact product weights
$\prod_i p_{x_i}$. Zero probabilities are allowed. The coordinate refresh
identity gives the empirical variance and a bound $2n^2 V$ for the second
moment of the unnormalized ordered sum of a symmetric canonical kernel
of second moment at most $V$. Applying this to inner products of centered
cell vectors yields $E\|\xi_d\|^4\le96(d/n)^2$.

[Adaptive](lean/Intrinsic/Adaptive.lean) proves for any grid choice $D$
from dimensions $d_i$ on the same data and every $t>0$
$$n E\|\xi_D\|^2\le t E D + (96/t)\sum_i d_i.$$
Thus $E D/K\to0$ and $\sum_i d_i\le2K$ suffice for the selected noise
limit. No nesting is needed. For a dyadic grid index the **distinct**
dimensions should be listed once, even when several resolutions lead
to the same mandatory partition.

[Kernel](lean/Intrinsic/Kernel.lean) proves the ordered-pair decomposition
and contraction of the second moment under double centering.
[Grid](lean/Intrinsic/Grid.lean) specializes the comparison to the raw
score $2k_i/n-U_n A_i$. Write $r_i(a)=\sum_b p_b A_i(a,b)$ and
$b_i^2=E_0-\sum_a p_a r_i(a)>0$. One may add a common arbitrarily small
positive constant to $E_0$. For symmetric kernels, cell width $w$,
$p_a\le Mw$, $w\sum_a(F_a-r_i(a))^2\le b_i^2$ and
$w\sum_b A_i(a,b)^2\le4k_i$, Lean proves for any comparator $j$,
$m$ candidates, $n\ge2$ and $t>0$
$$
E[b_s^2+2k_s/n]\le3(b_j^2+2k_j/n)+8mM/n+
4\left(t+\frac{8M\sum_i k_i}{t(n-1)^2}\right).
$$
The pair remainder can therefore use the sum of resolutions directly.
For dyadic candidates this gives order $\sqrt K/n$ by taking
$t=\sqrt K/n$. The rate substitution is on paper.
Theorem selected_geometry bounds $(E D/K)^2+E\alpha^2$ by
$4n/K$ times the expected penalized bias, given $D^2\le4Kk_s$ and
$\alpha^2\le4k_s/K$.

## From the raw score to continuous affine bias

[Projector](lean/Intrinsic/Projector.lean) groups the fine alphabet into
$k$ blocks of $q\ge2$ cells of width $w=1/(kq)$. It uses
$z_j=j+1/2-q/2$ and $D=(q^2-1)/12$ in fine-cell units. Scaling both
coordinates by $1/q$ leaves the kernel unchanged. The checked identities
include the two midpoint moments, symmetry, affine reproduction, and
$$w\sum_b A(a,b)^2=A(a,a)\le4k.$$
For $r(a)=\sum_b p_b A(a,b)$ and every blockwise affine vector $L$,
$w\sum_a r(a)L(a)=\sum_a p_a L(a)$. In particular the fitted vector
is affine, its squared norm equals its captured energy, and Pythagoras
holds against every affine competitor.

[Regular](lean/Intrinsic/Regular.lean) constructs the common probability
law on $N$ cells by integrating a continuous nonnegative unit-mass density.
For every factorization $N=kq$ the index of cell $j$ in block $i$ is
$q i+j$. Theorems regular_masses and mass_bound give the mass identity
and the density envelope needed by the selector.

[Compact](lean/Intrinsic/Compact.lean) identifies the integrated squared
error of the fitted step function with $B=\int f^2-\sum_a p_a r(a)$
and proves optimality. [Transfer](lean/Intrinsic/Transfer.lean) centers
each line at the value of the density at the block's left endpoint.
The subdivision inequality and the anchored Sobolev estimate give a
continuous affine extension on each block. Summed over blocks, the
extension $L$ has the fitted midpoint values and satisfies
$$\int_0^1(f-L)^2\le12 B+12w^2\int_0^1 g^2.$$
The lines need not agree across block boundaries. The best blockwise
affine approximation inherits the bound by comparison.

[Resolution](lean/Intrinsic/Resolution.lean) supplies the residual bound
by cellwise Cauchy–Schwarz and removes the auxiliary positive ridge,
including the case of zero approximation error. For every $\varepsilon>0$
the comparator has $B_j\le \varepsilon(q_j w)^2+C_\varepsilon w^2$
whenever $q_j w<\delta_\varepsilon$.

[Selected](lean/Intrinsic/Selected.lean) combines these results in
**Layout.selected_affine**. In the finite-sample comparison above,
replace the left side by
$E[\int(f-L_s)^2+24k_s/n]$, insert the comparator bound for $b_j^2$,
multiply the right side by 12 and add $12w^2\int g^2$. This holds for
every selector beating the comparator in raw score, on the same sample.
The statement uses integrals over blocks. Identifying this bound with
the abstract Hilbert projection term in sharp_risk still requires the
concrete subspace construction.

## What remains

The [manuscript](note/histograms.tex) gives the oracle normalization
$r_n=n^{2/3}$ and $\ell=C_{\rm Br}\int |ff'|^{2/3}$, with simulation
estimate $C_{\rm Br}\approx0.219$. The limit concerns empirical-mass
histograms allowed to choose arbitrary intervals after sampling.

The finite-law estimates and the abstract risk theorem are still separate.
For the compact estimator the remaining steps include

- identify the finite law with the cell indices of the sample and its
  expectation with the integral in sharp_risk,
- assemble the dyadic rounding and rate limits from selected_affine,
- construct the selected subspaces and feasible minimizers, prove the
  global angle and empirical mass identities and both optimality comparisons,
- use the regular-grid fourth moment to control scaled oracle loss and
  pass from fixed pinned Brownian limits to random mandatory boundaries.

The whole-line extension additionally requires countably many cells and
tail control. The Brownian localization itself remains a separate
formalization task. No Lean statement here certifies the floating-point
solver or the simulation estimate.
