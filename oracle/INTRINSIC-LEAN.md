# Lean status of the minimum-residual histogram

Lean proves that the rule attains the oracle's constant for every H¹ density
on $[0,1]$, [without a bound on the number of bins](#the-rule-without-a-budget).
It also proves the [budget theorem](#pilot-free-budget-theorem) for each fixed
positive budget multiplier. The [whole-line argument](notes/intrinsic-histogram.md)
remains work in progress. Run from the repository root with the pinned
Lean and mathlib v4.37.1 setup.

~~~sh
lake build Intrinsic
lake env lean oracle/lean/IntrinsicCheck.lean
~~~

The second command audits 69 theorems in namespace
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
$t=\sqrt K/n$. The dyadic limit below uses a fixed accuracy parameter instead.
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
The statement uses integrals over blocks. For the compact capped rule,
[Dyadic.bias](lean/IntrinsicBudget/Trends.lean) bounds the Hilbert space
projection error by the square root of the integrated line loss.

## Compact dyadic limits

[Dyadic](lean/Intrinsic/Dyadic.lean) takes $m=\max(1,\lceil\log_8 n\rceil)$,
$K=2^m$, and $G=2^{m+\lfloor m/4\rfloor+1}$. This fixes the constant
in the fine grid while keeping $G$ of order $n^{5/12}$. The candidates
are $k=2^i$, $0\le i<m$. The mandatory grid has
$d=2^{i+\max(1,\lfloor(m-i)/2\rfloor)}$ cells. It divides $K$,
$d^2\le4Kk$ and $(k/d)^2\le4k/K$.

[Rates](lean/Intrinsic/Rates.lean) proves existence of a raw score
minimizer on the common fine-cell sample. Every minimizer satisfies
$$\frac nK E[B_s+2k_s/n]\longrightarrow0.$$
For fixed $T=2^b$, $b\ge1$, eventually $K/T$ is a candidate. Use the
comparator with accuracy $T^{-3}$ and the pair bound with $t=K/(Tn)$.
The scaled upper bound is
$$13/T+3C_{T^{-3}}(K/G)^2+8Mm/K+128MT/K.$$
Thus the mesh term can vanish before sending $T$ to infinity.

[ScaleLimits](lean/Intrinsic/ScaleLimits.lean) proves $G/n^{1/3}\to\infty$,
$E[d]/K\to0$, and $E[(k_s/d)^2]\to0$.
[CompactLimits](lean/Intrinsic/CompactLimits.lean) uses the actual coarse
labels of fine-cell observations and proves
$$n^{2/3} E\|\xi_d\|^2\to0,\qquad
n^{2/3} E\int_0^1(f-L_s)^2\to0.$$
The second integral is represented by the sum over blocks. The
statements use the finite product law and a continuous representative
with the integral derivative identity on $[0,1]$.

## Pilot comparison across budgets

[PilotBudget](lean/Intrinsic/PilotBudget.lean) treats the companion
pilot-based problem. For each sample let $S_i$ be a family of nonempty
constraint sets in the same seminormed space. Suppose each contains a
common comparator $C$, and $H_i$ fits the same pilot $g$ to squared-loss
tolerance $\tau$ within $S_i$. Write $L_i^*=\inf_{u\in S_i}\|u-f\|^2$.
For every $\eta>0$, simultaneous_excess gives

$$
\sup_i |\|H_i-f\|^2-L_i^*|
\le \eta\|C-f\|^2+(1+1/\eta)(8\|g-f\|^2+2\tau).
$$

Theorem pilot_menu_limit takes expectations. If $r_n E\|C-f\|^2$ stays
bounded and $r_n E(8\|g-f\|^2+2\tau)\to0$, then $r_n$ times the expected
supremum tends to zero under the stated measurability and integrability
conditions. The sets and fits can depend on the observations.

### The compact pilot-based budget theorem

[BudgetPilot.data_driven_budget](lean/BudgetPilot.lean) selects one spline
by cross-validation on the full sample. For every positive integer cap $K$
and $n>0$, it fits an empirical-mass histogram to that spline within $n^{-3}$
of the infimum of squared loss over partitions with at most $K$ bins.
Empty bins count toward the cap. The selectors are chosen before $f$ and
$\lambda$. For each compact H¹ density and every $\lambda>0$, put
$J_n=\lfloor\lambda n^{1/3}\rfloor$. Write $L_{n,K}$ for the fitted
histogram's squared error against $f$ and $L^*_{n,K}$ for the best such
loss with the same sample and cap. The two limits in
[Sharp](lean/BudgetPilot/Risk.lean) are

$$
n^{2/3} E L_{n,J_n}\to G_f(\lambda),\qquad
n^{2/3} E\sup_{K\ge J_n}(L_{n,K}-L^*_{n,K})\to0.
$$

The second limit controls excess even for a sample-dependent cap above
the floor. The first identifies the limiting risk for each fixed positive
$\lambda$ using [budget_tendsto](lean/Budget/LimitBudget.lean).

- [Rule](lean/BudgetPilot/Rule.lean) uses a countable family of partitions
  and measurable first-success selection. The infimum allows real knots.
- [Risk](lean/BudgetPilot/Risk.lean) identifies the constrained L² infimum
  with budgetLoss. By monotonicity the oracle loss at $J_n$ controls all
  larger caps in constrained_excess.
- [Mean](lean/BudgetPilot/Mean.lean) proves integrability and transfers the
  bound through the expected supremum. Fits.sharp works for any pilot
  satisfying GeneralPilot.PilotRisk and vanishing scaled tolerance.

Run from the repository root

```sh
lake build BudgetPilot
lake env lean oracle/lean/BudgetPilotCheck.lean
```

The pilot-free construction has its own [budget argument](notes/intrinsic-budget.md).

## Pilot-free budget theorem

[Dyadic.every_minimizer](lean/IntrinsicBudget/Sharp.lean) instantiates
[Dyadic.Model.every_minimizer](lean/IntrinsicBudget.lean) with blockwise
affine functions. Fix $\lambda>0$. At each sample size the rule uses a finite
table of empirical interval masses to select a dyadic scale. Each block
has its own intercept and slope. The mandatory cuts subdivide these blocks
into smaller cells. For
$B_n=\max(1,\lfloor\lambda n^{1/3}\rfloor)$, retain the paths with at most
$B_n$ bins, including empty bins. Use the regular dyadic fallback below
when this leaves no path. Minimize squared distance to the trend subspace.

Every measurable choice among the exact residual minimizers works.
For each sample size and partition, the event that the rule returns
that partition must be measurable. This suffices because the candidate
pool is finite. The tie-breaker may inspect the ordered sample, even
when two samples have identical counts. The scale selector stays fixed.
[Dyadic.attainment](lean/IntrinsicBudget/Sharp.lean) supplies one such
choice that uses counts alone.

For each such rule and every compact H¹ density, Lean proves
integrability and both limits

$$
n^{2/3} E L(\widehat H_{B_n})\to G_f(\lambda),\qquad
n^{2/3} E[L(\widehat H_{B_n})-L^*_{B_n}]\to0.
$$

The benchmark uses unrestricted real knots under the same cap. The
proof imposes no lower bound on the density or its slope.

[Trends](lean/IntrinsicBudget/Trends.lean) constructs the affine and
cellwise constant spaces in $L^2[0,1]$. With $s$ mandatory cells per
block, averaging each affine function over the cells leaves a residual
of norm at most $1/s$ times the original norm. Orthogonal projection
also bounds the trend bias by the error of any blockwise line.

[Mass](lean/IntrinsicBudget/Mass.lean) proves that the fitted histogram
integrates to the empirical mass on each mandatory cell. Half-open
intervals assign observations on a cut to the cell on its right.
Grouping the fine counts then bounds the projected error by the same
fluctuation used in scale selection. This argument uses $n>0$. At $n=0$
the cap is one and every pinned path needs at least two bins, so the
fallback applies. The rule satisfies the cap for every sample.

## The rule without a budget

[Dyadic.residual_sharp](lean/ResidualRule.lean) is the theorem for the rule
of [the note](notes/intrinsic-histogram.md) itself. Take every partition on the
fine grid with all forced cuts, however many bins it has. Let $\widehat H_n$ be
any measurable choice among the exact residual minimizers. For every compact
H¹ density, with zeros, flat pieces and the uniform density included,

$$
n^{2/3} E L(\widehat H_n)\to C\int_0^1(f|f'|)^{2/3},\qquad
n^{2/3} E[L(\widehat H_n)-L_*]\to0,
$$

where $L_*$ is the infimum over all partitions of $[0,1)$ for the same sample.
[Dyadic.exists_rule](lean/ResidualRule.lean) gives one such rule that uses the
counts of the fine cells only.

*Proof.* Fix $\lambda$. Let $C_\lambda$ be the best capped histogram of the
budget theorem, so $n^{2/3}E L(C_\lambda)\to G_f(\lambda)$.

1. *The forced cuts fit the budget.* Then $C_\lambda$ is one of the partitions
   the rule may choose. The geometry holds for all of them, so
   $\sqrt{L(\widehat H)}\le\sqrt{L(C_\lambda)}+2(a\sqrt{L(C_\lambda)}+2v+w)$.
2. *They do not fit.* Then there are $d>\lambda n^{1/3}$ forced cells. Compare with
   the regular histogram on them. Its loss is at most
   $d^{-2}\int f'^2+w^2\le\lambda^{-2}n^{-2/3}\int f'^2+w^2$, and $a\le\frac12$ gives
   $L(\widehat H)\le12\lambda^{-2}n^{-2/3}\int f'^2+48v^2+24w^2$.

Since $n^{2/3}E[(a^2L(C_\lambda)+v^2+w^2)]\to0$, for every $\eta>0$

$$
\limsup_n n^{2/3}E L(\widehat H_n)\le(1+\eta)G_f(\lambda)+\frac{12}{\lambda^2}\int_0^1 f'^2 .
$$

Let $\lambda\to\infty$ and $\eta\to0$. Then $G_f(\lambda)\to C\int(f|f'|)^{2/3}$ by
[budget_top](lean/Tolerance/Budget.lean). The lower bound is the oracle's
own limit. $\square$

~~~sh
lake build +ResidualRule:olean
lake env lean oracle/lean/ResidualRuleCheck.lean
~~~

The audit file states the theorem for one rule fixed before the density, the
menu with its forced cuts, and the choice of the number of blocks. It uses only
propext, Classical.choice and Quot.sound.

**What it does not say.** The grid has $G$ of order $n^{5/12}$ cells. An evenly
spaced grid costs a fraction of order $(G/n^{1/3})^{-1/2}$, here $n^{-1/24}$.
In [simulations](sim/jh/README.md#the-grid-of-the-theorem) with $n=10^6$ the
rule has 2.0 to 2.3 times the oracle's loss on this grid, and 1.3 to 1.5 times
on a grid 16 times finer. The theorem is stated for the first grid only.

### Sufficient conditions for other designs

[Design.transfer](lean/IntrinsicBudget.lean) applies to a finite pool
at each sample size. Counts determine a nonempty menu of valid capped
partitions and a trend subspace $P$ admitting orthogonal projection.
The theorem requires two estimates for each density.

1. **Quality of the menu** (SharpMenu). Let $R_n$ be the smallest true
   loss in the menu. Require $n^{2/3}E R_n\to G_f(\lambda)$ and
   $\sup_n E[(n^{2/3}R_n)^2]<\infty$. The count-based minimizer for
   this comparison exists by Design.comparator and may depend on $f$.
   Design.sharpMenu_of_access proves both estimates from access to
   near-optimal paths at each positive price, retention of those paths
   whenever they fit the cap, and a feasible reference with bounded
   scaled second moment.
2. **Projection bounds** (Control). On each nonsingleton menu, find a
   subspace $Q$ such that for every $y\in P$ and every eligible
   empirical histogram $H$,
   $$
   \|(I-\Pi_Q)y\|\le a\|y\|,\qquad
   \|(I-\Pi_P)f\|\le v,\qquad
   \|\Pi_Q(H-f)\|\le w.
   $$
   The bounds must read counts, with $0\le a\le 1/2$,
   $E a^2\to0$ and $n^{2/3}E(v^2+w^2)\to0$.

These imply both limits for every measurable exact residual minimizer.
For example, changing the trend while retaining the dyadic menu preserves
Model.sharpMenu. Only the projection bounds need to be checked again.
Changing the menu can affect both checks, since the noise bound must
hold for every eligible partition. Approximate minimization would
require a further argument.

### Regular comparator and fallback

[Regular.scaled_second](lean/Intrinsic/Reference.lean) uses the largest
power of two $b$ at most $\min(B_n,K_n)$, where $K_n=2^{\mathrm{level}(n)}$.
If any pinned path fits, its bin count is at least the number of mandatory
subblocks. By dyadic nesting the regular $b$-bin histogram then respects
every pin. Otherwise this same histogram is the fallback.

The proof transfers the fourth moment of the empirical noise through
[Regular.integral_indices](lean/Intrinsic/CellSample.lean), valid for any
positive number of cells. With $D=\int_0^1 |f'(x)|^2\,dx$, the result is

$$
E[(n^{2/3}L(H_b))^2]\le 2\big((1+2/\lambda)^2 D\big)^2+768.
$$

### Oracle comparison on the pinned grid

[Dyadic.capped_witness](lean/IntrinsicBudget.lean) needs only the compact
H¹ density hypothesis and positive $\lambda$ and $\varepsilon$. With
probability tending to one, there exists a partition $P$ on the fine grid
that includes the count-selected mandatory cuts, has at most
$J_n=\lfloor\lambda n^{1/3}\rfloor$ bins and satisfies

$$
|n^{2/3}L(P)-G_f(\lambda)|\le\varepsilon,\qquad
0\le n^{2/3}(L(P)-L^*_{J_n})\le\varepsilon.
$$

[Dyadic.Model.oracle_mean](lean/IntrinsicBudget.lean) upgrades this to
convergence of the scaled expected loss of the best path on the capped
grid, including fallback, to $G_f(\lambda)$. The regular comparator controls
exceptional samples. This path can depend on the unknown density.
Dyadic.affine_geometry supplies the deterministic bounds that transfer
this result to the count-based residual minimizer.

[RoundPool](lean/Intrinsic/RoundPool.lean) rounds the block nodes down.
For fixed mesh parameter $q$, each candidate bin has length at most
$2q/n^{1/3}$ for large $n$. Only one block can straddle a point, giving
at most $(q^2+1)^2$ candidates there. The proof joins priced optimal
paths on the rounded blocks. [RoundError](lean/Intrinsic/RoundError.lean)
bounds their cost using the single-bin rounding estimate and the expected
squared mass errors on endpoint strips. [Rounded](lean/Intrinsic/Rounded.lean)
proves Rounded for every compact H¹ density. The auxiliary error factor
can be chosen after fixing the failure probability, while the pool stays
fixed. Combining this with the mandatory cuts gives Rounding.price_access.

[CellSample](lean/Intrinsic/CellSample.lean) proves the exact expectation
identity between the finite law and the iid sample using disjoint half-open
cell products. [CountChoice](lean/Intrinsic/CountChoice.lean) rewrites the
ordered-pair criterion using the count vector, including the diagonal
correction. It transports the selected depth, angle, affine bias and
subblock noise bounds. The scale and its tie-breaking use counts alone.

[Menu](lean/Intrinsic/Menu.lean) proves measurable selection and
integrability using the finite range of the table of empirical masses.
[Capped](lean/Intrinsic/Capped.lean) handles filtering and fallback.
[MeshBudget](lean/Intrinsic/MeshBudget.lean) shows how to choose a fixed
block mesh at a given accuracy and failure probability. [Budget](lean/Intrinsic/Budget.lean)
uses unrestricted lower bounds at neighboring prices and a single
positive-price witness to recover the cap. This works even when the
maximizing price is zero. The second moment controls exceptional samples.

~~~sh
lake build IntrinsicBudget.Sharp
lake env lean oracle/lean/IntrinsicBudgetCheck.lean
~~~

## Upstream oracle comparison

At [upstream cff77b5](https://github.com/JonasMoss/phorogram/tree/cff77b5/oracle/lean/SharpRisk),
Main.lean and GridRisk.lean state sharp_oracle_risk and grid_sharp_risk
for compact H¹ densities. The proof uses finite Gaussian chains. The
latter theorem's growth hypothesis matches Dyadic.fine_growth exactly.
The budget target imports the upstream priced and capped limits.
The grid theorem allows arbitrary subsets of the fine grid.
Requiring the selected boundaries is an additional restriction.

[Pins](lean/Intrinsic/Pins.lean) proves a local estimate for adapting
the rounded comparison in upstream GridStep.lean. Suppose a fixed cut
splits a bin. On either side the fragment can be chosen from at most
$r$ fixed intervals. For any choice of endpoints based on the full
sample, the expected increase in integrated loss is at most $2rM/n$.
Indeed the bias decreases, and each possible fragment has expected
frequency noise cost at most $M/n$, uniformly in its positive length.

[Cuts](lean/Intrinsic/Cuts.lean) proves simultaneous insertion for the iid
law. If at most $m$ possible bins straddle each cut and no candidate
straddles two, each cut has at most $2m$ possible fragments. For price
$t$ the sum of charges dominates the increase in $nL+t\,\#\text{bins}$
for **every** starting partition from the pool. Its expectation is at
most $\#\text{cuts}\,(t+2mM)$ with $M=2+\int_0^1 |f'|^2$.

[DyadicCuts](lean/Intrinsic/DyadicCuts.lean) chooses a deterministic dyadic
cover with at most $c n^{1/3}$ cells for large $n$. Taking $c$ small
ensures the spacing condition and controls the charges by Markov's
inequality. With high probability the selected mandatory dimension is
below the cover threshold, so nesting supplies every required boundary.
The theorem repair_count_rule combines this with Rounded. The cover
appears only in the proof.

## What remains

The [manuscript](note/histograms.tex) gives the oracle normalization
$r_n=n^{2/3}$ and $\ell=C_{\rm Br}\int |ff'|^{2/3}$, with simulation
estimate $C_{\rm Br}\approx0.219$. The limit concerns empirical-mass
histograms allowed to choose arbitrary intervals after sampling.

The compact budget audit checks 51 results, including Design.transfer,
Dyadic.every_minimizer and Dyadic.attainment. The
[estimator without a budget](#the-rule-without-a-budget) has its own audit.

The whole-line extension additionally requires countably many cells and
tail control. The upstream route avoids needing a Brownian localization
theorem. Identifying its Gaussian constant with the Brownian definition
in the manuscript is a separate question. No Lean statement here certifies the floating-point
solver or the simulation estimate.
