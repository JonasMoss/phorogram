# How much noise comes from moving the knots?

In the [unit-slope Brownian model](homogeneous-gap.md), the troublesome
point $(\delta,\lambda)=(1.58,0.24)$ is a difficulty for a proof
bound. It need not minimise actual risk. Here is a way to measure
what is going on there, with separate results for finite lattices,
single splits and the unrestricted continuous problem.

The [independent refit](#a-uniform-gap-for-independent-refitting) has a strict
gap at all floors and prices. Reusing the data increases the mean noise
[over a range of floors and prices](knot-tilt.md#positive-excess-at-the-penalised-count).
Its effect at the target tuning is still open.

A [longer-block statistical test](knot-test.md) now gives a finite-sample one-sided confidence bound at this point, conditional on the sampling and arithmetic assumptions there.

## The comparison

Observe $dY=x\,dx+dW$ on $[0,L]$. Maximise
$\sum_I(\Delta Y_I)^2/l_I-\lambda m$ over partitions with $m$ bins of
lengths $l_I\ge\delta$. Write $B=\sum l_I^3/12$ and
$N=\sum (\Delta W_I)^2/l_I$. Integrated squared error is exactly $B+N$.
Freeze the fitted knots and refit heights with independent noise.
Conditional on the knots, expected loss becomes $B+m$. So define
$K_L=E[(N-m)/L]$. The [comparison proof](knot-tilt.md) also shows that
using equal bins **on the original data at the selected count** instead
of the baseline $m$ changes the expected noise per length by at most
$O_\delta(\sqrt{\log L/L})$.

With $x=m/L$ and $r_*=3/(2\sqrt[3]6)$, the following identity separates
three contributions to the observed gap.
$$
 \frac{B+N}{L}-r_*=
 \underbrace{x+1/(12x^2)-r_*}_{\text{count}}+
 \underbrace{B/L-1/(12x^2)}_{\text{unequal widths}}+
 \underbrace{(N-m)/L}_{\text{reuse of noise}} .
$$
Only the first two terms have an automatic nonnegative sign.

## A uniform gap for independent refitting

**Theorem (Lean).** In the unit-slope experiment with continuous
Brownian paths and measurable evaluations, there are absolute $c,A>0$
such that for $L\ge A$, on one measurable event of probability at
least $1-A/L$,
$$
 B+m+e_L\ \ge\ (r_*+c)L
$$
simultaneously for **every** feasible partition, $0<\delta\le L$
and $\lambda\ge0$. Here $e_L$ is the global penalised score deficit.
For any such choice, even with floor and price chosen from the data,
$$
 E(B+m)+E e_L\ \ge\ (r_*+c)(L-A).
$$
The expectation bound allows infinite expectations and requires $B+m$
to be measurable. [`Free.Refit.independent` and `Free.Refit.independent_mean`](../lean/HaarRisk/KnotRefit.lean)
prove these statements for the conditional cost $B+m$.
For a second Brownian path $V$ on a separate probability space,
[`Free.Refit.fresh` and `Free.Refit.fresh_mean`](../lean/HaarRisk/KnotFresh.lean)
identify $B+m$ with the expected loss of fitting the heights using
$V$ at the frozen cuts and prove the bound for the iterated expectation.
Each bin contributes one unit of noise because the variance of its
increment equals its length. No human has read this.

For the original fit, assume integrability of the loss, $N-m$ and
the fitting deficit. [`Free.Refit.reuse_mean`](../lean/HaarRisk/KnotFresh.lean)
gives the finite bound
$$
 E(B+N)+E e_L\ \ge\ (r_*+c)(L-A)+E(N-m).
$$

**Corollary (Paper).** Independent refitting has a strict asymptotic
gap in expectation if $Ee_L=o(L)$. For $e_L=o_P(L)$, the conditional
risk $(B+m)/L$ exceeds $r_*+c'$ with probability tending to one for
every $0<c'<c$. For the original fit at fixed parameters and
$Ee_L=o(L)$,
$$
 R(\delta,\lambda)\ge r_*+c+\liminf_L K_L.
$$
To approach $r_*$, some fits would have to save a strictly positive
amount of noise per unit length by reusing the data. No human has read this corollary.

**Proof.** For reference width $d>0$ use the [three peaks](knot-stein.md#three-peaks-force-a-movable-cut)
with block length $26d$ and peak height 12. Here $d$ is independent
of the actual floor. The success tests use only the path in their
own block and are independent, with a common lower probability
$p_d>0$. Call a width good if it lies in $[0.96d,1.04d]$.

Suppose every bin meeting the interior of a successful block in
positive length is good. Its first two windows cannot both contain
cuts. Such cuts would be between $7.375d$ and $7.625d$ apart.
Seven good widths are too short and eight are too long.

In the coordinates of the block let $x$ be a missed centre. Take the
left endpoint of the bin containing $x-1.1d$ and the right endpoint
of the bin containing $x+1.1d$. Each retained endpoint is between
$1.1d$ and $2.14d$ from $x$. All cut ordinates between them, including
the endpoints, have magnitude at most one in the centred path.
At most six bins contribute, giving fitted energy at most
$24/(0.96d)=25/d$. Replace all intermediate cuts by $x$. Both new
widths exceed the floor, and there were at least two bins before the
change. The price cannot increase. The new energy is at least
$2(12-2)^2/(3d)$, so the score improves by at least $1/d$
([`Free.Refit.improve`](../lean/HaarRisk/KnotRefitBlock.lean)).

The changes preserve all cuts in the other blocks. A bad bin of
length $l$ can meet at most $2+l/(26d)$ blocks. For the number
$S_L$ of successes [`Free.Refit.count`](../lean/HaarRisk/KnotRefitCount.lean)
therefore gives
$$
 26d S_L\le 26d^2 e_L+\sum_{l_I\ \mathrm{bad}}(l_I+52d).
$$
Set $g_z(l)=(l-z)^2(l+2z)/12$ and $G_z=\sum_I g_z(l_I)$.
For $0.98d<z<1.02d$ every bad width satisfies
$g_z(l)\ge d^2(l+2z)/30000$. Consequently
$$
 26d S_L\le M_d(e_L+G_z),\qquad
 M_d=\max(26d^2,2400000/d^2,3000).
$$
With $n=\lfloor L/(26d)\rfloor\ge1$, Chebyshev gives
$S_L\ge p_dn/2$ except with probability at most $4/(p_d^2n)$.
Since $L\le52dn$, this gives $e_L+G_z\ge p_d L/(4M_d)$.
At $z=d=6^{1/3}$ the [width identity](knot-tilt.md#what-to-measure)
is $G_z=B+m-r_*L$. Enlarge $A$ to absorb the exception probability
and integrate the bound on the good event.

### Unequal widths and spare length

**Theorem (Lean).** In the same setting, fix any compact
$K\subset(0,\infty)$. There are $c_K,A_K>0$ such that for $L\ge A_K$
the following inequalities hold simultaneously for every positive floor,
nonnegative price and feasible partition outside an exceptional set
of outer probability at most $A_K/L$.
$$
 \begin{aligned}
 G_z/L &\ge c_K-e_L/L &&\text{for all }z\in K,\\
 B/L-(L/m)^2/12 &\ge c_K-e_L/L &&\text{if }L/m\in K,\\
 1-m\delta/L &\ge c_K-e_L/L &&\text{if }\delta\in K .
 \end{aligned}
$$
See [`Free.Refit.compact`](../lean/HaarRisk/KnotRefitProb.lean) and
[`Free.Refit.holds_band` and `Free.Refit.jensen_eq`](../lean/HaarRisk/KnotRefitWidth.lean).
No human has read this.

**Proof.** Use a finite cover by intervals $(0.98d,1.02d)$ and take
a union bound. The first inequality follows from the preceding count.
At $z=L/m$, $G_z=B-Lz^2/12$. When $\delta$ is in the interval,
a bad feasible width has $l>1.04d$ and $l+52d\le3000(l-\delta)$.
Summing $l-\delta$ gives the spare length $L-m\delta$.

The last bound matters when applying the [many-cut noise
comparison](knot-tilt.md#many-movable-knots-near-the-largest-count).
That result concerns small positive spare length per bin. Neither
argument locates its threshold relative to the typical penalised count.

## Fix the count before seeing any data

At $L=50.56$, lattice step $1.58/128$, we ran both fits on each of
512 independent paths. The prescribed count is 24, close to the
usual selected count. The fixed-count fit is independent of price.

| Fit | Mean excess noise per length | Monte Carlo SE | Mean risk per length |
|---|---:|---:|---:|
| Optimise locations only | 0.27854 | 0.01136 | 1.19137 |
| Also select count at price 0.24 | 0.30008 | 0.01195 | 1.19782 |
| Paired change | 0.02154 | 0.00310 | 0.00645 |

Thus about 93% of the free fit's estimated excess persists at this
one prescribed count. The paired change depends on which fixed count
we choose. It includes changes in the locations as well as the count.

## Longer intervals and nearby settings

On 256 paths of length 202.24, with the same paths at each resolution,
the free-count estimates are

| Steps per minimum width | Excess | SE | Risk |
|---:|---:|---:|---:|
| 16 | 0.18445 | 0.00724 | 1.09620 |
| 32 | 0.23649 | 0.00763 | 1.14233 |
| 64 | 0.28372 | 0.00815 | 1.18408 |
| 128 | 0.31876 | 0.00843 | 1.21628 |
| 256 | 0.34075 | 0.00856 | 1.23744 |

At the finest mesh, mean $N/L=0.82440$ against $Em/L=0.48365$.
The gap of 0.41196 consists of 0.01495 from count, 0.05626 from
spacing and 0.34075 from reuse (83%). At resolution 128, quadrupling
the horizon to 808.96 gives 0.31785 (SE 0.00619, 96 paths).
Mesh effects remain substantial. These numbers do not estimate
the continuum value to the precision of the reported sampling errors.

A separate sweep (160 common standardised paths, $L=128\delta$,
64 steps per floor) gives the following excess per length.
Standard errors range from 0.0082 to 0.0121.

| Floor | Price 0 | Price 0.24 | Price 0.48 |
|---:|---:|---:|---:|
| 1.42 | 0.471 | 0.448 | 0.404 |
| 1.58 | 0.292 | 0.261 | 0.216 |
| 1.74 | 0.165 | 0.135 | 0.097 |

## What can be proved in the continuum?

* [One mandatory free cut](knot-two.md) adds strictly positive expected
  noise whenever it can move. A Gaussian normal-cone calculation gives
  an explicit lower bound, even for general square-integrable signals.
* [Optional split](knot-stein.md) on a deterministic interval of length
  four gives $E(N-m)>0.10276$ at the target and $>0.026$ throughout
  $[1.54,1.62]\times[0,0.25]$. No third bin fits. The proof uses a
  Brownian bridge contrast and allows rejection of the split. These
  bounds add on blocks with forced boundaries. Conditioning on neighbours
  selected by a global fit would change the noise law. The same note
  gives a restricted three-bin menu where expected excess is negative.
* **Lean.** [Selection from a fixed tree](knot-stein.md#selection-from-a-fixed-tree)
  in Gaussian Haar coordinates gives a joint lower bound even when $E(N-m)<0$
  ([`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean)). The
  [cubic dependence on the width cost](knot-stein.md#how-much-width-cost-must-remain)
  is sharp for restricted menus ([`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean)).
* **Lean.** The bound extends to selection
  among [subexponentially many trees](knot-stein.md#choosing-a-tree-on-the-same-data)
  ([`Many.brownian_many`](../lean/HaarRisk/KnotBrownian.lean)).
  With a fixed positive minimum width and nonnegative price, even
  exponentially many preassigned trees leave a
  [positive deficit per length in fitting score](knot-stein.md#why-preassigned-trees-miss-the-free-optimum)
  ([`ListGap.tree_comparison`](../lean/HaarRisk/KnotListGap.lean)).
* [Many movable knots](knot-tilt.md#many-movable-knots-near-the-largest-count)
  gives a positive sign for the full search over locations near the
  largest count, with positive slack. The [spare length bound](#unequal-widths-and-spare-length)
  explains the limitation for a free count.
* [Penalised count](knot-tilt.md#positive-excess-at-the-penalised-count)
  gives explicit ranges with positive asymptotic excess, even when both
  locations and count are free. The argument uses the score earned by
  choosing a cut on a tilted Brownian bridge.
* [Unrestricted many-knot comparison](knot-tilt.md) reduces a lower
  bound for $\liminf K_L$ to a finite expectation. For $q>0$, subtract
  $q(N-m)$ from the original fitting objective. The drop in its **maximised**
  value divided by $q$ underestimates the selected excess, since one
  can keep the original optimiser. The comparison uses feasible cuts for
  the original maximum and a two-state Brownian cell bound for the tilted
  maximum. It allows arbitrarily many bins and accounts for off-grid cuts.

### A concrete remaining inequality

At $t=1.58^{3/2}$ use $T=128$, $h=1/128$, $K=14$,
$z=(0.24t)^{2/3}/t$, $q=0.225$. In the notation of the comparison,
take the lower program $A$ on grid points, true cell minima and the
largest of the 32 right subgrid ordinates in each cell. Restrict its
edges to lengths in $[1,10]$. Use the coupled two-state $U_q$. Proving
$$
 E[A+z-U_q]>th^2/12+10^{-7}
$$
would prove strict asymptotic excess at this point. The table reports
**estimates of the lower bound** after subtracting the right side
and multiplying by $t^{1/3}/q$. Each row uses independent paths.
The first three are exploratory. The last used a single tilt chosen
before generating those paths.

| Steps per floor | Extra subgrid peaks | Tilt | Paths | Estimate | SE |
|---:|:---:|---:|---:|---:|---:|
| 64 | no | 0.25 | 128 | −0.01262 | 0.01058 |
| 128 | no | 0.25 | 96 | 0.03339 | 0.01213 |
| 64 | yes | 0.25 | 128 | −0.00129 | 0.01009 |
| 128 | yes | 0.225 | 160 | 0.02789 | 0.01040 |

The independent check is about 2.7 estimated standard errors above
zero. This supports pursuing the inequality. A certified expectation
bound remains open, even at this point. No interpolation over nearby
prices or floors is implicit here.

## Reproduction and checks

From [the experiment directory](../sim/homogeneous/) run
`bash knot-run.sh` with GNU C++17, OpenMP and Python with NumPy.
The script regenerates the CSV files. For analysis alone run
`python3 knot-se.py knot-holdout.csv` and inspect
[the decomposition table](../sim/homogeneous/knot-summary.csv).
Each standard error uses independent paths as units. Grid settings
within one simulation share paths. The fixed-count CSV stores fixed
then free for each replicate. Its price column records the free fit's
price. The report subtracts the fixed row before computing paired SEs.

The free lattice program has no edge cutoff. If a path ending at $j$
beats reaching $j$ directly from $i$ by more than one price, inserting
$j$ dominates that last start $i$ for all future ends at least one floor
beyond $j$, by the sum-of-squares splitting identity. The code checks
against unpruned fits on the first three paths for rates up to 64,
checks traceback scores, and compares paired optima at the same count.
In the summary, `reuse` is the target. The auxiliary `cross` column
is the trapezoid estimate of $-X/L$ in the comparison notation.
`optimism` adds this to reuse, a distinct covariance diagnostic.
The trapezoid integrates the conditional mean given uniform grid values.
For the secant calculation only the unconditional zero mean of the
common integral is needed. All numerical runs use floating point.
