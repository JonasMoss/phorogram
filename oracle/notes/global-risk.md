# A global statistical test for the homogeneous histogram gap

## What is being compared?

In the [unit-slope Brownian experiment](homogeneous-gap.md), observe
$Y(x)=x^2/2+W(x)$ on $[0,L]$. Fit a histogram by maximising
$\sum_I(\Delta Y_I)^2/l_I-\lambda m$ over all partitions with $m$
bins of lengths $l_I\ge\delta$. Put
$$
 R(\delta,\lambda)=\liminf_{L\to\infty}\frac1L E\left[
    \sum_I \frac{l_I^3}{12}+\sum_I\frac{(\Delta W_I)^2}{l_I}\right].
$$
The two terms measure squared bias and fitted noise. Optimised
deterministic regular bins attain $r_*=3/(2\sqrt[3]6)=0.8254818122\ldots$.

**Result.** The combined procedure gives the simultaneous 99% lower
confidence bound
$$
 \boxed{\inf_{\delta>0,\ \lambda\ge0} R(\delta,\lambda)\ge0.83.}
$$
This is a statistical certificate of a gap of at least 0.00451818
over the regular benchmark. The deterministic inequality remains
open. The guarantee assumes independent uniform bits for the operating
system random stream and the binary64 model in the hand audits.
There is no Lean proof of this global comparison.

All 3,376 new blocks and 896 previously collected focus blocks entered
the calculation. All groups cleared 100 without midpoint refinement.
The [combined checker output](../sim/homogeneous/global-results.txt)
records the following results. Products are rounded down for display.

| Group | Blocks | Smallest product |
|:---|---:|---:|
| Previous focus, raw threshold 0.003 | 896 | 6,340 |
| Small | 720 | 1,871 |
| Tip | 192 | 279 |
| Outer | 704 | 801 |
| Belt | 832 | 311 |
| High | 384 | 518 |
| Top | 192 | 42,465 |
| Right | 352 | 5,181 |

The weakest product comes from the relaxed interval at prices
13.4 to 16. Product size reflects both sample size and the comparison
used. It does not locate a minimum of the true risk.

![The global coverage map](../sim/homogeneous/global-risk.png)

The star marks the original tuning $(1.58,0.24)$. Colours distinguish
arguments and meshes. They do not encode estimated risk. The vertical
axis at zero width represents a limit of positive floors. The experiment
requires $\delta>0$.

The statement concerns the infimum of the pointwise limiting lower
expected risks. It allows a fitting score deficit of expectation $o(L)$
at each fixed parameter. It does not cover a price or width chosen
from the same data, a sequence of parameters varying with $L$, or all
nonhomogeneous densities. It also does not assert that the noise alone
exceeds the bin count at every tuning.

## Closing the unbounded domain

1. The [elementary merge identity](gap-analytic.md) gives
   $R\ge\max\{\delta^2/12,(\lambda/(6\sqrt{12}))^{2/3}\}$.
   Thus $\delta\ge3.156$ or $\lambda\ge16$ implies $R>0.83$.
   We use these weaker cutoffs to avoid depending on the more
   elaborate analytic exclusions. The finite calculation reaches
   $5.65^{2/3}>3.156$ and price 16.
2. For $0<\delta\le1$, restrict the lower comparator to floor one
   and allow **all** positive lengths in the upper comparison. With
   $t=1,s=\lambda$ this gives one common test for arbitrarily small
   floors. This works because the full-risk perturbation cancels
   the squared noise from the upper program.
3. For $\delta\ge1$ set $t=\delta^{3/2}$ and $s=\lambda/t$.
   The [previous focus test](tessellation.md) handles
   $1.6\le t\le2.5$ and $0\le\lambda\le1$. Its raw margin
   already passes at 0.003, sufficient for
   $r_*+1.1696(0.003)/0.65>0.83$. The original test settings and
   data are unchanged.
4. The new meshes below span the complement. All figures in the price
   column are the prices **at vertices**. Edges are straight in $(t,s)$.

| Mesh | Range in $t$ | Prices | Pieces |
|---|---|---|---:|
| small | relaxed | 0 to 13.4 | 11 intervals |
| tip | relaxed | 13.4 to 16 | 1 interval |
| outer | 1 to 1.6 and 2.5 to 4.3 | 0 to 1.02 | 42 triangles |
| belt | 1 to 4.3 | 0.99 to 3.5 | 88 triangles |
| high | 1 to 4.3 | 3.35 to 13.4 | 60 triangles |
| top | 1 to 4.3 | 12.6 to 16 | 10 triangles |
| right | 4.3 to 5.65 | 0 to 16 | 24 triangles |

In a strip $a\le t\le b$ a chord at price $p$ maps back to
$pt(a+b-t)/(ab)$, between $p$ and $p(a+b)^2/(4ab)$. This upper
bound matters for **bottom** edges. The new bands overlap enough to
cover the bows of their bottom edges even where neighbour meshes
have different vertices. The [checker](../sim/homogeneous/global-check.py)
verifies this by rational inequalities. The [mesh generator](../sim/homogeneous/global-mesh.py)
lists every strip and diagonal. Along with the old 60 triangles
there are 284 triangles and 12 relaxed intervals.

## The finite reduction

For either scaling let $N$ be the sum of squared noise increments
divided by lengths, $B$ the sum of cubed widths divided by 12 and
$X=\sum_I\int_I (x-\mathrm{mid}_I)\,dW(x)$ by integration by parts.
Work in scaled units. At the full tilt,
$$
 F=N/t-tB-2X-sm,\qquad G=-2tB-2X-sm.
$$
An $F$-maximiser has loss divided by $t$ at least
$\max F-\max G$, by testing it in $G$. Restricting the first maximum
or enlarging the second preserves this direction. In the relaxed
case apply this first for each original positive floor, then bound the
second maximum uniformly by the common lattice program.

Use $T=128,h=1/64,K=14$. Let $A$ denote the full continuous lower
maximum of $F$ per block length at floor one, replacing the common
twice-area integral by the grid trapezoid of identical expectation.
Let $U$ be the sliding upper maximum for $G$ with cell minima and
shift $z$. Interpolate the supplied shifts affinely on each triangle.
The [finite reduction, sections 2–4](homogeneous-gap.md) gives
$$
 H=A+z-U-th^2/6-10^{-7}-0.83t^{-1/3},\qquad
 R-0.83\ge t^{1/3}EH .
$$
For clarity, the lower programs concatenate across blocks. In the
upper program an independent phase rounds cuts to left grid points
while preserving lengths in conditional mean. Collapsed edges in
the relaxed case cost nothing to delete because the price is
nonnegative. Endpoint values enter linearly with negative coefficients
so that cell minima dominate, even at selected cuts. The cubic rounding
allowance is $th^2/6$. The midpoint splitting bound for omitted long
edges is at most
$$
 \frac8h\frac{\exp(4-14^3/70)}{1-\exp(-3\cdot14^2 h/70)}<10^{-7},
$$
using $s\le16$. Each interior edge is counted in $(T-l+h)/h$
sliding windows, giving weight $T/(T-l+h)$. The upper maximum
is affine on each fixed path before maximisation in $(t,s,z)$.
Hence it is convex on each face, including the relaxed price intervals.

## How one confidence level covers all tunings

At vertex $i$ take any feasible traced lower fit on the same sample
used for all vertices of its face. Let $d_i$ be its version of $H$
and $g_i=(-B_i-N_i/t_i^2,-m_i)/T$ its lower score gradient.
For a parameter $x=\sum_i w_i x_i$ in the face, the lower maximum
dominates the weighted average of the tangent planes there. Bound
$U$ and the convex target by their chords. Thus as in the
[focus comparison](tessellation.md),
$$
 H(x)\ge\sum_{ij}w_iw_j M_{ij},\qquad
 M_{ij}=\tfrac12[d_i+d_j-(g_i-g_j)\cdot(x_i-x_j)].
$$
The sum uses ordered pairs. Only the symmetric entries are stored.
The [rounding audit](global-arithmetic.md) gives lower estimates
$m_{rij}$ on block $r$ after deducting 0.0005. At any fixed witness
$x$ with $R(x)<0.83$ one has $EH(x)<0$, and by the
[tail bound](global-tail.md) $E(-c-H(x))_+\le10^{-5}$ for the
mesh scale $c$. Therefore the process
$$
 \prod_{r=1}^n\frac{(c+H_r(x))_+}{c+10^{-5}}
$$
is a nonnegative supermartingale starting at one. Its probability of
ever reaching 100 is at most 1%. Treat any aborted draw or nonpositive
reported numerator as failure to reject.

Write $P_{ij}=\prod_r (c+m_{rij})/(c+10^{-5})$ on successful runs.
The witness process dominates $\exp(\sum w_iw_j\log P_{ij})$ by
weighted AM–GM. The smallest entry suffices. A sharper check splits
a triangle into four at edge midpoints. If vertices of a subtriangle
are half sums of original vertices, its log-matrix entries are averages
of four original entries. A repeated vertex represents an original
corner. Thus integer products of four original numerators and comparison
against the fourth power of the threshold times the denominator check
the same inequality without evaluating logarithms. This deterministic
refinement needs no new random samples or multiplicity adjustment.

If the global claim is false, fix **one** bad parameter. It either
belongs to the pre-existing focus test, whose original 99% procedure
must then falsely pass, or to one of the new meshes. In the latter case
fix a covering face before drawing the new validation data, conditional
on design information including the old study. Passing **every** group
requires the bad parameter's process to cross 100. Each case therefore
has false-rejection probability at most 1%. This is an intersection–union
test. It does not rely on independence between meshes. The coverage
statement is for the combined procedure, including the randomness of
the earlier focus experiment. The 99% guarantee is not conditional on
already knowing that experiment passed.

## Rechecking

From the repository root, `python3 oracle/verify_gap.py quick` replays
the saved experiment in a temporary directory. It compares the entire
text report and the seven face tables byte for byte. The
[full check](knot-noise.md#how-to-recheck-the-calculation) adds the
[regression](../sim/homogeneous/global-regression.py) against scalar
long-double arithmetic on a separate deterministic stream.

For just the statistical decision run `python3 global-check.py` in
[the experiment directory](../sim/homogeneous/). A failed group returns
a nonzero exit status. Giving group names restricts the decision to
those groups. `--partial` uses complete blocks only. Both options skip
the focus check, so a successful restricted run gives no global decision.
On a complete run `--report` writes face tables in the current directory
and can overwrite saved tables.

The checker uses the standard library. It reads the saved input vertices,
scores and gradients, verifies the analytic and geometric inequalities,
recomputes products with integers and includes the earlier validation.
To recreate the plot use `MPLCONFIGDIR=/tmp/hist-mpl python3 global-plot.py`
with NumPy and Matplotlib. See the [plan](../sim/homogeneous/global-plan.txt)
and [driver](../sim/homogeneous/global.sh). For instance a new relaxed
run can be made with `bash global.sh 720 1 <global-small.in >fresh.txt`.
Use flag 0 on all meshes except small and tip. The data retain scores,
not the random inputs. Do not replace an unsuccessful experiment.
