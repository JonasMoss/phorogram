# How much noise comes from moving the knots?

In the [unit-slope Brownian model](homogeneous-gap.md), the troublesome
point $(\delta,\lambda)=(1.58,0.24)$ is a difficulty for a proof
bound. It need not minimise actual risk. Here is a way to measure
what is going on there, with separate results for finite lattices,
single splits and the unrestricted continuous problem.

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
