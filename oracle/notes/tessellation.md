# A simultaneous risk comparison over the 60 focus triangles

[The global statistical comparison](global-risk.md) combines the focus experiment, seven additional meshes and the elementary exterior bounds.

## Result and scope

Consider the [unit-slope experiment](homogeneous-gap.md) with
$Y(x)=x^2/2+W(x)$ on $[0,L]$. Fit the partition maximising
$\sum_I (\Delta Y_I)^2/l_I-\lambda m$ over all partitions with
$m$ bins and minimum width $\delta$. For the selected bins put
$$
 R(\delta,\lambda)=\liminf_{L\to\infty}\frac1L
 E\left[\sum_I\left(\frac{l_I^3}{12}+\frac{(\Delta W_I)^2}{l_I}\right)\right].
$$
The full [focus region](gap-sweep.md) is
$$
 \mathcal D=\{(\delta,\lambda):1.6\le\delta^{3/2}\le2.5,
 \quad 0\le\lambda\le1\}.
$$
This includes zero penalty and covers $1.368\le\delta\le1.842$.
The comparator is the optimally spaced regular histogram with
$r_*=3/(2\sqrt[3]6)=0.8254818122\ldots$.

**Simultaneous 99% lower confidence bound.** On 896 fresh blocks
the test gives
$$
 \boxed{\inf_{(\delta,\lambda)\in\mathcal D}
 [R(\delta,\lambda)-r_*]\ge 0.0221285,\qquad
 \inf_{(\delta,\lambda)\in\mathcal D}R(\delta,\lambda)\ge0.84761.}
$$
All 60 triangles passed the single fixed-region test. Among 42 diagonal
and 101 off-diagonal products, the minimum was 24,287.32 at zero
excess, compared with a required 100. Inversion gave a raw lower
bound of 0.012297849. The limiting edge connects indices 24 and 31,
i.e. $(t,\lambda)=(2.2,0)$ and $(2.35,0.2)$. This includes the cost
of interpolation and does not locate the optimiser of actual risk.

![Validation across the 60 triangles](../sim/homogeneous/tessellation.png)

The colours show the smallest test product per triangle on a log scale.
They measure the strength of the comparison and do not estimate risk.
The previous [two triangles](knot-triangle.md) specifically tested
excess noise over independent refitting at fixed knots. The present
test uses the **sum** of squared bias and noise. It makes no claim
that noise alone has strictly positive excess throughout this region.

This is a statistical statement conditional on the sampling and
arithmetic assumptions below. It concerns the infimum of pointwise
long-horizon liminfs. It does not allow selecting tuning parameters
from the same observations as the histogram. The wider parameter
domain in [the analytic exclusions](bin-response.md) extends beyond
the focus region. Its older full sweep is diagnostic. A deterministic
strict inequality, even on the focus region, remains open.

## Why the comparison works

Set $x=(t,s)=(\delta^{3/2},\lambda/t)$ and use floor-one units.
Write $N=\sum(\Delta W_I)^2/l_I$, $B=\sum l_I^3/12$ and
$X=\sum_I\int_I (x'-\mathrm{mid}_I)\,dW(x')$ by integration by parts.
Original loss is $N+t^2B$. At $q=0.65$ use
$$
 F=N/t-tB-2X-sm,\qquad G=F-q(N/t+tB).
$$
An optimiser of $F$ tested in $G$ gives
$q(N/t+tB)\ge\max F-\max G$. We use the [fractional comparison](fractional-gap.md)
with the [two coupled extrema](knot-tilt.md) instead of a one-state
endpoint allowance. Take $T=128,h=1/64,K=10,z=0.45$. Let $A$ be
the full continuous block maximum of $F$ per length, using the common
trapezoid in place of twice the integral of the Brownian path, which
preserves expectation. Let $U$ be the two-state sliding upper program
for $G$ with shift $z$. Then
$$
 H(x)=A(x)+z-U(x)-(1+q)th^2/12-10^{-7}-qr_*t^{-1/3},
 \qquad R(\delta,\lambda)-r_*\ge t^{1/3} E H(x)/q .
$$
Indeed feasible lower blocks concatenate, and the tilted optimum is
bounded above in expectation by sliding windows with edge weights
$T/(T-l+h)$. The [error analysis](tess-audit.md) gives the phase
rounding and omitted long-edge allowances. The length conversion is
$t/\delta=t^{1/3}$.

### Geometry and interpolation

Use the 42 vertices $x_{6i+j}=(t_i,0.2j/t_i)$,
$t_i=1.6+0.15i$, $0\le i\le6$, $0\le j\le5$. For every lower-left
index $a=6i+j$ with $i<6,j<5$ use faces
$(a,a+1,a+7)$ and $(a,a+6,a+7)$. In $(t,s)$ each strip's upper
boundary is the chord of $1/t$ and is therefore at least $1/t$.
The lower boundary is zero. Consecutive bands share edges and the
diagonals split convex trapezoids, so the triangles cover $\mathcal D$
without gaps. Their union includes thin strips above price one.

On a common draw choose a feasible lower path at each vertex. Let
$A_i$ be its score per length and $g_i=(-B_i-N_i/t_i^2,-m_i)/T$ its
derivative. Put $d_i=H(x_i)$ with $A_i$ substituted for $A(x_i)$ and
$$
 M_{ij}=(d_i+d_j-(g_i-g_j)\cdot(x_i-x_j))/2.
$$
For $x=\sum_i w_i x_i$ with barycentric weights on one face,
$H(x)\ge w^\top M w$. In fact each traced path has a convex score
in $(t,s)$, so the full lower optimum dominates the weighted average
of its tangents at $x$. The maximum $U$ is convex since every path
has nonnegative coefficient of $1/t$ and all edge weights are fixed.
The target $qr_*t^{-1/3}$ is also convex. Use their upper chords and
symmetrise. This step accounts for the possibility of different
optimisers at every vertex and at interior points.

### One statistical test

Take $c=2$, $b=10^{-5}$. The [uniform downside bound](tess-tail.md)
gives $E(-c-H(x))_+\le b$ for each fixed $x$ in the polygon.
It applies to the full continuous comparison. For each independent
block $r$ let $m_{rij}$ be a lower enclosure of $M_{ij}$ obtained
using the reported scores, the arithmetic allowance and downward
rounding. Require every $c+m_{rij}>0$ and compute
$$
 P_{ij}(a)=\prod_r\frac{c+m_{rij}}{c+b+a}.
$$
The single rejection rule at level 1% for $\inf_x EH(x)\le a$,
$a\ge0$, is $\min_{ij}P_{ij}(a)\ge100$ across **all** diagonals and
edges. A failed draw or a nonpositive numerator means no rejection.

To prove the rule, fix a witness $x$ for the null before sampling.
A minimum exists by compactness and dominated convergence, using
the unit floor and squared Brownian and surrogate suprema on a
fixed block. Fix its face and weights. By weighted AM–GM the product
of the factors on a draw with exponents $w_iw_j$ over ordered pairs
is at most $(c+H(x))_+/(c+b+a)$. The latter has mean at most one.
Over independent blocks its product dominates the minimum product
on success. Markov's inequality gives the claim. No independence
among vertices is required. The test requires the **entire fixed
region** to pass. It cannot be used to pick a successful subset after
seeing the data. Inverting the nested tests gives a simultaneous lower
bound on $\inf EH$ and, when positive, an excess bound by multiplying
by $1.1696/q$ since $1.1696^3<1.6$.

## Reproduction and assumptions

The [fixed plan](../sim/homogeneous/tess-plan.txt) uses a fresh
896-block stream following separate pilot runs. All blocks share the
same settings. The executable reads the operating system pseudorandom
stream via `/dev/urandom`. Independence and uniformity of input bits
are model assumptions. The [hand audit](tess-audit.md) assumes
round-to-nearest binary64 with gradual underflow, correctly rounded
basic operations and square root, and the build flags in the driver.
Neither the sampler nor the dynamic program has a machine-checked
numerical enclosure.

The [batched solver](../sim/homogeneous/tess.cpp) evaluates eight
vertices at once, with padding ignored. Lower candidates are the grid
and actual cell-minimum times. The predecessor restriction is $j-i\le8/h$ in the interleaved array, so traced
lengths are at most $4+h$. The path is rescored for the tangent.
Only lower feasibility is needed. The upper search uses all starts
in range and both states at each end.

The [archive of scores](../sim/homogeneous/tess-validation.txt) stores
block ID, vertex ID, $d_i+qr_*t_i^{-1/3}$ and both gradient components.
It supports recomputing the decision, without replay of input bits.
From [the simulation directory](../sim/homogeneous/) run

```sh
python3 tess-check.py tess-validation.txt --report tess-faces.csv
python3 tess-crosscheck.py
MPLCONFIGDIR=/tmp/tess-mpl python3 tess-plot.py
```

The first command runs the rational tail and cutoff checks. It rounds
the target up using its rational cube, rounds entries down to units
of $10^{-12}$ and subtracts 0.0005 per entry. All product decisions
use integer comparisons. A binary search inverts the test in units of
$10^{-12}$. The [per-face table](../sim/homogeneous/tess-faces.csv)
displays products rounded for readability. The second command uses
two deterministic regression blocks. All scores and derivatives
matched the scalar reference at 12 decimal places. The plot requires
NumPy and Matplotlib. For a new experiment run
`bash tess.sh 896 > fresh.txt` and check that file separately. A failed
run must not be replaced silently.
