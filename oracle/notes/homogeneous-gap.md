# Can penalised best-fit bins beat 0.82548 on a straight line?

[The global statistical comparison](global-risk.md) combines the focus experiment, seven additional meshes and the elementary exterior bounds.

[The 60-triangle risk test](tessellation.md) addresses the entire low-penalty focus region in one statistical comparison.

See [the two-triangle test](knot-triangle.md) for a simultaneous statistical lower bound in the low-penalty interior.

See [bin-adapted response](bin-response.md) and [free splits](noise-response.md) for the latest analytic exclusions.

See [the fractional sweep](gap-sweep.md) for improved exterior bounds, the two-edge correction and holdout results.

See [A shorter secant](fractional-gap.md) for a fractional-tilt refinement and paired pilot.

See [Universal heterogeneity](universal-heterogeneity.md) for the exact
reduction, matching logarithmic bounds and improved exterior ranges.

**Status.** Research draft. This gives analytic exclusions and a reduction
to finite-dimensional expectation inequalities. The numerical estimates
are not certified integrals. The strict comparison for all parameters
remains open unless those inequalities or a substitute are proved.
This argument works directly with finite-horizon optima. It does not
need differentiability of a limiting value.

## The experiment

Imagine zooming in on a short, sloping stretch of a smooth density.
In the local experiment the signal is a straight line and the noise
level stays the same along it. The data on $[0,L]$ are increments of
$$
 Y(x)=x^2/2+W(x),
$$
where $W$ is standard Brownian motion. On $[a,b]$ the estimated height
is $(Y(b)-Y(a))/(b-a)$. Thus the true bin average is the midpoint and
the error in the average has variance $1/(b-a)$ for predetermined cuts.
The line is a local signal, not a probability density on the half line.

A fixed length $l$ costs $l^2/12+1/l$ per unit length in mean integrated
squared error. Differentiating gives
$$
 l_*=6^{1/3},\qquad r_*=3/(2\sqrt[3]6)=0.8254818122\ldots .
$$
We compare this with the partition maximising
$\sum Y(I)^2/|I|-\lambda m$ over all bins of widths at least
$\delta>0$, for nonnegative price $\lambda$ and count $m$.
A separate oracle that sees the true loss while placing the cuts is
outside the comparison. In the [sample problem](regular-comparison.md)
the homogeneous case corresponds to constant $|f'|/\sqrt f$ almost
everywhere and nonzero slope. For instance $f=3(1+x)^2/7$ on $[0,1]$.
A uniform density has zero slope and a different benchmark.

For a trial partition write $B=\sum |I|^3/12$, $N=\sum W(I)^2/|I|$,
$X=\sum\int_I(x-\mathrm{mid}_I)dW$. Its realised loss is $B+N$.
The score up to a common term is $N-B-2X-\lambda m$. All interval
stochastic integrals here can be read by integration by parts.

## Theorem (finite reduction of the homogeneous comparison)

Let $Y(x)=x^2/2+W(x)$ with standard Brownian motion $W$. For each
fixed $\delta>0$, $\lambda\ge0$ and $L\ge\delta$, choose any measurable
maximiser
$$
 \widehat\pi_L\in\arg\max_{\pi:\,\min_{I\in\pi}|I|\ge\delta}
 \left\{\sum_{I\in\pi}\frac{Y(I)^2}{|I|}-\lambda\,\#\pi\right\},
$$
where $\pi$ ranges over interval partitions of $[0,L]$, and
$Y([a,b])=Y(b)-Y(a)$. Put $\widehat g_L(x)=Y(I)/|I|$ on its bins and
$$
 R(\delta,\lambda)=\liminf_{L\to\infty}\frac1L
 E\int_0^L(\widehat g_L(x)-x)^2\,dx .
$$

1. **Analytic bound.** $R(\delta,\lambda)\ge0.83$ if
   $\delta\le10^{-11}$, $\delta\ge3.16$, or $\lambda\ge40$.
2. **Finite reduction.** Let $D_j$ be the minimum of the quadratic
   in (2) on the barycentric simplex of cell $j$ in §4, computed
   using the exact expectations of §§3–4. Write
   $D=\min_{1\le j\le462}D_j$. If $D>0$, then
   $$
   \inf_{\delta>0,\,\lambda\ge0} R(\delta,\lambda)
   \ \ge\ r_*+\min\{0.83-r_*,D\}\ >\ r_*,
   \qquad r_*=\frac{3}{2\sqrt[3]6}.
   $$

*Proof roadmap.* Sections 1 and 5 prove the first assertion. For the
remaining parameters, §2 bounds loss by a difference of optimal scores.
Sections 3 and 4 bound the excess above $r_*$ from below by
$t^{1/3}D_j$ on each cell, with $t\ge1$ throughout the cover.
Taking the smaller of the exterior and interior margins proves the
implication. The infimum is over fixed tuning pairs after taking
the long-interval limit inferior. No choice of tuning based on the
observed path is included.

**Conjecture (strict regular-bin advantage).** The strict inequality
$\inf_{\delta>0,\lambda\ge0}R(\delta,\lambda)>r_*$ holds without
any numerical hypothesis. Positivity of $D$ is sufficient and remains
unproved. The estimates in §6 do not replace that hypothesis.

## 1. Two analytic exclusions

The expected loss per length has liminf at least **0.83** whenever
$\delta\ge3.16$ or $\lambda\ge40$. For the first range use
$B/L\ge\delta^2/12$. For the second assume $\delta<3.16$.

For any $s>0$ and any partition, integration by parts gives
$$
 -2X=\sum_{[a,b]}\int_a^b[2W(x)-W(a)-W(b)]dx
 \le s\sum |I|^2+U_s.
$$
Here $U_s$ integrates the sum of the two suprema, to the left and
right of $x$, of $W(x)-W(y)-s|x-y|$. The mean of each supremum is
at most $1/(2s)$ by the Brownian drift hitting formula. Hence
$E U_s\le L/s$. Also $\sum |I|^2/L\le\sqrt{12B/L}$ and
$m/L\ge1/\sqrt{12B/L}$ by Cauchy–Schwarz and Jensen.

Suppose the expected loss per length were at most $0.83+o(1)$ along
a subsequence. With $v=E B/L$, the expected optimal score per length
would be at most
$$
 0.83+1/s+s\sqrt{12v}-2v-\lambda/\sqrt{12v}+o(1).
$$
All uses of Jensen here have the upper-bound direction. Take $s=0.56$.
For $\lambda\ge40$ the expression is increasing up to $v=0.83$
and a neighbourhood thereof. At $v=0.83,\lambda=40$ it is below
$-9.9$. Equal lengths approaching 6 give $-3+(1-\lambda)/6$,
which is $-9.5$ at 40 and decreases more slowly thereafter.
Contradiction. The same reasoning covers $o(L)$ expected fitting gaps.

## 2. Cancel the squared noise

For minimum width one and slope $t>0$, use $Y(x)=tx^2/2+W(x)$.
Divide all scores by $t$ and put $s=\lambda/t$ (unrelated to the
drift in §1). Here $B,X$ retain the unit-slope definitions.
For each partition define
$$
 F=N/t-tB-2X-sm,\qquad G=-2tB-2X-sm .
$$
**For an $F$-maximiser the true loss divided by $t$ is at least
$\max F-\max G$**, since $F-G=N/t+tB$. This pathwise inequality
also holds with the fitting gap subtracted for an approximate maximum.

Brownian scaling from the original slope one sends a floor $\delta$
to one with $t=\delta^{3/2}$. Loss **per length** in original units
is the scaled experiment's loss per length divided by $t^{2/3}$.
Thus it suffices to prove a gap per length above $r_*t^{-1/3}$.
For $1\le\delta\le3.16$ cover $1\le t\le5.65$. For **every**
$0<\delta\le1$ instead keep $t=1$, restrict the $F$ comparator
to lengths at least one, and relax the floor for $G$ entirely. This
last comparison costs some slack but handles arbitrarily fine bins
without a limiting argument in $\delta$.

## 3. A finite Brownian integral sufficient for a lower bound

Take $h=1/64$, $T=128$, $K=14$, $n=T/h$. In a block sample Brownian
values $w_i$ at $ih$ and cell minima $v_i$ in $[ih,(i+1)h]$ with
their actual locations $x_i$, for $0\le i\le n$. Use one extra cell
at the right. The code uses the Brownian minimum decomposition:
independently in each cell, its relative minimum time $U$ is
arcsine, and conditionally the drop and rise are independent
Rayleigh variables with scales $\sqrt{hU}$ and $\sqrt{h(1-U)}$.
This follows from the two Brownian meanders about the minimum.

**Lower comparison.** Let $A$ be the maximum of $F/T$ on the block
using the true end points and candidate nodes $(x_i,v_i)$ inside
it, with lengths in $[1,10]$. In the common term $2\int W$ of
$-2X$ substitute twice the trapezoid area on the regular mesh.
This changes the expectation by zero. Concatenating blocks proves
that $E A$ is a lower bound for the asymptotic expected optimal
$F$ per length. A terminal remainder of length in $[1,T+1]$ costs
$O(1)$ in expectation.

**Upper comparison.** On the lattice define
$$
 e_{ij}=h\sum_{k=i}^{j-1}(w_k+w_{k+1})-l(v_i+v_j)-t l^3/6-s,
 \qquad l=(j-i)h .
$$
Then the upper bound on the limiting expected maximum of $G$ per
length is the expected optimal lattice score per length plus
$t h^2/6$. The regular case uses lattice lengths at least 1. The
relaxed case allows all positive lattice lengths.

To see this, shift the mesh by a uniform phase independent of the
path and round each cut to its cell's left endpoint. Each new length
$l'$ is unbiased over the phase and takes the neighbouring multiples
of $h$. A floor of 1 is preserved exactly. Zero edges in the relaxed
case can be deleted at no cost since $s\ge0$. Replace endpoint values
by cell minima: their coefficients are negative. Averaging over the
phase therefore bounds the original endpoint contribution from above,
even for data-selected cuts. Also $E_{\rm phase}(l')^3-l^3\le lh^2$:
for $l<h$ this is immediate, otherwise use variance at most $h^2/4$
and absolute deviation at most $h$. Sum over bins. The common integral
and the common trapezoid have expectation zero. For horizons an integer
multiple of $h$ the first and last rounded indices have deterministic
separation. Extend Brownian motion on either side when needed and
recenter at the first grid point. This gives exactly the stationary
lattice comparison. For other horizons the rounded length differs
by at most $h$ and the same expectation bounds apply conditional on
the phase. In the relaxed case apply the argument to any fixed
positive original floor, then take the same bound for all floors.

**Truncating long lattice edges.** Recursively split any length $l>K$
at its nearest lattice midpoint into lengths $a,b$. The old score
minus the two new ones is bounded by
$$
 Z+bD_i+aD_j-t abl/2+s,\qquad
 Z=b(w_{\rm mid}-w_i)-a(w_j-w_{\rm mid}),\quad D_i=w_i-v_i.
$$
Here $V=\operatorname{Var}(Z)=abl$, and each $D$ is half-normal
with variance parameter $h$. Discard the negative middle-minimum
correction. The two endpoint drops are independent of each other,
though independence from $Z$ is not needed. For the positive part
use $x_+\le4e^{x/4}$, Cauchy–Schwarz and Gaussian moments to get
$$
 8\exp\{s/4-tV/8+V/16+h(a^2+b^2)/16\}
 \le 8\exp\{10-l^3/70\}.
$$
The last inequality uses $s\le40,t\ge1$, $ab\ge(l^2-h^2)/4$.
Each original or descendant edge is used at most once, so sum over
all possible lattice starts and lengths. The cost per length is at most
$$
 \epsilon_K=\frac{8}{h}\frac{\exp(10-K^3/70)}
 {1-\exp(-3K^2h/70)}<10^{-7}.
$$

**A sliding block upper bound.** For any scalar $z$ add $zl$ to each
edge score. In a block of length $T$, let $U$ be the maximum, divided
by $T$, of the sum of
$$
 \frac{T}{T-l+h}(e_{ij}+zl)
$$
over connected paths starting in the first $K$ units and ending in the
last $K$, with lengths at most $K$ and minimum as above. For a long
lattice partition after splitting, each mesh window of length $T$
contains just such a path of complete edges. An interior edge belongs
to exactly $(T-l+h)/h$ windows. Summing the inequalities and dividing
by the number of mesh starts per unit length therefore gives the upper
bound $E U-z$ on the truncated score per length. The end strips of
length $T+K$ contribute $o(1)$ after normalisation: for fixed $T,h$
their total absolute edge weights are dominated by an integrable
finite sum over all local edges. Stationarity of the edge scores follows
by cancellation of the Brownian level. The shift improves the estimate
when leaving end gaps would otherwise avoid substantial price costs.
We use $z=(\lambda t)^{2/3}/t$.

Combining all steps, a sufficient inequality at a point is
$$
 E[A+z-U]-t h^2/6-10^{-7}> r_* t^{-1/3}.
 \tag{1}
$$
The normalisation in (1) is score per length divided by $t$ in
the unit-floor coordinates. Multiply a positive margin by $t^{1/3}$
to express it on the original loss scale.

## 4. Covering the parameters between nodes

Let $x=(t,s)$ with $s=\lambda/t$. The unrestricted optimal tilted
score per length is convex in $x$ because each competitor is affine.
In the relaxed case use the same fact for **each original floor**
and the common upper estimates at $t=1$. The target $r_*t^{-1/3}$
is also convex. The bounded-block lower comparator $A$ is convex:
each path has a nonnegative coefficient of $1/t$. Take a subgradient
$g_i$ at vertex $x_i$ from any active lower path:
$$
 g_i=T^{-1}(-N/t_i^2-B,-m).
$$
The substituted area term is independent of $x$. Write $d_i$ for the
left minus the right side of (1), $G_i=E g_i$. For any convex weights
$w_i$ on a triangle (or an interval for the relaxed case), the margin
at $x=\sum w_i x_i$ is bounded below by
$$
 \sum_i w_i d_i -
 \sum_{i<j}w_i w_j (G_i-G_j)\cdot(x_i-x_j).
 \tag{2}
$$
Indeed average the tangent lower bounds for $A$ with weights $w_i$,
and apply the chord upper bound to the true optimum of $G$ and
the target. The shift and all discretisation corrections need only
be valid at the vertices. The minimum of (2) is a finite quadratic
calculation on the simplex, including all its faces.

Use the slope and price lists in [cover.cpp](../sim/homogeneous/cover.cpp).
The rectangles drawn in $(t,\lambda)$ correspond to trapezoids with
straight sides between the mapped vertices in $(t,s)$. Together the
trapezoids cover $1\le t\le5.65$, $0\le s\le40/t$ since $40/t$ is
convex. Divide each along a diagonal. This gives 448 triangles and
14 relaxed intervals. Positivity in all 462 tests **with exact means**
would give a uniform strict gap, since there are finitely many tests
and the exterior exclusions have slack. This numerical integration
problem is the remaining proof obligation. No simulation of an
infinite path or arbitrarily fine mesh is needed in the reduction.

## 5. Additional analytic exclusions for narrow floors

In §1 take $s=0.7$. Maximising $-2v+0.7\sqrt{12v}$ and bounding
the price term separately shows that a candidate with expected loss
per length at most $0.83+o(1)$ must have expected optimal score per
length at most
$$
 2.994-\lambda/3.16+o(1).
$$
Consequently the same loss is impossible whenever
$(1-\lambda)/\delta-\delta^2/12>2.994-\lambda/3.16$, by the
deterministic equal-length comparator at width approaching $\delta$.
For example at zero price this excludes $\delta\le0.33$.

There is also an explicit, very conservative exclusion for **all**
prices when $\delta\le10^{-11}$. It suffices to consider prices up
to 40. At sites six units apart place a window of length one. In each
window choose the largest absolute Brownian increment among $10^{11}$
disjoint intervals of length $10^{-11}$. Use these chosen intervals
and the gaps between them as bins. Boundary repairs affect $O(1)$
expected score. The expected cross term is zero by sign symmetry.
The expected squared standardised increment of each chosen bin exceeds
42: for threshold $\sqrt{44}$ the two-sided normal tail exceeds
$3.28\cdot10^{-11}$ by the lower Mills bound, and
$44(1-e^{-3.28})>42$. The gap lengths are six minus the tiny width
plus a symmetric difference of two independent uniform grid positions
with variance at most $1/6$ for the difference. Hence expected total
bias per length is below $3.05$ by expanding the cube. The achieved
score per length exceeds $7-3.05-\lambda/3$, larger than the required
upper bound for $0\le\lambda\le40$.

## 6. Reproduction and limitations

In [the simulation directory](../sim/homogeneous/) run

```sh
g++ -O3 -march=native -fopenmp -std=c++17 -DREPS=80 cover.cpp -o /tmp/cover
OMP_NUM_THREADS=4 /tmp/cover > /tmp/cover.csv
python3 chord.py < /tmp/cover.csv > cells.csv
g++ -O3 -march=native -fopenmp -std=c++17 -DFOCUS -DSEED=218171 -DREPS=512 cover.cpp -o /tmp/focus
OMP_NUM_THREADS=4 /tmp/focus > /tmp/focus.csv
python3 chord.py < /tmp/focus.csv > focus.csv
```

[The script](../sim/homogeneous/chord.py) uses NumPy. The two runs share
paths across settings within a run and use separate seeds across runs.
The focused run tests a smaller region rather than replacing the full
cover. The file columns report the estimated minimum of (2) and the
pointwise Monte Carlo standard error at the selected location. These
errors do not adjust for minimisation, multiple testing, pseudo-random
generation or floating-point error. Even if every estimate is positive,
this does not prove that the exact expectations pass the tests.

### Results

| Region | Paths | Tests | Smallest estimated margin in (2) | Pointwise SE there |
|---|---:|---:|---:|---:|
| All floors up to 1, relaxed comparison | 80 | 14 | 0.15129 | 0.00929 |
| Remaining trapezoids | 80 | 448 | 0.01015 | 0.00576 |
| Fresh run, $1.6\le t\le2.5$, $0\le\lambda\le1$ | 512 | 60 | 0.01738 | 0.00246 |

The smallest margin in the [focused run](../sim/homogeneous/focus.csv)
occurs near $t=1.990$, hence $\delta=1.582$, and $\lambda=0.240$.
This is where the **comparison bound** came closest to failing on
that run. It does not locate the optimal estimator. The corresponding
estimated lower bound on the loss at that point is about
$0.82548+1.990^{1/3}(0.01738)=0.8473$. The [full run](../sim/homogeneous/cells.csv)
uses an independent seed and a different price mesh. The exact
inequalities still need verification over the full cover, including
the regions outside the focused run.

Run `python3 verify.py` after the commands above to check the analytic
constants, re-evaluate the reported minima directly from the vertex
samples and cross-check them against a barycentric lattice. The pilot
`envelope.cpp` and `bounds16.csv`, `bounds64.csv` use a different
truncation and omit the chord calculation. They are not inputs to
the reported results.
