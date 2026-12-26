# Sharp endpoint squares for the Brownian scan

These estimates use the Wiener law in the Lean project. They address
the compact scan input to [the price argument](critical-optimum.md).
Write $\psi(u)=e^{-u^2/2}/(u\sqrt{2\pi})$.

## What is proved

Fix a common core $[a,a+r]$, with $r>0$, and extend either end by any
amount in $[0,q]$, with $0<q\le a$. Let $E$ mean that some resulting
**positive** standardised Brownian increment exceeds $u>0$. Put
$T=u^2q/r$. The parameters, including the core, can all vary with $n$.
As $u\to\infty$,

* for fixed $T>0$, $P(E)/\psi(u)\to F(T)^2$,
* for $T\to\infty$ and $T/u\to0$, $P(E)/(T^2\psi(u))\to 1/4$.

See [box_limit](../lean/Penalised/FastScanSquareLaw.lean) and
[wiener_growing_box](../lean/Penalised/FastScanGrowing.lean). The growing
case allows endpoint squares wider than the excursion scale $r/u^2$.
All limits here are for a single square, before summing over a compact region.

### The factor for one endpoint

Let $M_c(t)=\max_{0\le x\le t}(W_x+cx)$ and $F(t)=E e^{M_{-1/2}(t)}$.
The exact identity is
$$
 F(t)=1+E M_{1/2}(t).
$$
Indeed, on a deterministic grid ending at $t$, with $M=M_{-1/2}$, form
$$
 \sum_i e^{W_{t_i}-t_i/2}(M(t_i)-M(t_{i-1})).
$$
At every strict increase the path touches the new record within that grid
cell. Uniform continuity therefore makes this sum converge pathwise to
$e^{M(t)}-1$. Reflection gives an integrable dominating variable.
The exponential weight on each summand translates the Brownian path by
$x\mapsto\min(x,t_i)$ on nonnegative times, as follows from the Gaussian
endpoint density and independent bridge. Hence the expectation telescopes
to $E M_{1/2}(t)$ on **every** grid. Comparison with the terminal value
and with $M_0(t)+t/2$ gives
$$
 1+t/2\le F(t)\le 1+t/2+2 e^{1/2}\sqrt t .
$$
Lean proofs are in [Tilt](../lean/Penalised/FastScanTilt.lean),
[Records](../lean/Penalised/FastScanRecords.lean) and
[Pickands](../lean/Penalised/FastScanPickands.lean).

### The curved threshold

The backwards and forwards strips and the core give independent Brownian
motions $X,Y$ and a standard normal $G$. In units $r/u^2$ of length the
event is exactly
$$
 \exists x,y\in[0,T],\quad uG+X_x+Y_y > u\sqrt{u^2+x+y}.
$$
The difference between the tangent $u^2+(x+y)/2$ and the right side
lies in $[0,(T/u)^2]$. Thus the random shift in the normal tail is
sandwiched between $V=M^X_{-1/2}(T)+M^Y_{-1/2}(T)$ and $V+(T/u)^2$.
For a deterministic shift $v$, the ratio of the shifted normal tail
to $\psi(u)$ is
$$
 e^v\int_0^\infty e^{-z}e^{-(z-v)^2/(2u^2)}\,dz .
$$
For the lower bound truncate $z,v$ at $4T$. The discarded weighted
tail in $v$ costs at most $e^{-4T} E e^{2V}\le4$. This proves
$$
 (F(T)^2-4)(1-e^{-4T})e^{-8(T/u)^2}
 \le P(E)/\psi(u)\le F(T)^2e^{(T/u)^2}.
$$
For fixed $T$ use dominated convergence instead of truncation.
See [Sharp](../lean/Penalised/FastScanSharp.lean),
[Square](../lean/Penalised/FastScanSquare.lean),
[SquareLaw](../lean/Penalised/FastScanSquareLaw.lean) and
[Growing](../lean/Penalised/FastScanGrowing.lean).

### Simultaneous exceedances

On $[0,H]$ with fixed $H\ge0$, scan durations at least one.
The chance that there are two exceedances with specified signs is
$o(\psi(u))$ if the signs differ or if the sum of absolute endpoint
displacements is at least
$$
 g(H,u)=320H\log(u)/u^2+4/(4u^2)^2 .
$$
The sign condition requires no separation. For the proof round both
intervals inward on a grid of mesh $1/(4u^2)^2$. Except on a strip
oscillation event, this loses at most $4/u$ in the threshold. The
Gaussian bound on each pair gains $e^{-\delta u^2/4}$ when the signed
covariance is at most $1-\delta$. Taking $\delta=80\log(u)/u^2$
pays for all grid quadruples. See [Pair](../lean/Penalised/FastScanPair.lean),
[Grid](../lean/Penalised/FastScanGrid.lean) and
[Collision](../lean/Penalised/FastScanCollision.lean).

## From squares to a compact scan

For the start-duration rectangle $[0,M^2]\times[1,M]$ use endpoint
squares of side $q=(\log u)^2/u^2$ and trim the lower-bound squares
by $g(M^2+M,u)=o(q)$. Off the simultaneous exceedance event at most
one trimmed square can win. Even charging the global event once per
square costs $o(u^4\psi(u))$. For each square the core has length
$r=jq$, and the start lies in a grid cell ending at $(i+1)q$.
For the full squares $T=u^2/j$ and the leading weight in units of
$u^4\psi(u)$ is $1/(4j^2)$. For the trimmed squares the coefficient
is multiplied by $(1-g/q)^2\to1$.

The uniformity follows by applying the moving-core theorem to minimising
and maximising cells in the finite array. All retained core lengths
are eventually between $1/2$ and $M+1$. For the duration sum use
$$
 \frac1j-\frac1{j+1}\le\frac1{j^2}\le\frac1{j-1}-\frac1j.
$$
Both telescoping bounds multiplied by the start count tend to
$M^2(1-1/M)$. See [Tiling](../lean/Penalised/FastScanTiling.lean),
[Weights](../lean/Penalised/FastScanWeights.lean) and
[Pitch](../lean/Penalised/FastScanPitch.lean).

Symmetry and the opposite-sign collision bound then double the
one-sided coefficient. In full, for every fixed $M>1$,
$$
 \lim_{u\to\infty}\frac{
 P\{\exists s\in[0,M^2],\ d\in[1,M],\ |W(s+d)-W(s)|>u\sqrt d\}
 }{u^3e^{-u^2/2}}
 =\frac{M^2(1-1/M)}{2\sqrt{2\pi}}.
$$
See [Sign](../lean/Penalised/FastScanSign.lean) and
[Compact](../lean/Penalised/FastScanCompact.lean). This proves the
one-dimensional rectangular case of the compact scan asymptotic used
from [Kabluchko, Proposition 1](https://arxiv.org/pdf/1007.0312#page=7).
The Lean proof uses the same Wiener law as the rest of the project.
Applying the separated-block argument gives `growing_window` with a
constant deterministic offset.

## Compact start intervals and moving thresholds

[ScanLocal.compact_limit](../lean/Penalised/FastScanLocal.lean)
proves [the rare scan formula (2)](critical-rare.md#keeping-the-small-factor-in-the-scan).
Let $L,x\to\infty$, $x=o(L)$ and $q=e^{-L/2}L^{-1/3}$.
For starts $z+t/L$ with $t\in[0,J]$, $J>0$ fixed, $z\ge 0$ allowed
to move, scan durations $u\in[q,L^{-6}]$. A hit means that the squared
increment divided by $u$ exceeds $L+(5/3)\log L+x+g_n(t)$. If $g_n$
converges uniformly on that interval to continuous $g$, the hit
probability divided by $e^{-x/2}$ tends to
$$
 \frac{1}{2\sqrt{2\pi}}\int_0^J e^{-g(t)/2}\,dt.
$$

[FastScanCapped](../lean/Penalised/FastScanCapped.lean) treats constant
offsets with any maximum duration $D$ in units of $q$ satisfying
$D\to\infty$ and $DLq\to0$. The discarded probability after normalisation
is $O(1/D)$. For the other direction an arbitrarily small fixed enlargement
of the start interval eventually allows all durations up to the cap.

[FastScanSteps](../lean/Penalised/FastScanSteps.lean) proves a lower
bound that avoids any independence assumption on adjacent intervals.
Write $E_i(y)$ for a hit on subinterval $i$ with offset $y$, and take
$b\le h_i$ where $h_i$ bounds the actual offset from above there.
A hit at $b$ missed by the actual scan belongs to some
$E_i(b)\setminus E_i(h_i)$. Thus the global hit probability is at least
$$
 P(E(b))-\sum_i[P(E_i(b))-P(E_i(h_i))].
$$
In the normalised limit the constant-$b$ terms cancel by additivity
of length. The upper bound follows by a union bound with lower offsets.
Uniform approximation now gives the integral.

For independent random continuous offsets with an eventual fixed lower
bound and almost sure uniform convergence, `random_limit` proves the
same formula averaged over the offset. The product event is measurable
by openness on path space. A constant lower offset dominates the
normalised probabilities.

## Compact radial bridges at the proposed price

[ScanPin.central_mark](../lean/Penalised/FastScanPin.lean) is a
two-limit theorem in the explicit bridge experiment. Take two independent
three-dimensional Wiener processes, each pinned on its own side at time
$T$ to a deterministic vector $v$ by the formula
$W(t)-(t/T)W(T)+(t/T)v$. On each side $T\to\infty$ and $v/T\to0$.
Multiply their radii by $c_n\to2ar$ with $a,r>0$ and $a^2r^3=6$.
Use the resulting offset at scaled distance $L|u-z|$ from the centre
for a start at $u$. The scanning Wiener process is independent of both
bridges. Assume $Lz\to\infty$ and $s_n\to s$. Write $P_n(H)$ for
the hit probability with starts in $[z-H/L,z+H/L]$, durations as
above, and threshold $L+(11/3)\log L+s_n$ plus the radial offset.
For every $\varepsilon>0$, for all sufficiently large $H$, eventually in $n$,
$$
 \left|L P_n(H)-\frac{r e^{-s/2}}{3\sqrt{2\pi}}\right|<\varepsilon .
$$

The proof obtains convergence in probability of the random linear
corrections from the exact endpoint laws. On every subsequence one
can extract almost sure convergence on fixed compact windows. The
independent random-offset theorem then applies. More generally,
`compact_bridge` works for $x\to\infty$, $x=o(L)$.

[FastScanBessel](../lean/Penalised/FastScanBessel.lean) integrates
the two independent limiting radial paths.
[FastScanRadial](../lean/Penalised/FastScanRadial.lean) checks the
constant without polar coordinates. For $Z$ a triple of independent
standard normals the Laplace transform at $(s-1)/2$ of $|Z|^2$ is
$s^{-3/2}$ for $s>1$. Integration over $s$ yields
$\mathbb E|Z|^{-2}=1$. Hence for each side
$$
 \int_0^\infty \mathbb E e^{-c\sqrt{t}|Z|/2}\,dt = 8/c^2 .
$$
Both sides together give $16c_*/c^2$ with the scan factor included.

## The full trimmed core

[FastScanCore](../lean/Penalised/FastScanCore.lean) proves the trimmed
version in a single limit. Let $S,T$ denote the left and right scaled
durations, $B$ the scaled trim on either side and $v$ the two terminal
vectors. The admissible starts are $z+t/L$ with $B-S\le t\le T-B$.
Assume the core starts at nonnegative time, $B\to\infty$,
$\|v\|_\infty/B\to0$ and $c_n\to c>0$. Write $P_n$ for the probability
of a strict hit with these starts in the independent scan and radial
bridge model. For $x\to\infty$, $x=o(L)$, divide by $\rho=e^{-x/2}$.

* `all_positions` gives $\limsup P_n/\rho\le 16c_*/c^2$ even if
  the position of the minimum relative to the trim varies with $n$.
* `edge` gives $P_n/\rho\to0$ if $\min(S,T)\le B/2$ eventually.
* `full_limit` gives equality in the limit when
  $S-B,T-B\to\infty$. Its endpoint hypothesis uses the two vanishing
  slope corrections directly. These follow from the conditions above.
  The lower bound in [FastScanTrim](../lean/Penalised/FastScanTrim.lean)
  also applies without trimming when both durations diverge and
  the endpoint corrections vanish.
* `price` combines these interior conditions with $c=2ar$,
  $a^2r^3=6$ and $x=2\log L+s_n$, $s_n\to s$. It proves
  $$ L P_n\longrightarrow \frac{r e^{-s/2}}{3\sqrt{2\pi}}. $$

### Why distant starts can be discarded

For a single coordinate take a unit interval starting at scaled
distance $j>0$ with $D\ge2$ units left on its bridge. At displacement
$0\le u\le1$, write the bridge as
$$
 (1-u/D)Y_j+(u/D)v+U(u),
$$
where $Y_j$ has variance $jD/(j+D)$ and $U$ is independent of $Y_j$.
[FastScanSplit](../lean/Penalised/FastScanSplit.lean) checks this
by covariance against every evaluation of the residual path.
[FastScanDamping](../lean/Penalised/FastScanDamping.lean) bounds the
exponential moment of its fluctuation. Since $1-u/D\ge1/2$ and
$|v|\le D$, integration against the Gaussian density of $Y_j$ gives a
factor $O(1/\sqrt{\min(j,D)})$. Multiplying the three coordinates
in [FastScanUnit](../lean/Penalised/FastScanUnit.lean) gives
$O(\min(j,D)^{-3/2})$ for a bound valid simultaneously on the unit.

[FastScanTail](../lean/Penalised/FastScanTail.lean) controls the scan
at any extra offset $y\ge0$ by $K\rho e^{-y/4}$ on a unit interval.
[FastScanSum](../lean/Penalised/FastScanSum.lean) covers either side
by units and telescopes inverse square roots. For starts at least
$H\ge1$ from the centre and $B\ge2$ from the outer endpoint, the
total bound is $K'\rho(H^{-1/2}+B^{-1/2})$ when the terminal coordinate
magnitudes are at most $B$.

The conditional law given a Brownian minimum and the effect of
selecting the cut from the observations are separate obligations.

## Minimum decomposition on a fixed mesh

[FastScanPassage](../lean/Penalised/FastScanPassage.lean) gives an
explicit primitive for the convolution in
[the minimum argument](critical-curve.md#2-two-sides-of-a-brownian-minimum).
Let $\phi_t,\Phi_t$ be the density and CDF of a centred Gaussian with
variance $t$, and $H_t(a)=a\phi_t(a)/t$. For $0<s<t$, put
$$
 F_{a,b}(s)=H_t(a+b)\Phi_t\left(\frac{bs-a(t-s)}{\sqrt{s}\sqrt{t-s}}\right).
$$
Then $F_{a,b}-F_{-a,b}$ has derivative $H_s(a)H_{t-s}(b)$.
For $a,b>0$ its endpoint difference gives
$\int_0^t H_s(a)H_{t-s}(b)\,ds=H_t(a+b)$. The endpoint limits and
integrability are both checked.

[FastScanMesh](../lean/Penalised/FastScanMesh.lean) treats a finite
set of edges with lengths $t_i>0$ and endpoint heights $a_i,b_i\ge0$
relative to the lowest mesh value. At least one of these heights is zero.
For depth $u>0$ below that value set
$K_i(u)=\phi_{t_i}(b_i-a_i)-\phi_{t_i}(b_i+a_i+2u)$.
The proposed density for the minimum to lie in edge $i$ at time $s$
after its beginning has factor
$$
 2H_s(a_i+u)H_{t_i-s}(b_i+u)\prod_{j\ne i}K_j(u).
$$
Integrating over $s$ and summing over $i$ differentiates
$\prod_j K_j(u)$ with respect to $u$. Integrating this derivative
over $u>0$ recovers $\prod_j\phi_{t_j}(b_j-a_j)$.

## Finite-dimensional law of the pinned radius

[ScanFDD.finite_law](../lean/Penalised/FastScanFDD.lean) gives the
radial factors for every finite collection of interior observation
times. Let $R$ be the norm of the three-dimensional bridge pinned at
time $T$ to a deterministic vector of length $b>0$. For
$0<t_1<\cdots<t_m<T$, write $x_{m+1}=b$, $t_{m+1}=T$.
The joint density on positive heights is
$$
 \frac{H_{t_1}(x_1)}{H_T(b)}
 \prod_{i=1}^m K_{t_{i+1}-t_i}(x_i,x_{i+1}),\qquad
 K_t(a,b)=\phi_t(b-a)-\phi_t(b+a).
$$
The Lean statement tests against a product of measurable functions
with values in $[0,1]$, which includes all measurable rectangles.
The nested integral takes the last observation first.

* [FastScanShift](../lean/Penalised/FastScanShift.lean) proves that the
  radius of an isotropic normal with coordinate variance $t$ and mean
  vector of length $a>0$ has density $(x/a)K_t(a,x)$ for $x>0$.
  Completing the square gives identical exponential moments of the
  squared radii on $u<1/(2t)$. [FastScanMGF](../lean/Penalised/FastScanMGF.lean)
  uses analytic continuation and characteristic functions for uniqueness.
* [FastScanEntrance](../lean/Penalised/FastScanEntrance.lean) applies
  the density at time $j$ with $D=T-j$, coordinate variance $jD/T$
  and mean vector of length $jb/T$. The density simplifies to
  $H_j(x)K_D(x,b)/H_T(b)$.
* [FastScanEarly](../lean/Penalised/FastScanEarly.lean) proves that the
  earlier residual after subtracting the interpolated height is independent
  of the height at $j$. [FastScanRefresh](../lean/Penalised/FastScanRefresh.lean)
  gives the joint product law of all three residuals and the vector at $j$.
  This gives the induction step. The successive factors $H_j(x)$ cancel.

[FastScanJoin](../lean/Penalised/FastScanJoin.lean) constructs a
measurable continuous path for any fixed endpoints $a,b$, minimum
$m<\min(a,b)$ and time $0<z<T$. It has those endpoints, is everywhere
at least $m$ and attains $m$ at $z$. For tests strictly on either side
of $z$, `weighted_tests` multiplies its product expectation by
$2H_z(a-m)H_{T-z}(b-m)$ and obtains twice the product of the two
unnormalised nested integrals above. The result at this stage is conditional on fixed parameters.

## Integration over the minimum

[ScanMix.reconstructed_density](../lean/Penalised/FastScanMix.lean)
integrates both over $0<z<T$ and over $m<\min(a,b)$, for every
ordered finite list of observations in $(0,T)$. The resulting density
in the terminal point $b$ is exactly the nested product of the free
Gaussian transitions with the observation tests inserted.
[ScanGaussian.wiener_integral](../lean/Penalised/FastScanGaussian.lean)
gives the same integral for Brownian motion started at $a$, with an
arbitrary nonnegative measurable terminal weight.

* [FastScanBarrier](../lean/Penalised/FastScanBarrier.lean) proves that
  on each interval, integration in $z$ gives the negative derivative
  of the killed kernel in $m$. Integration above a barrier gives the
  killed kernel, and unrestricted integration gives the free one.
* [FastScanChain](../lean/Penalised/FastScanChain.lean) proves the
  corresponding identities for chains. The two terms come from the
  minimum lying on the first interval or on the remaining intervals.
  Their overlap has zero measure by absolute continuity.
* [FastScanArm](../lean/Penalised/FastScanArm.lean) changes back to
  physical coordinates and reverses the nesting of the integrals on
  the right. The time integral can now be split at each fixed
  observation, a null set for the time variable.

## Conditional law at the minimum

Let $W$ be Brownian motion started at zero on $[0,T]$, $T>0$. Let
$M=(W(T),\min W,\operatorname{argmin} W)$. Then the following
statements hold in Lean.

* $M$ has density $2H_z(-m)H_{T-z}(b-m)$ in $(b,m,z)$ on
  $0<z<T$, $m<\min(0,b)$ and zero elsewhere.
* Given $M=(b,m,z)$, the path has a version obtained by adding $m$
  to two independent radial bridges, joined at $z$. The left bridge
  runs backwards for time $z$ to height $-m$. The right runs forwards
  for $T-z$ to height $b-m$. The bridges are Euclidean norms of
  three-dimensional Brownian bridges pinned to vectors on the first axis.

[FastScanExtend](../lean/Penalised/FastScanExtend.lean) passes from
finite observations to paths by the measurable embedding given by
rational interior evaluations. [FastScanRebuild](../lean/Penalised/FastScanRebuild.lean)
proves equality of the two path laws. At this point the reconstructed
path is only known to reach its minimum at the sampled time.
[FastScanUnique](../lean/Penalised/FastScanUnique.lean) rules out
multiple minima by separating them with a rational interval. A tie
would fix the independent, atomless Gaussian increment on this interval.
The first and last minimising times are measurable by
[FastScanArgmin](../lean/Penalised/FastScanArgmin.lean).
Consequently the actual marks of the reconstructed path agree almost
surely with the sampled marks.

[ScanMinimum.disintegrate](../lean/Penalised/FastScanMinimum.lean)
gives the integral identity for every nonnegative measurable test
of the marks and the continuous segment. [ScanConditional.conditional](../lean/Penalised/FastScanConditional.lean)
identifies the kernel with Mathlib's conditional distribution almost
everywhere under the mark law.

[FastScanRescale](../lean/Penalised/FastScanRescale.lean) changes the
clock to $L(t-z)$ and multiplies heights above the minimum by $\sqrt L$.
[FastScanCell](../lean/Penalised/FastScanCell.lean) applies this
to a trimmed cell with an independent scan motion. Given the marks,
its hit probability equals the bridge probability in
[FastScanCore](../lean/Penalised/FastScanCore.lean). The marks can be
sampled on a unit interval and rescaled by
[FastScanMarkScale](../lean/Penalised/FastScanMarkScale.lean).
[FastScanMarkTail](../lean/Penalised/FastScanMarkTail.lean) gives a
$4\exp(-y^2/8)$ bound on the chance that either unit endpoint exceeds
the minimum by more than $y\ge0$. Conditioning on empirical selection
requires additional estimates.

## The averaged cell at the proposed price

Let $W,U$ be independent standard Brownian motions. Set
$$
 T=L^{-9/10},\qquad B=\frac{LT}{100\lceil(\log L)^2\rceil},
 \qquad q=e^{-L/2}L^{-1/3},\qquad m=\min_{[0,T]}W .
$$
Let $L\to\infty$, $s_L\to s$, $c_L\to 2ar$ with $a,r>0$ and
$a^2r^3=6$. Allow any deterministic origin $o_L\ge0$. Take the
event that some $t\in[B/L,T-B/L]$ and $d\in[q,L^{-6}]$ satisfy
$$
 \frac{(U(o_L+t+d)-U(o_L+t))^2}{d}
 >
 L+\frac{11}3\log L+s_L+c_L\sqrt L\,(W(t)-m).
$$
Then [ScanCellLimit.price](../lean/Penalised/FastScanCellLimit.lean)
proves
$$
 L\Pr(\text{event})\longrightarrow
   \frac{r}{3\sqrt{2\pi}}e^{-s/2}.
$$
The minimum can be anywhere, including in the two strips excluded
from the scan.

For a diverging offset $x=o(L)$ above $L+(5/3)\log L$, the more
general theorem `averaged_limit` gives the probability divided by
$e^{-x/2}$ tending to $16c_*/c^2$, where $c_L\to c>0$. It requires
$LT,B\to\infty$, $B/(LT)\to0$ and $\sqrt{LT}\sqrt{8x}/B\to0$.
[FastScanCellScale](../lean/Penalised/FastScanCellScale.lean) checks
these conditions for the displayed scales and price.

The endpoint cutoff $\sqrt{8x}$ in unit coordinates gives an error at
most $4e^{-x/2}$ after normalisation. Below that cutoff,
[FastScanMarkBound](../lean/Penalised/FastScanMarkBound.lean) supplies
a uniform bound, including near the cell edges.
[FastScanMarkMean](../lean/Penalised/FastScanMarkMean.lean) integrates
the pointwise limit on the unit mark space. This is a one-cell
theorem. An empirical cut depends on the best alternatives elsewhere.

## Using the scan after revealing the exterior

[FastScanOutside](../lean/Penalised/FastScanOutside.lean) splits a
motion on $[o,o+T]$ into independent stopped past, centred cell and
future increments. The three marks include the terminal increment,
so the uncentred exterior path can be recovered. Let $E$ be an event
of these exterior variables and marks, with any additional independent
data. The $W$ in the averaged-cell formula is now the centred cell.
[FastScanReveal](../lean/Penalised/FastScanReveal.lean) integrates the
hit probability on $E$. [FastScanExternal](../lean/Penalised/FastScanExternal.lean)
allows events measurable in the completion of the joint law.

Suppose $x\to\infty$, $x=o(L)$, $c_L\to c>0$, $B\to\infty$ and
$V/B\to0$. Assume both endpoint heights above the minimum, multiplied
by $\sqrt L$, are at most $V$ on $E$. Write $\rho=e^{-x/2}$ and
$k=16c_*/c^2$. For any fixed $a<k<b$, eventually
$$
 \Pr(E\cap\text{trimmed hit})\le b\rho\Pr(E).
$$
If $E$ also requires the minimum time to be at least $B/L$ from both
ends then
$$
 \Pr(E\cap\text{untrimmed hit})\ge a\rho\Pr(E).
$$
[FastScanEnvelope](../lean/Penalised/FastScanEnvelope.lean) makes
these estimates uniform in cell length and location. In particular,
there is no lower bound on $\Pr(E)$.

The [ramp argument](../lean/Penalised/FastScanRamp.lean) translates
only the first motion by a plateau of height $\delta$ with two linear
margins of width $d$. If the absolute increments in the two margins
are at most $A$ on the source, the target has probability at least
$\exp(-(2|\delta|A+\delta^2)/d)$ times that of the source.
[FastScanMargin](../lean/Penalised/FastScanMargin.lean) checks that
this factor tends to one for the proposed scales.
[FastScanProxy](../lean/Penalised/FastScanProxy.lean) proves the
fixed-anchor gain and bounds the local score error.

[FastScanTile](../lean/Penalised/FastScanTile.lean) and
[FastScanSelected](../lean/Penalised/FastScanSelected.lean) combine
both bounds with this shift on any coupling carrying the two
independent motions and auxiliary data. They still require the
[empirical comparison](rare-exterior.md) to provide the events,
the deterministic inclusions and disjointness, the bounds on the
increments and the failure control. In particular the event $E$
cannot include success of an arbitrary empirical coupling.

### From comparisons to selected marks

[FastScanSqueeze](../lean/Penalised/FastScanSqueeze.lean) now supplies
the two event constructions and disjointness for the two-anchor proxy
in the [exterior argument](rare-exterior.md). Both bounds allow a
finite measure, auxiliary data and a coupling with the actual choice.
For a Borel parameterisation of exterior alternatives, the events only
need to be measurable in the completion. This follows by
[projecting Borel sets](../lean/Penalised/FastScanAnalytic.lean) and
[separating scores by rational levels](../lean/Penalised/FastScanWinMeas.lean).
There need be no optimiser in the exterior problem. The score for
skipping the tile is a measurable input.

Write $M$ for a selected mark, $N$ for a selected cut and $F,G$ for
exceptional events. The bounds use the appropriate inner or outer
cut event in each direction. For $p=\exp(-(2|\delta|A+\delta^2)/d)$
and a fixed allowance $\eta$ for score errors and optimiser slack,
the conclusions are
$$
 \Pr(M)\ge a e^{-(x+\eta)/2}p(\Pr(N)-\Pr(G))-\Pr(F),
 \qquad
 \Pr(M)\le b e^{-(x-\eta)/2}(\Pr(N)+\Pr(G))/p+\Pr(F).
$$
The [lower shift](../lean/Penalised/FastScanLowerShift.lean)
forces all new minima into the inner region, including ties.
For the [upper shift](../lean/Penalised/FastScanExposure.lean)
a strict win forces any competitive selection into the corresponding
open cell. The [score tests](../lean/Penalised/FastScanTest.lean)
compare a selected mark against empty replacements or a selected empty
cut against marked replacements. These results require the coupling,
the deterministic comparison hypotheses on the good outcomes and
bounds on the failure probabilities to be supplied for the histogram.
