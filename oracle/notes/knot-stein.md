# Knot noise, width cost and Gaussian selection

In the [homogeneous experiment](homogeneous-gap.md), use
$N=\sum (\Delta W)^2/l$ and $m$ fitted bins. Independent refitting at
the selected cuts costs exactly $m$ in conditional mean noise. The
quantity $E(N-m)$ measures the difference using the training noise.

For [a fixed tree of possible splits](#selection-from-a-fixed-tree)
a Gaussian identity expresses expected loss as the cost of independently
refitting a random common refinement plus a nonnegative term.
A [sharp cubic bound](#how-much-width-cost-must-remain) keeps part of
the width cost at the actual cuts. It extends to
[choosing a tree on the same data](#choosing-a-tree-on-the-same-data).
Even exponentially many preassigned trees
[miss the unrestricted optimum in fitting score](#why-preassigned-trees-miss-the-free-optimum).
A [seven-step regular mesh](#negative-excess-with-every-cut-on-a-regular-mesh)
already permits negative expected excess with every feasible partition
present. The width cost more than covers it in this example.
For continuous cuts on a [nearly rigid interval](#noise-on-a-deterministic-interval-just-above-a-multiple-of-a-large-floor),
a limit formula and a [one-sided simulation](#a-statistical-sign-test-for-the-ordered-minima)
give evidence for a negative sign at zero price with 17 bins
and growing minimum width.
For [unrestricted partitions](#switching-between-unrestricted-partitions)
a Gaussian identity isolates small upward jumps and a second formula
integrates the competing knots in a Brownian bridge. Even the full width cost
[can fail to cover a negative conditional switching term](#why-averaging-over-a-whole-cell-is-still-insufficient)
when the exterior path is frozen.
[A second integration by parts](#which-switches-can-lose-noise-after-two-integrations)
shows that relocating just one cut contributes zero inside a
switching surface. Negative terms can occur where two such
surfaces meet a switch involving several cuts.
[Pooling downward jumps](#the-cost-of-pooling-downward-jumps)
saves at least one unit of expected loss per deleted cut plus
a sharp allowance for the downward jumps. The pooled cuts
still depend on the noise. Their loss has
[a local lower bound](#a-local-test-using-the-lowest-selected-cut)
using the lowest selected cut in a short window. After
[subtracting almost all the slope](#the-noise-per-surviving-bin-near-full-slope-removal)
before pooling, the ratio of expected noise to expected count
tends to one third.
On a [fixed span of three minimum widths](#three-bins-against-a-free-cut-on-a-fixed-span)
a free cut competes against three equal bins. This comparison gives a
strict gap in risk even with a data-chosen price. At floor $1.9$
[the noise excess changes sign with the span](#noise-on-three-minimum-widths-with-moving-endpoints)
for each fixed price in $(0,1.48]$. The unrestricted long-interval
risk comparison remains open.

## One movable knot, including the option to reject it

On a deterministic parent of length $T$ with $2d<T$, permit one split
at any $u\in[d,T-d]$. Set
$$
 r=d/(T-d),\qquad V=(1-\tfrac12\log r)^{-1},\qquad
 b=T^{3/2}/4,\qquad \beta=b-\sqrt{Td(T-d)}/2,
$$
$$
 J=\left(\sqrt{V+4(1-r)/\pi}-\beta\right)_+^2-1.
$$
For a mandatory split the best-fitting cut satisfies $E(N-2)\ge J$.
For an optional split at price $\lambda$, if
$b-\beta>\sqrt\lambda$ and $b-\sqrt\lambda\ge1$, then
$$
 E(N-m)\ge J-p\{G(b-\sqrt\lambda)-G(b+\sqrt\lambda)\},
$$
$$
 p=\min\left(1,\frac{2\lambda}{\pi(1-r)}\right),\qquad
 G(x)=x\exp(-x^2/2)/\sqrt{2\pi}.
$$

For $T=4,d=1.58,\lambda=0.24$ this gives **0.16785** extra noise
per parent for a mandatory split and **0.10276** for the penalised fit.
Here $T<3d$, so the optional rule covers every feasible partition of
this deterministic interval. The latter lower bound is over 0.025 per
unit length. It also exceeds 0.026 per parent uniformly at $T=4$,
$d\in[1.54,1.62]$, $0\le\lambda\le0.25$. Indeed, bound $V$ below
and $\beta$ above at the lower endpoint, use the upper endpoint for
the other occurrences of $r$, and take the largest price in the
correction since $G$ decreases above one. At the regular-optimal
parent length $T=2\sqrt[3]6$, $d=1.58$, $\lambda=0.24$ the extra
noise still exceeds 0.044 per parent. Also $B+m\ge T r_*$ for every partition by the
regular-bin inequality applied binwise. Consequently this gives a strict
gap for repeated length-four blocks with forced block boundaries.
The proof does not condition on endpoints selected from the data.

**Proof.** The fitted noise on a split parent equals the squared
normalised total increment plus $Z_u^2$, where $Z_u$ is the standardised
right-minus-left Brownian contrast. The selector maximises $|Z_u+\mu_u|$
with $\mu_u=\sqrt{Tu(T-u)}/2\in[b-\beta,b]$. Write $M=\max_u Z_u$.
The chosen noise magnitude is at least $(|M|-\beta)_+$.
Indeed for $M<0$ every noise contrast is at most $M$. For $M\ge0$
compare with a knot attaining $M$ and apply the triangle inequality.
The normalised total increment contributes one in expectation. The
reverse triangle inequality in $L^2$ therefore reduces the first claim
to $E M^2\ge V+4(1-r)/\pi$.

In log odds coordinates $t=\log(u/(T-u))-\log r$ the contrasts have
Ornstein–Uhlenbeck covariance $e^{-|t-s|/2}$ on $[0,H]$, $H=-2\log r$,
by the bridge covariance. Define
$$
 C=V\left((Z_0+Z_H)/2+\tfrac14\int_0^H Z_t\,dt\right)
$$
in these coordinates. Direct integration yields
$\operatorname{Cov}(C,Z_t)=V$ for every $t$, hence
$\operatorname{Var}C=V$ and the process $Z-C$ is independent of $C$.
Thus $\operatorname{Var}M\ge V$. Furthermore the increment variance
$2(1-e^{-x/2})$ dominates $2(1-r)x/H$ on $[0,H]$ by concavity.
Sudakov–Fernique comparison with $\sqrt{2(1-r)/H}\,W(t)$ and reflection
give $EM\ge2\sqrt{(1-r)/\pi}$. This proves the desired second moment.
The comparison can be applied on nested finite grids followed by
monotone convergence of the maxima minus their initial value.

If no split is chosen, all observed contrasts have absolute value at
most $\sqrt\lambda$. Then $M<0$ and $|M|\le|Z_{T/2}|$ in the original
coordinates. The previously credited lower bound $(|M|-\beta)_+^2-1$
can therefore be removed at cost at most
$(Z_{T/2}^2-1)1_{\{|Z_{T/2}+b|\le\sqrt\lambda\}}$ in expectation,
since the displayed variable is nonnegative even on samples where
some other knot earns a split. Moreover both endpoint cuts
must also fail to earn a split. Given the midpoint contrast, their
noise contrasts are conditionally independent normals with variance
$1-r$ by the OU covariance. Each must land in an interval of length
$2\sqrt\lambda$. Bounding both probabilities by length times peak
density shows that their joint conditional probability is at most
$p$. Multiplying the midpoint bound by $p$ and integrating against
a standard normal density gives the stated correction. The parent increment is common
to both choices.

## Three bins against a free cut on a fixed span

**Theorem (Computer-assisted).** In the unit-slope Brownian experiment
fix $d>0$ and a deterministic interval of length $3d$. Compare the
three equal bins with **every** two-bin partition of minimum width
$d$, maximising empirical squared energy minus a nonnegative price
$\lambda$ per bin. Even if the price and tie breaking depend on the
path, the expected loss per length exceeds $0.90$.

Allow also a single bin, so the search now covers all feasible
partitions. Then the same lower bound holds for any path-dependent
price satisfying
$$
 0\le\lambda\le\max(3,27d^3/4).
$$
For arbitrary path-dependent prices the mean exceeds $0.85$ if
$d\ge1.3$ and $0.95$ if $d=1.9$. Every **fixed** finite price at
every floor gives strictly more than $r_*=3/(2\sqrt[3]6)$, but
the infimum over fixed pairs for this last menu equals $r_*$.
An independent AI agent reviewed the proof and the checker. No human has read this.

These comparisons add over preassigned blocks. In a long unrestricted
fit the outer cuts depend on the path. The conditional bridge argument
below needs deterministic boundaries.

**What moving one cut forces.** Rescale lengths by $d$ and the
cumulative data by $\sqrt d$. Up to an affine term the data are
$B(x)+tx^2/2$ on $[0,3]$, $t=d^{3/2}$. Write $A_1,A_2,A_3$ for
the independent standard normal increments of $B$ on the three units,
and put
$$
 z=(A_3-A_1)/2,\qquad y=(A_1-2A_2+A_3)/\sqrt6 .
$$
They are independent with variances $1/2,1$. The energy of three bins
above a single bin, before prices, is
$Q=2(t+z)^2+y^2$, by projecting on those two contrasts.

At cut $1+s$, $0\le s\le1$, let $p=s(1-s)$ and
$g=\sqrt{(2+p)/3}$. The two-bin energy above a single bin is
$(C(s)/g)^2$, where $C$ is the height of the chord between the outer
endpoints above the data at the cut. We have
$$
 C(s)=t+z+(2s-1)y/\sqrt6+\beta(s)+tp/2 ,
$$
with $\beta$ the negative of the standard Brownian bridge on the middle
unit, independent of $z,y$. The signal contrast is $3tg/2$, at most
$m=\sqrt{27}\,t/4$.

Write $M=\max_s|C(s)|/g$. Evaluate at the maximiser of
$(2s-1)y/\sqrt6+\beta(s)$ and denote its maximum by $v$. Since
$g\le\sqrt{2/3}(1+p/4)$ and a ratio of affine functions with positive
denominator takes its minimum at an endpoint of $[0,1/4]$,
$$
 M\ge L=\sqrt{3/2}
 \left[\min\{t+z+v,\ (18t+16(z+v))/17\}\right]_+ .
$$

**Loss after selection.** All outcomes include the squared
standardised total noise increment, of mean one, and bias at least
$t^2/4$. Above these common terms define
$$
 D_2=5t^2/16+(L-m)_+^2,\qquad
 D_3=\max\{2z^2,L^2-4tz-2t^2\}.
$$
Indeed, in these rescaled coordinates the bias of a bin of length
$l$ in original loss units is $t^2l^3/12$ and its noise cost is
$(\Delta B)^2/l$. For two bins the bias is at least $9t^2/16$ by convexity, and the
absolute noise contrast is at least $(M-m)_+$. For three bins
the remaining loss is $2z^2+y^2$. Winning implies $Q\ge M^2+\lambda$,
giving $D_3$. For one bin the remaining loss is $2t^2$ and winning
requires $M^2\le\lambda$. When $L^2>3$ and $\lambda$ is within the
displayed range, a single-bin win therefore requires $L\le2m$,
so $D_2\le2t^2$. Thus take $D=\min(D_2,D_3)$, capped at $2t^2$
when $L^2\le3$. For unrestricted prices with all counts allowed
cap it everywhere. In either case a lower bound on risk per length is
$$
 (1+t^2/4+E D)/(3d).
$$

If the fixed price exceeds $4m^2$, choosing two bins requires $M>2m$,
so their loss strictly exceeds that of the single bin. Choosing three
requires $Q\ge2\lambda>8t^2$. By the triangle inequality the squared
noise contrast norm then exceeds $2t^2$, with the same conclusion.
The probability of a split is positive at every finite price by just
one deterministic contrast. The single-bin mean per length
$1/(3d)+3d^2/4$ is at least $r_*$. At $3d=\sqrt[3]6$ it equals
$r_*$ and the selected mean tends to this as price tends to infinity
by dominated convergence, since widths are bounded below and Brownian
suprema have finite second moments.

**Integration.** For $w\ge0$, reflection on the bridge gives
$\Pr(v\le w\mid y)=1-\exp[-2(w^2-y^2/6)]$ if $|y|\le\sqrt6 w$
and zero otherwise. Integrate over $y$. The variables $z,v$ are
independent, with joint law
$$
 \frac{2\sqrt3}{\pi} e^{-z^2}\,dz\,dG(v),\qquad
 G(v)=\int_0^v e^{-3r^2}\,dr-e^{-2v^2}\int_0^v e^{-r^2}\,dr .
$$
The [integer checker](../sim/homogeneous/check-three-bin.py) uses
cells of side $1/64$ on $[-3,3]\times[0,3]$. Off this rectangle
use only the common terms. Bound masses from below by the Taylor
polynomials of degrees 139 and 140 in the exponent, integrated
termwise, and $2\sqrt3/\pi>1.10265$.

Use width panels of step $1/200$ from $0.35$ to $3.2$, also
testing $1.9$ separately. Outside that range $1/(3d)+d^2/12>0.90$.
Use the smallest $v$ throughout a cell. For $D_2$, take the smallest
$z$ as well. Before taking the positive part in $L-m$ one may
omit the truncation at zero in $L$. What remains is the minimum of
two affine functions of $t$, so take the worse endpoint. To decide
if $L^2\le3$ is possible use the lower corner in all three variables.

For $D_3$ minimise $2z^2$ separately. The term $L^2-4tz-2t^2$
is concave in $t$ because the squared slopes in the two branches of
$L$ are below two. It is also concave in $z$ after subtracting
$3z^2/2$. These assertions hold on each squared positive-part
branch and survive taking the minimum. Thus use the four corner
values in $t,z$ and subtract $3/(8\cdot64^2)$ for the interpolation
error in $z$. The checker rounds outwards on denominator $10^9$
for masses, $t$ and lengths, then uses integer products and exact
fractions, taking the largest denominator $3d$ in each width panel.

### Noise on three minimum widths with moving endpoints

**Theorem (Computer-assisted).** Let $0<d\le2.537$, $b=(3d)^{3/2}/4$
and $0\le\lambda\le(b+1)^2$. On a deterministic interval of length
$3d$ maximise penalised energy over all feasible partitions. Then
$$
 E(N-m)>
 \begin{cases}
 0.11 & 0<d\le1.9,\\
 0.02 & 1.9<d\le2.1,\\
 0.01 & 2.1<d\le2.537.
 \end{cases}
$$
The price, tie breaking, and even the decision whether to **allow**
the equal triple may all depend on the path.

More generally, allow both endpoints to depend on the path,
converging in probability to preassigned locations $3d$ apart.
Use continuous cuts or meshes, possibly random, with maximum
step tending to zero in probability. Require score deficit tending
to zero in probability and uniformly bounded interval lengths.
The liminf of the expected excess is strictly above the same bound.
A long fit can select endpoints far from the prescribed sites,
so its sign remains open. An independent AI agent checked the
argument and the arithmetic. No human has read this.

**Proof.** Use the variables $t,z,y,Q,C(s),g,M$ of the
[three-bin comparison](#three-bins-against-a-free-cut-on-a-fixed-span).
Here $b$ denotes the largest signal contrast to keep $m$ for the count.
The estimates below depend only on $|y|$, since reflecting
the middle bridge in time reverses the sign of $y$ in the
contrast formula. Use $y\ge0$ with the half-normal law.
Conditionally on $z,y$, for $w\ge0$ we have
$$
 P(M>w\mid z,y)\ge L(w):=\exp\big[-(2u^2-y^2/3)_+\big],
$$
$$
 u=\left(\max\{a_0w-t,a_1w-9t/8\}-z\right)_+,\qquad
 a_0=\sqrt{2/3},\qquad a_1=17a_0/16 .
$$
Indeed if the tilted bridge maximum $v$ in that proof exceeds $u$,
the positive contrast there exceeds $w$ by the tangent bound on $g$.
Use the conditional bridge tail above.

**Using the curvature of the chord.** For the last floor range
we improve the tail estimate $L(w)$ by retaining part of the
quadratic in $s$. Take
$$
 0\le h\le (2t-a_0w)_+/16,\qquad
 0\le\rho\le\min\left(1,\frac{4h}{u+\sqrt{u^2+1}}\right).
$$
Use the probability bound one as before when $u\le y/\sqrt6$.
Otherwise the new lower bound is
$$
 L_h(w)=\exp\left[-(2u^2-y^2/3)(1-\rho)-8h^2/3\right].
$$
Indeed the tangent bound on $g$ means it suffices to have
$(2s-1)y/\sqrt6+\beta(s)+4hp>u$ somewhere. The shift of the
standard bridge by $4hp$ multiplies its law by the density
$\exp(8hI-8h^2/3)$ where $I=\int_0^1\beta(s)\,ds$, since
$\operatorname{Cov}(\beta(s),I)=p/2$ and $\operatorname{Var}I=1/12$.

Condition on the **unshifted** crossing $v>u$ and put
$a=u+y/\sqrt6$, $c=u-y/\sqrt6$. Then
$$
 E[I\mid v>u]=ac\,\frac{\bar\Phi(a+c)}{\varphi(a+c)} .
$$
To see this, $X(s)=u-(2s-1)y/\sqrt6-\beta(s)$ is a bridge
from $a$ to $c$. Reflect after its first hit of zero at $\eta$.
Given the crossing, the reflected path is a bridge from $a$ to
$-c$, of mean integral $(a-c)/2$. Undoing the reflection adds
$c(1-\eta)$ in conditional mean given $\eta$ since the path
after the hit is a bridge from zero. Thus $E[I\mid v>u]$
equals $cE[\eta\mid v>u]$. Write $\varphi_s$ for the density of
$N(0,s)$. The hitting density $a\varphi_s(a)/s$ gives
$$
 \varphi(a+c) E[\eta\mid v>u]
 =a\int_0^1\varphi_s(a)\varphi_{1-s}(c)\,ds=a\bar\Phi(a+c).
$$
For the last equality differentiate the integral in $a$. Its
negative derivative is $\varphi(a+c)$ by the same first hit
decomposition on the way to $-c$, and it vanishes at infinity.

Apply Jensen's inequality to the density conditional on crossing.
Use $\bar\Phi(2u)/\varphi(2u)\ge1/(u+\sqrt{u^2+1})$, immediate
from the nonnegative variance of a standard normal truncated
below at $2u$. This proves the new bound. The argument allows
rounding $u$ upwards and choosing $h,\rho$ with the displayed
inequalities. For fixed rounded $u,h,\rho$ it is valid to use the
smallest $y$ in a cell, since $\rho\le1$.

**Accounting for the count.** Write $\Delta$ for the change in noise
excess from the equal triple, whose own mean excess is zero. Put
$$
 q=\sqrt Q,\qquad A=1-2z^2-y^2,\qquad U=A+(M-b)_+^2 .
$$
Pointwise,
$$
 \Delta\ge \min(0,U) + 1_{\{M>q\}} U_+ . \tag{N}
$$
With two bins the gain in count is one and the selected squared
noise contrast is at least $(M-b)_+^2$, so $\Delta\ge U$.
With one bin the gain in count is two and
$M\le\sqrt\lambda\le b+1$, again giving $\Delta\ge U$.
If the triple wins, $M\le q$, so the right side is nonpositive.
The same bound therefore covers both menus on the same path.

Put $\sigma=\sqrt{(-A)_+}$ and $\tau=(q-b)_+$. As a function of
$M$, the right side of (N) starts at $\min(0,A)$, jumps by
$(A+\tau^2)_+$ just above $q$, and has derivative $2r$ at
$M=b+r$ for $r>0$ outside $(\sigma,\tau)$, zero elsewhere
apart from breakpoints. Take the excluded interval empty when
$\sigma\ge\tau$. Thus the conditional mean gain is at least
$$
 \min(0,A)+(A+\tau^2)_+L(q)
   +\int_{[0,\infty)\setminus(\sigma,\tau)} 2rL(b+r)\,dr .
$$

**Uniformity in the floor.** Couple the experiments in floor
units using the same $B$ on $[0,3]$. Regard $M,q,b$ as functions
of $t=d^{3/2}$, so $b(t)=\sqrt{27}\,t/4$. Each signed candidate
for $M$ is affine in $t$ with slope at most $\sqrt{27}/4$, by
the signal contrast formula. Thus $M(t)-b(t)$ is nonincreasing.
Also $q(t)-b(t)$ is convex, since $q(t)$ is the Euclidean norm
of $(\sqrt2(t+z),y)$. Over a range $t_0\le t\le t_1$ the
right side of (N) is therefore bounded below by its value at
$$
 M=M(t_1),\qquad b=b(t_1),\qquad
 q=\max\{q(t_1),q(t_0)+b(t_1)-b(t_0)\}.
$$
Indeed it is nondecreasing in $M-b$ and nonincreasing in $q-b$,
so we may use the worst of each separately. Use $t_1$ also
in the lower tail function $L$. The endpoint $t_0=0$ here is
only a value in the contrast formulas.

**Quadrature.** The [integer check](../sim/homogeneous/check-three-noise.py)
uses the rectangle $[-3,3]\times[0,4]$ in $z,y$.
Its density is $\sqrt2\exp(-z^2-y^2/2)/\pi$.
Outside that rectangle the gain is at least $1-2z^2-y^2$,
since $2z^2+y^2\ge16$. Either $|\sqrt2 z|$ or $y$ exceeds four,
so by independence the total loss is at most
$4(4\varphi(4)+\bar\Phi(4))<0.0024$.

Use squares of side $1/n$. Round $q,b$ up and $A$ down in (N),
then calculate the jump and integration limits from these
replacements. This is valid since the right side of (N) is
nondecreasing in $A$ and nonincreasing in $q,b$. For $L$ take
the least $z,y$. If the resulting credit is negative, multiply by
the largest density factor on the cell, otherwise by the smallest.

For the integral use full panels $[(j-1)/R,j/R]$ avoiding the open
excluded interval, truncated at four. Use the right endpoint in
$L$ with exact weight $(2j-1)/R^2$. The checker precomputes tail
sums for each $z$ cell. Specifically let $u_j$ be the rounded upper
bound for $u$ at the right endpoint. Up to $6u_j^2\le y_{\rm low}^2$
the probability bound is one. Afterwards sum $(2j-1)e^{-2u_j^2}$
and divide by $R^2 e^{-y_{\rm low}^2/3}$. The same rounded terms
are used throughout, so subtracting two tail sums gives exactly the
sum of the individual lower bounds between the two starts, before
division.

Use scale $2^{30}$ for height enclosures. Compute square roots by
integer square roots and directed rounding. For $e^{-v}$ use
monotonicity on a grid of step $1/4096$ up through $30$, enclosing
the one-step multiplier between its degree three and two Taylor
sums. Iterate with outward rounding at scale $10^{14}$.
Above $30$ use zero and the upper bound at $30$. All signs in the
mass calculation are decided before applying the common factor
$\sqrt2/\pi>0.45$ to the positive final sum. Take $n=R=64$
for $d$ from zero through one, and
$n=R=128$ for $[1,1.9]$ and $[1.9,2.1]$. After the tail
deduction the lower bounds exceed $0.204,0.113,0.023$
respectively.

On $[2.1,2.537]$ take $n=R=128$ with the curved tail bound.
Round the upper limit for $h$ down using a lower bound on $t$
and an upper bound on $a_0$. Round the upper limit for $\rho$ down
in units of $1/4096$ using this $h$ and an upper bound on the
denominator. Use $L_h(q)$ directly for the jump. In the integral,
after the panels with probability one use
$$
 C_j=\exp[-2u_j^2(1-\rho_j)-8h_j^2/3],
 \qquad L_{h_j}(b+j/R)=
 C_j\frac{e^{-\rho_j y_{\rm low}^2/3}}{e^{-y_{\rm low}^2/3}} .
$$
Lower $C_j$ first, then replace the numerator exponential by
its degree-three Taylor lower bound. This only requires four
tail sums of $(2j-1)C_j\rho_j^k$ for $k=0,1,2,3$ using the
same rounded $C_j$ throughout. Take the positive part before
dividing by an upper bound on the denominator. With the same
tail deduction this gives a lower bound above $0.011$.

**Moving endpoints.** Pass to a subsequence realising the liminf,
then one with convergence of endpoints, mesh sizes and deficits
almost surely. Eventually there are at most three bins on each
such path. Take further pathwise subsequences along which the bin
count is constant and the cuts and price converge, possible by
compactness. Noise and scores then pass to the limit by continuity.
Every two-bin placement in the limiting window can be approximated
on the moving interval, since the admissible cut range has limiting
length $d>0$ and the mesh size tends to zero. Any limiting triple
is the equal triple. Thus (N) holds for every limiting fit, using
only competition with every two-bin placement. The liminf of the
realised noise excess has this same lower bound relative to the
equal triple on the preassigned interval. Fatou's lemma now applies
since $N-m$ is bounded below by minus the length divided by $d$.

**Sign change (Paper).** At $d=1.9$ fix any $0<\lambda\le1.48$.
With all cuts allowed, on deterministic intervals shrinking to
$2d$ from above the mean excess tends to
$$
 G(a+\sqrt\lambda)-G(a-\sqrt\lambda)<0,\qquad
 a=(2d)^{3/2}/4,\quad G(u)=u\varphi(u).
$$
Indeed the split window shrinks to a point. Its limiting
standard normal noise contrast $Z$ earns the split when
$|Z+a|>\sqrt\lambda$. Ties have probability zero, and the
squared Brownian supremum on a fixed compact interval dominates
the noise up to a constant. Integrate $(Z^2-1)$ over this event.
The sign follows as $G$ decreases above one. If
$a-\sqrt\lambda<1$, it is still above $0.63$, and
$G(0.63)>G(2.7)\ge G(a+\sqrt\lambda)$. Thus even the full
continuum menu, at a fixed floor and positive price in this
range, gives both signs on different deterministic spans.
An independent AI agent checked the two-bin calculation.
No human has read this.

#### A finite allowance for moving the two ends

**Corollary (Computer-assisted).** For $0<d\le1.9$ under the
same price ceiling,
start with two fixed sites $3d$ apart. Let either end move by
at most $10^{-6}d$ in either direction, using the whole path
to decide. With continuous locations and an exact optimum on
the resulting interval,
$$
 E(N-m)>0.025.
$$
Allowing three bins whenever feasible is optional. This is an
unconditional bound, so it gives no bound after conditioning
on special behaviour of the path near the ends. An independent AI
agent checked the perturbation bounds. No human has read this.

Work in floor units about $0,3$. Put $\epsilon=10^{-6}$,
$M_0=\min(M,12)$ and
$$
 D=\max_{j=0,1,2,3}\ \sup_{|h|\le\epsilon}|B(j+h)-B(j)|.
$$
Use a two-sided Brownian motion. Call the event $D\le0.005$,
$\max_i|A_i|\le6$ good. On this event we compare the moving
contest with (N) using the modified parameters
$$
 \widetilde M=M_0,\qquad
 \widetilde b=b+0.020,\qquad \widetilde q=q+0.037 .
$$

**Two bins.** The maximum absolute data contrast $M'$ on the
moving interval is at least $M_0-0.019$. To see this, move the
cut attaining $M$ to the nearest point of the new feasible
interval. It stays put or moves within $\epsilon$ of one of
$1,2$. The two lengths $u,v$ each change by at most $2\epsilon$.
The coefficient $u/(u+v)$ of the right endpoint in the chord
changes by at most $2\epsilon/(3-2\epsilon)$ by differentiation.
The noise chord height relative to the cut thus changes by at
most $3D+13\epsilon$, using $|B(3)-B(0)|\le18$. The signal part
$tuv/2$ changes by at most $11\epsilon$. The normalising factor
$\sqrt{uv/(u+v)}$ stays above $0.8$ and changes by at most
$2.5\epsilon$ since both partial derivatives of its square
are at most one. The contrast can therefore fall below $M_0$
by at most
$$
 (3D+24\epsilon+12\cdot2.5\epsilon)/0.8 < 0.019 .
$$
The signal contrast on the moving interval is at most
$t(3+2\epsilon)^{3/2}/4\le b+4\epsilon$. Thus a two-bin winner
has squared noise contrast at least $(M_0-\widetilde b)_+^2$.
For a one-bin winner $M'\le b+1$ so the same quantity is at most one.

**Three bins.** Every cut of a feasible triple is within
$\epsilon$ of its corresponding integer. Subtract the common
signal height $1.5t$. The three normalised data increments
have the form
$$
 A_i'/\sqrt{l_i}+t\sqrt{l_i}(x_i-1.5)
$$
with noise increments $A_i'$, widths $1\le l_i\le1+2\epsilon$
and bin midpoints $x_i$. Subtract also the mean of the three old
noise increments times $\sqrt{l_i}$ in each coordinate. The new
Euclidean norm bounds the contrast norm from above, by projection.
At the old triple it equals $q$. Each coordinate changes by at
most $2D+18\epsilon$, using $|x_i-(i-1/2)|\le\epsilon$.
Consequently a winning triple implies
$M_0\le M'+0.019\le q+\sqrt3(2D+18\epsilon)+0.019<\widetilde q$.

**Loss of accuracy.** In the three-bin comparison the noise
sum can fall below $\sum A_i^2$ by at most
$$
 E_0=4D\sum |A_i|+2\epsilon\sum A_i^2 ,
$$
since $|A_i'-A_i|\le2D$. The same error covers the fall in
the squared total noise increment divided by interval length
for the other two counts, by applying the same estimate to
$\sum A_i$ with denominator at most $3+2\epsilon$.
Thus on the good event the excess is at least
$\sum_i A_i^2-3$ plus the modified right side of (N) less $E_0$.

The [checker](../sim/homogeneous/check-three-noise.py) lower
bounds the mean of the modified right side by $0.0628$.
Use the same first two floor ranges as before. The cap preserves
monotonicity of $M_0(t)-b(t)$ since it is the minimum of two
nonincreasing functions. The shifts of $b,q$ are constant in $t$.
Apply the same endpoint comparison, then the shifts. On the
integration rectangle $\widetilde q$ and
$\widetilde b+4$ are below $12$, so the cap on $M$ affects
none of the probabilities used. Off the rectangle the preceding
tail deduction still applies.

Reflection gives $\Pr(D>u)\le32\bar\Phi(u/\sqrt\epsilon)$.
Use $16e^{-u^2/(2\epsilon)}$ for this bound above
$u=\sqrt{6\epsilon}$ and one below. Hence
$E D^2\le(6+32e^{-3})\epsilon<8\epsilon$ and
$E E_0\le12\sqrt{8\epsilon}+6\epsilon<0.034$.
Mills' inequality gives bad probability
$p\le32\bar\Phi(5)+6\bar\Phi(6)<10^{-5}$.
On this exceptional set the actual excess is at least $-3$.
The modified right side of (N) is at most $145$, since $M_0\le12$
and $A\le1$. Thus the expected cost of discarding the set
is at most
$$
 (145+108)p+6(6\varphi(6)+\bar\Phi(6))<0.003 ,
$$
by truncating each $A_i^2$ at 36. These estimates give the claim.

**A limitation for large floors (Paper).** The freedom to decide
whether three bins compete cannot preserve the sign at every floor.
At price zero start at zero and use length $3d$ when $|y|\le1$,
length $3d-\eta_d$ otherwise, with $y$ from the nominal three
increments and any deterministic $0<\eta_d<d$ with $\eta_d/d\to0$.
All feasible partitions compete on the resulting interval. Then
$$
 \lim_{d\to\infty}E(N-m)=-2\varphi(1)<-0.48 .
$$
In particular the allowed displacement can tend to zero even
in original units.

Indeed couple all experiments by the same Brownian path in
floor units. After division by $t^2=d^3$ the empirical energies
converge uniformly to the signal energies since all lengths are
at least one and the path is bounded on $[0,3]$. On the longer
span the equal triple eventually wins by its strict signal gap.
On the shorter span the limiting contest has one or two bins.
The two-bin midpoint is feasible in the limit and uniquely
maximises signal energy by strict convexity of the width cost.
Thus two bins eventually win there and the cut converges to
the midpoint. The change in noise excess from the equal triple
converges on $|y|>1$ to
$$
 1-2z^2-y^2+\left(\frac{z+\beta(1/2)}{\sqrt{3/4}}\right)^2.
$$
The last squared contrast and $2z^2$ both have mean one
independently of $y$. All terms are dominated by a constant
times one plus the squared path supremum, so the mean change
tends to $E[(1-y^2)1_{\{|y|>1\}}]=-2\varphi(1)$.
An independent AI agent checked this calculation. No human has read this.

## Why a general equal-rank Stein argument can fail

A two-partition example shows that even fixed counts and a straight
line do not ensure $E(N-m)\ge0$ for every menu. Let $s$ grow and fit
on $[0,20s]$. Give the optimiser just two partitions, each with three
bins, specified by their internal cuts in units of $s$:
$$
 P_s=(4+\epsilon_s,9),\qquad Q=(8,10),\qquad
 \epsilon_s=\frac{8\sqrt{80}}9 s^{-3/2}.
$$
Both respect any fixed floor eventually and all prices cancel.
In the white-noise coordinates rescaled to $[0,20]$ write $D_s=P_s-Q$
for the projection difference, $D$ for its limit, $f(x)=x$ and
$Z$ for white noise. The signal in these coordinates is $s^{3/2}f$.
Direct projection gives
$$
 \langle f,Df\rangle=0,\quad \|Df\|^2=80,\quad
 \langle Df,D^2 f\rangle=435/22 .
$$
For example $Df$ has successive values $-2,5/2,-5/2,11/2,-1/2$
on the common refinement with cuts $4,8,9,10$.
Differentiating minus the sum of cubic biases yields
$\langle f,D_sf\rangle=(9/4)\epsilon_s+O(\epsilon_s^2)$.
After division by $2s^{3/2}\sqrt{80}$, the score difference converges
to $1+\langle n,Z\rangle$, $n=Df/\sqrt{80}$.
This follows in probability since the moving interval projections
converge in Hilbert–Schmidt norm. The quadratic noise forms converge
in $L^2$ as well, by the Gaussian quadratic moment identity and zero
trace. Ties in the limit have probability zero. Subtracting the
baseline noise of $Q$ and conditioning on the scalar normal gives
$$
 \lim E(N-3)=E[\langle Z,DZ\rangle 1_{\{\langle n,Z\rangle>-1\}}]
 =-\frac{87}{352}\frac{e^{-1/2}}{\sqrt{2\pi}}
 =-0.05980\ldots .
$$
Indeed the conditional mean given $\langle n,Z\rangle=x$ is
$\langle n,Dn\rangle(x^2-1)$. This is a restricted-menu obstruction.
The [comparison for many freely moving cuts](knot-tilt.md#many-movable-knots-near-the-largest-count)
uses the full set of feasible locations near the largest count.
For the unrestricted penalised optimum, [positive excess is proved
on part of the parameter range](knot-tilt.md#positive-excess-at-the-penalised-count).

## Negative excess with every cut on a regular mesh

**Theorem (Paper).** On a regular mesh of seven steps of length
$h=\sqrt[3]6$, use the linear signal $x$, price zero and floor
$1.9$. Let *every* feasible mesh partition compete. Then
$$
 E(N-m)<-0.04.
$$
In fact any floor in $(h,2h]$ gives this same result. The width
cost alone is $43h^2/84>r_*$ per unit length,
so this example still loses to equal bins. An independent AI agent
checked the argument and the constants. No human has read this.

It follows also that for a fixed periodic mesh the expected noise
can be smaller than the expected count by a positive amount per
unit length on arbitrarily long horizons. In each block of seven
steps offer the ends and the four interior points $2h,3h,4h,5h$
from the start. An omitted block boundary can always be inserted
feasibly, almost surely with strict gain since only finitely many
chord triples are involved. This separates the independent blocks,
so the expected deficit per unit length is greater than
$0.04/(7h)$. These are mesh results. They give no sign for the
continuum, or even for the full regular mesh on long horizons.

**Why three choices matter.** With widths at least two steps, all
the maximal partitions have three bins. Every smaller count admits
an additional cut and strict improvement almost surely. In step
indices let the three partitions be
$$
 A=(2,5),\qquad B=(3,5),\qquad C=(2,4).
$$
Each of the moves from $A$ relocates just one cut. The moves take
space from the same middle bin and cannot be made together. With a
strong signal, choosing the better of these two moves selects
*less* noise on average. The bound below controls how much of this
effect is lost at the stated scale.

**Proof.** Write $A,B,C$ also for the averaging projections on the
seven elementary intervals, and use orthonormal white noise
coordinates. The data are $h^{3/2}f+Z$, where
$f=(1/2,3/2,\ldots,13/2)$ and $Z$ is standard Gaussian. The three
squared projected norms of $f$ are equal, since the bin widths
are permutations of the same list. Put
$$
 D=B-A,\quad F=C-A,\quad p=D f,\quad q=F f,\quad
 \sigma=\sqrt5/3 .
$$
Both $D,F$ have rank two with eigenvalues $\pm\sigma$.
Indeed the exchanged directions are the two unit centred cut
indicators on a common five-step interval, with correlation $2/3$.
For example
$$
 p=(1,1,-4,1,1,0,0)/2,\qquad
 Dp=(-1,-1,0,1,1,0,0)\,5/6 .
$$
The vectors $q,Fq$ are the negatives of the reversals of $p,Dp$
respectively.
Set
$$
 X=\frac{p\cdot Z}{\sqrt5},\quad
 W=\frac{Dp\cdot Z}{\sigma\sqrt5},\quad
 Y=\frac{q\cdot Z}{\sqrt5},\quad
 V=\frac{Fq\cdot Z}{\sigma\sqrt5}.
$$
These are standard normals with $X,W$ independent and $Y,V$
independent. The remaining correlations are
$$
 E XY=r=7/20,\qquad E WV=-1/4,\qquad
 E XV=E YW=c=3/(4\sqrt5).
$$
In the orthonormal pair defining $X,W$, $D$ acts by interchanging
the directions and multiplying by $\sigma$. Thus
$Z^\top DZ=2\sigma XW$, and similarly for $F$.

Let $L=(0,X,Y)$ and $U=(0,XW,YV)$. The winner $J$ maximises
$U+a L$ with $a=3h^{3/2}=3\sqrt6$. This follows by subtracting
the score on $A$ and dividing by $2\sigma$. Since $E Z^\top A Z=3$,
$$
 E(N-m)=2\sigma E U_J .
$$
Let $J_0$ maximise $L$ alone. By symmetry and normal regression,
with $b=(1-r)/\sqrt{1-r^2}$,
$$
 \begin{aligned}
 2\sigma E U_{J_0}
 &=4\sigma E[XW\,1_{X>0,\,X>Y}]\\
 &=-\frac{4\sigma c}{\sqrt{1-r^2}}
       \int_0^\infty x\varphi(x)\varphi(bx)\,dx
 =-\frac9{4\pi\sqrt{39}}<-0.114 .
 \end{aligned}
$$
This is the exact limit as the step length grows and the floor
stays between one and two steps, by dominated convergence.

**The finite step length.** The gain $U_J-U_{J_0}$ is nonnegative.
On $\{W<-a\}\cup\{V<-a\}$ its expectation with the indicator is
at most $2\sqrt{2\bar\Phi(7)}<0.00001$, by Cauchy–Schwarz on
$|XW|+|YV|$. Off that event the signs of the two competing moves
are unchanged, so a gain requires both to have positive linear
terms. By symmetry it remains to bound twice
$$
 E[R\,1_{0<D_0<S,\ R\ge aD_0}],\qquad
 S=X+Y,\quad D_0=X-Y,\quad R=YV-XW .
$$
Here $S,D_0$ are independent normals of variances $27/10,13/10$.
Conditionally on them $R$ is normal with mean $\eta S D_0$ and
variance $v^2$, where
$$
 \eta=7\sqrt5/117<0.134,\qquad v^2=7S^2/13+D_0^2/3 .
$$
Indeed $2R=S(V-W)-D_0(V+W)$ and the Gaussian pairs
$(S,V+W),(D_0,V-W)$ are independent. On $0<D_0<S$, the
conditional truncated moment equals
$$
 \eta S D_0\bar\Phi(z)+v\varphi(z),\qquad
 z=D_0(a-\eta S)/v.
$$
Use the following three regions.

* For $S\le6$, $D_0\le S/2$, we have $v<0.789S$ and
  $z\ge8.2D_0/S$. Bound the density of $D_0$ by $0.351$ and
  extend the two positive integrals to all $S,D_0>0$. This gives
  at most
  $$
    0.351\left(\frac{0.134\cdot3.55}{4(8.2)^2}
                   +\frac{0.789\cdot1.35}{2(8.2)}\right)<0.02342 .
  $$
  We used $E S_+^3<3.55$, $E S_+^2=1.35$ and
  $\int_0^\infty x\bar\Phi(x)\,dx=1/4$.
* For $S\le6$, $D_0>S/2$, we have $v<0.934 S$, $z>3.49$.
  Use $\varphi(3.49)<0.001$, $\bar\Phi(3.49)<0.0003$,
  $E S_+<0.66$ and $E(D_0)_+<0.46$. The cost is at most
  $0.134\cdot0.66\cdot0.46\cdot0.0003+
    0.934\cdot0.66\cdot0.001/2<0.00033$.
* For $S>6$, $E[S1_{S>6}]<0.00085$. Bound $\bar\Phi(z)$ by
  one and $\varphi(z)$ by $0.4$. This costs at most
  $0.00085(0.134\cdot0.46+0.934\cdot0.4/2)<0.00022$.

The normal bounds use Mills' inequality, $3.14<\pi<22/7$
and the degree 40 Taylor lower bound on the positive exponential
in the denominator. Thus $E(U_J-U_{J_0})<0.04801$ and $2\sigma<1.5$,
proving the claim.

## Noise on a deterministic interval just above a multiple of a large floor

**Theorem (Paper).** In the continuum unit-slope experiment fix
$k\ge1$. Use price zero, all partitions, floor $d$ and length
$d(k+1+w)$. Write $\epsilon=\sqrt w$ and $\eta=1/t=d^{-3/2}$.
Suppose $w\downarrow0$, $d\to\infty$,
$\log(1/w)=o(t^2)$ and $tw^{3/2}\to c\in[0,\infty)$. Then
$$
 E(N-m)=A_k(c)w+B_k(c)\sqrt w/t+o(w+\sqrt w/t). \tag{OM}
$$
Here $B_k(c)\ge0$, and $B_k(c)>0$ for $k\ge2$. To give the
coefficients, let $V_1,\ldots,V_k$ be independent standard
Brownian motions. On the simplex
$0=u_0\le u_1\le\cdots\le u_k\le u_{k+1}=1$ put
$p_j=u_j-u_{j-1}$, $H_c(u)=-(c/8)\sum_{j=1}^{k+1} p_j^2$.
Minimise $\sum_i V_i(u_i)-H_c(u)$. At its almost surely unique
minimiser write $L_i=V_i(u_i)$, $R_i=V_i(1)-L_i$ and $D_i=L_i-R_i$.
Then
$$
 \begin{aligned}
 A_k(c)&=E\left[-2\sum_{i=1}^k L_iR_i
         -\sum_{i=1}^{k-1}(L_iL_{i+1}+R_iR_{i+1})\right]\\
 &=\tfrac12\left(E\sum_{i=1}^k D_i^2
               -E\sum_{i=1}^{k-1}D_iD_{i+1}-k\right),\\
 B_k(c)&=2\operatorname{tr}(\Lambda M_{aa}(\mathbf1,0,H_c)).
 \end{aligned}
$$
Here $\Lambda$ has diagonal two, adjacent entries minus one and
other entries zero. $M$ is the expected ordered maximum defined
in the lemma below. The second formula for $A_k$ follows by
expanding and using the independent terminal values $L_i+R_i$.
At $k=1,c=0$ we have $A_1(0)=1$ by reflection, since $-L_1,R_1$
have joint density $2(x+y)\varphi(x+y)$ on the positive quadrant.

For $w=d^{-r}$ with $1<r<3$ the sign is therefore that of
$A_k(0)$ when nonzero. For $r>3$ and $k\ge2$ it is positive
for all sufficiently large $d$. At $r=3$ the coefficient of $w$
is $A_k(0)+B_k(0)$. More generally if $t\sqrt w\to\gamma\in(0,\infty)$
it is $A_k(0)+B_k(0)/\gamma$. Thus whenever $A_k(0)<0$ there is
a threshold at $\gamma=B_k(0)/|A_k(0)|$. The
[sign test](#a-statistical-sign-test-for-the-ordered-minima)
concerns only $A_{16}(0)$.
These limits concern growing floors, unlike the fixed-floor
limit in [the leading term at a fixed count](knot-tilt.md#exact-leading-term-at-each-fixed-count).
An independent AI agent checked the expansion. No human has read this.

### Twice differentiating the ordered Brownian maximum

**Lemma (Paper).** For independent standard Brownian motions
$W_i$ on $[0,1]$, let
$$
 M(a,b,H)=E\max_{0\le u_1\le\cdots\le u_k\le1}
 \left[\sum_i(a_iW_i(u_i)+b_i u_i)+H(u)\right]
$$
with $H$ deterministic and continuous. For $a_i>0$, $M$ is
twice continuously differentiable in $(a,b)$. The derivatives
through order two are jointly continuous also in $H$ with
the uniform norm. An independent AI agent checked the argument.
No human has read this.

**Proof.** Use dyadic linear interpolation through level $N$.
In each row the independent standard normal coordinates are
the endpoint at level zero and, at level $n\ge1$, the $2^{n-1}$
standardised midpoint deviations from the preceding interpolation.
This follows from the conditional laws of the Brownian bridges.
A level has coefficient functions equal to disjoint tents of
height $d_n=2^{-(n+1)/2}$, since a midpoint on a segment of length
$2^{1-n}$ has conditional variance $2^{-1-n}$. Set $d_0=1$ for
the endpoint function $s\mapsto s$.

Give each level of each row a separate positive amplitude
$\alpha_{in}$, adding $b_i$ to the scaled endpoint coordinate.
The expected maximum is smooth in these parameters by changing
the finite Gaussian densities. Indeed the maximum as a function
of the input coordinates has at most linear growth. Its parameter
Hessian is positive semidefinite by convexity under the original
coupling. Work on compact amplitude and drift boxes, with a
common positive lower amplitude bound.

Fix a single row and level. Conditionally on all other coordinates
let $f(y)$ be the maximum as a function of this block's input
$y=\alpha Z+\mu$, where $Z$ is standard normal and only the
endpoint block can have nonzero $\mu$. Put $T=\|Z\|_\infty$.
The diagonal Hessian entry for $\alpha$ satisfies
$$
 0\le \partial_{\alpha\alpha} E f(\alpha Z+\mu)
 \le \frac{2d_n}{\alpha}E(T^3+2T)
 \le C d_n(1+n)^{3/2}. \tag{H}
$$
To prove this, approximate the maximum on a finite set of times
by log-sum-exp. Each affine function has slope of $\ell^1$ norm
at most $d_n$ and supported on at most one coordinate, since
the tents have disjoint interiors. Thus $\|\nabla f\|_1\le d_n$
and the Hessian of this smooth approximation is a nonnegative
combination of outer products of slope differences, by the
covariance formula. Each difference uses at most two coordinates,
so
$$
 Z^\top f''(y) Z\le 2T^2\operatorname{tr}f''(y).
$$
The expectation on the left is the amplitude second derivative.
Gaussian integration by parts gives
$$
 \alpha E[T^2\operatorname{tr}f''(y)]
 =E[\nabla f(y)\cdot(T^2 Z-\nabla_Z T^2)] .
$$
Here $T^2$ is locally Lipschitz with gradient of sup norm at most
$2T$ almost everywhere. This proves (H) by a union bound on
normal tails. For a drift diagonal entry use the one-dimensional
endpoint with integration by parts without the weight, giving
a uniform constant. The estimates pass to the finite maxima
and then to a dense sequence of times, by differentiating the
Gaussian densities and dominated convergence.

Now set $\alpha_{in}=a_i$. Each mixed derivative in the separate
parameters is bounded by the geometric mean of the diagonal
bounds, by positive semidefiniteness. Their square roots are
summable over levels. The first derivatives are summably bounded
as well, by $d_n E T$ for an amplitude and one for a drift.
Thus the sums of derivatives arising from the chain rule have
uniformly small tails. For any fixed finite list of levels their
terms converge locally uniformly as $N$ grows. Indeed move the
derivatives to the Gaussian densities of just that list. Adding
higher levels changes the maximum by at most the sum of their
absolute suprema, independent of the differentiated coordinates,
with mean bounded by the corresponding tail of
$C\sum_n d_n\sqrt{1+n}$. The density derivatives have uniformly
bounded $L^1$ norms on the box for that fixed list. This also
gives continuity in $H$ since the maximum is one-Lipschitz in
its uniform norm. The maxima themselves converge in mean by the
same tail bound. Uniform convergence through two derivatives
proves the lemma.

### Proof of the expansion

**Separating the moving cuts.** In floor units work on
$[0,k+1+w]$ with signal $tx$. It suffices to require $k+1$ bins.
By convexity any smaller count has a fixed positive gap in
unscaled width cost from the equal $(k+1)$-partition. The
cross term and noise in the score are bounded in absolute
value by $C_k(tP+P^2)$ with $P$ the path supremum, since all
widths are at least one. A smaller count can win only with
probability exponentially small in $t^2$ by the Brownian
maximum bound. Cauchy–Schwarz and the logarithmic hypothesis
make its contribution $o(w)$.

Use cuts $i+wu_i$. On $[i,i+w]$ write Brownian increments
from the left end as $\epsilon V_i(s)$ at relative time $s$.
These paths are independent of the noise increments in the
$k+1$ intervening gaps. Represent those increments by
$\widetilde G_j$, equal to independent standard normals $G_j$
at either end and $\sqrt{1-w}\,G_j$ in the interior. With missing
paths identically zero, put
$$
 C_j(u)=V_{j-1}(1)-V_{j-1}(u_{j-1})+V_j(u_j).
$$
The noise and width of bin $j$ are
$\widetilde G_j+\epsilon C_j(u)$ and $1+w p_j$.

**Varying the weight on noise.** Divide the fitting score by
$2t\epsilon$ and drop terms common to all cuts. Give
$Y_w(u)=(N(u)-\sum_j\widetilde G_j^2)/(2\epsilon)$ a variable
coefficient $\theta$, equal to $\eta$ in the actual fit. The
resulting score is
$$
 -\sum_i V_i(u_i)+\epsilon\sum_i\widetilde S_i u_i
 +H_w^*(u)+\epsilon^2 R(u)+\theta Y_w(u),
$$
$$
 \begin{aligned}
 \widetilde S_i&=(\widetilde G_i+\widetilde G_{i+1})/2,\\
 R(u)&=\tfrac12\sum_j(u_{j-1}+u_j) C_j(u),\\
 H_w^*(u)&=-\tfrac{t\epsilon^3}8\sum_j p_j^2
            -\tfrac{t\epsilon^5}{24}\sum_j p_j^3 .
 \end{aligned}
$$
Indeed the cross term uses midpoints
$j-1/2+w(u_{j-1}+u_j)/2$, whose constant parts yield
$-\sum_i V_i(u_i)$ up to a common term. Expand the cubes of
the widths for $H_w^*$.

Put $S_i=(G_i+G_{i+1})/2$, $Z_i=G_i-G_{i+1}$ and
$P_0=1+\sum_i\|V_i\|_\infty+\sum_j|G_j|$. Uniformly in $u$,
$$
 \begin{aligned}
 Y_w(u)&=\sum_i[G_{i+1}V_i(1)+Z_i V_i(u_i)]
            +\epsilon Q(u)+O_k(\epsilon^2P_0^2),\\
 Q(u)&=\tfrac12\sum_j(C_j(u)^2-p_j G_j^2).
 \end{aligned}
$$
This follows directly by expanding the squared noise increments
divided by the widths.

**Second order terms.** Write $J(\theta)$ for the expected
maximum of the variable score and $h=\epsilon+\eta$. For
$|\theta|\le C h$,
$$
 \begin{aligned}
 J(\theta)={}&E_G M(\mathbf1-\theta Z,\epsilon S,H_w^*)\\
 &+\epsilon^2 E R(u^*)+\epsilon\theta E Q(u^*)+o(h^2),
 \end{aligned}
$$
where $u^*$ is the minimiser in the statement.
The expression for $M$ defines it also for negative scales. Here $W_i=-V_i$
in the lemma, and the constant $\theta\sum G_{i+1}V_i(1)$ has
zero mean. Replacing $\widetilde S$ by $S$ costs $O_k(\epsilon^3)$
in mean. To justify evaluating $R,Q$ at $u^*$, test the score
with and without these terms at each other's maxima. Along any
sequence in the stated range both maximisers converge almost
surely to $u^*$ by uniform convergence and uniqueness, and the
errors after division by $h^2$ are dominated by $C'P_0^2$.
For uniqueness, condition on all but one terminal value,
retaining its bridge. The minimum as a function of this value
is concave, with the chosen time as derivative wherever it
exists. The independent normal avoids the countable exceptional
set. Repeat for every coordinate.

Evaluate derivatives of $M$ at $(\mathbf1,0,H_c)$ and put
$$
 K_{ij}=E[Z_i S_j]
   =(\mathbf1_{\{i=j+1\}}-\mathbf1_{\{i+1=j\}})/2,
 \quad
 A= E Q(u^*)-\sum_{i,j}K_{ij} M_{a_i b_j},
 \quad B=\operatorname{tr}(\Lambda M_{aa}).
$$
Taylor expansion now gives
$$
 J(\theta)-J(0)=\epsilon\theta A+\tfrac12\theta^2 B+o(h^2).
$$
Indeed the linear terms at $H_w^*$ average to zero, and the
Hessians converge by the lemma. For integration, restrict first
to $1/2\le1-\theta Z_i\le3/2$ and $|\epsilon S_i|\le1$ for
every row. There the Taylor remainder divided by $h^2$ is
bounded by a constant times $\sum_j G_j^2$ and tends to zero.
Outside, the expected maximum grows at most linearly in the
parameters, so Gaussian tails suffice.

At the empirical winner $U$ of count $k+1$, $E Y_w(U)$ is a
subgradient of the convex function $J$ at $\eta$. Use the two
secants with steps $\pm\delta h$ for fixed $\delta>0$, then let
$\delta\downarrow0$. Thus
$$
 E Y_w(U)=\epsilon A+\eta B+o(h),\qquad
 E(N-m)=(2A-k+1)w+2B\epsilon\eta+o(\epsilon h)
$$
using $E\sum\widetilde G_j^2=k+1-(k-1)w$.

**The coefficients.** By uniqueness, the scale derivative
at $\mathbf1$ is the mean of $W_i$ at the chosen time. For the
mixed derivative, absorb the drift in row $j$ into that path.
Its law is tilted by $\exp(b_j W_j(1)-b_j^2/2)$, and the original
value in the derivative loses $b_j u_j$ if $i=j$. Differentiating
under the integral using Gaussian tails gives
$$
 M_{a_i b_j}=E[L_i V_j(1)]-\mathbf1_{\{i=j\}}E u_i^*.
$$
Consequently $2\sum_{ij}K_{ij}M_{a_i b_j}$ is the mean of
$\sum_i(L_{i+1}R_i-L_iR_{i+1})$.
Also $2E Q(u^*)=E\sum_j(R_{j-1}+L_j)^2-1$ by independence
of the cores. Substitution and $E[V_i(1)V_{i+1}(1)]=0$
give $2A-k+1=A_k(c)$.

The covariance $\Lambda$ of $Z$ is positive definite, and the
scale Hessian is positive semidefinite by convexity. For $k\ge2$
strictness holds for every continuous $H=H_c$, by varying the
first scale alone.

Use disjoint triangular pulses of heights $K,2K$ at $0.1,0.5$
in the first row and $2K,K$ at $0.3,0.7$ in the second.
Start in a uniform ball of radius one about these paths, using
zero paths in all other rows. This has positive probability.
Translate the first path by $r$ times a continuous piecewise
linear function valued in $[0,1]$, equal to one throughout
its late support and zero at zero and on its early support.
Allow $|r|\le 2k+2\|H\|_\infty+2$. Choose $K$ sufficiently
large in terms of this bound. Then every maximum with
$|a_1-1|\le 0.01$, all other amplitudes one and no drift,
uses both early supports or both late supports. Indeed each
of these classes can earn $3K$ on the template at unit
amplitude. Other feasible lists earn at most $2K$, since
the inverted pair is forbidden. In each class at unit
amplitude the first row value at any maximiser is within
$K/4$ of its template peak, by the same bounded error comparison.

Before translation the two class maxima at unit amplitude
differ by at most $2k+2\|H\|_\infty$. Translation adds $r$
to the late value alone. Hence for small $s>0$ the class
maxima differ by less than $sK/4$ on an interval of translations
of length $sK/2$. Integrating over translations shows that this
event with the stated peak bounds has Wiener probability at
least a constant times $s$. Indeed on the bounded translated
paths the densities are uniformly bounded above by the
Cameron–Martin formula, since the translating function has
piecewise constant derivative. Test the late optimiser at
$a_1=1+s$ and the early optimiser at $a_1=1-s$. Their slopes
differ by at least $K/2$, so the second difference is at least
$sK/4$ on this event and nonnegative everywhere. Divide its
expectation by $s^2$ and let $s$ decrease to zero.

### A statistical sign test for the ordered minima

**Simulation.** For $k=16,c=0$ write
$$
 X=\tfrac12\left(\sum D_i^2-\sum D_iD_{i+1}-k\right)
$$
for the random variable in the large-floor limit. The one-sided
99% upper confidence bound is $E X<-0.083809$. This is evidence
that even a deterministic interval with continuous cuts and price
zero can have negative mean excess when the floor is large.
The target uses continuous Brownian minima under
the ordering constraint. A finite cell calculation gives an
upper bound on each draw, so there is no need to estimate the
sign of a mesh error. The result is conditional on independent uniform
input words and the numerical
assumptions below. It concerns a deterministic interval containing
seventeen almost equal bins at large floors. The sign in the
long-interval stationary problem remains open. An independent
AI agent checked the bounds and recomputed the product from
the saved scores. No human has read this.

**A pathwise upper bound.** In each row divide $[0,1]$ into
4096 cells. Generate the minimum and its location in each cell
along with the increment. Use a scale $S=10^6$ for values.
In row $i$, cell $j$, let $m_{ij}$ be an integer lower bound
on the scaled minimum, with $m_{ij}+3$ an upper bound. Let $T_i$
be an integer upper bound on $S V_i(1)$ with error at most three.
Write $d_{ij}=2m_{ij}-T_i$.

Minimise $\sum_i m_{i,j_i}$ over weakly increasing cell indices
to get $F$. Repeat, allowing consecutive indices to agree only
if their actual minimum times are certified in increasing order.
Call this minimum $P$. Both use prefix minima. The second also
keeps costs ending at each particular cell to test a shared index.
A path with strictly increasing indices always exists. Thus
$$
 F\le S\sum_i L_i\le P+3k.
$$
Put $H=P+5k$ and $g=H-F$. Keep cells lying on some weakly
increasing list with sum at most $H$, using a forward and a
backward minimum. In particular all cells containing the true
optimal times on a common list are retained.

On such an optimal list abbreviate $d_i=d_{i,j_i}$ and write
$S D_i=d_i+2e_i$. Then $e_i\ge0$ and
$\sum_i e_i\le H-\sum_i m_{i,j_i}\le g$. Indeed each $e_i$
is the excess of $S L_i$ over the cell lower bound plus half
the terminal error. Use zero just outside the list and take
$$
 \alpha=2g+\max\{0,\max_i(2d_i^{\rm hi}-d_{i-1}^{\rm lo}
                                        -d_{i+1}^{\rm lo})\},
$$
where $\rm hi,lo$ are over the retained cells of each row.
Expanding $X$ and using $\sum e_i^2\le g\sum e_i$ gives
$$
 2S^2 X\le\max_{j_1\le\cdots\le j_k}
 \left[\sum_i d_i^2-\sum_i d_i d_{i+1}-kS^2
       +2\alpha\left(H-\sum_i m_{i,j_i}\right)\right]=2S^2 U .
$$
The maximum is over retained cells. A final dynamic program
uses the previous cell for the neighbouring product. The
[program](../sim/homogeneous/strip-test.cpp) prints this integer.

**The test.** For $M_i=\max_{0\le s\le1}|2V_i(s)-V_i(1)|$,
$$
 X\le\sum_i M_i^2-k/2,\qquad E e^{X/4}\le e^{-2} 2^{40}.
$$
Indeed each one-sided maximum has square distributed as
$\chi^2_3$ by the same reflection density as for $k=1$.
Sum the two exponential moments, then multiply over the
independent rows. Consequently
$$
 E(X-152)_+\le4\cdot2^{40}e^{-40}<10^{-4}.
$$
For a fixed $a\ge0$, under $E X\ge-a$ the nonnegative factor
$$
 \frac{(152-U)_+}{152+10^{-4}+a}
$$
has mean at most one. Use zero on any failure. Thus the product
on 12288 independent draws has probability at most $0.01$ of
reaching 100 by Markov's inequality. At this fixed rejection
threshold the tests are nested in $a$, so inversion gives a
one-sided 99% confidence bound. This uses no normal approximation
to the sampling distribution.

**Numerical allowance.** Compile for binary64 with
round-to-nearest, correctly rounded basic operations and square
root, without contraction or fast math. The
[cell sampler](../sim/homogeneous/knot-draw.h) is the same as
in the [one-sided test](knot-test.md#numerical-error-budget),
using only its minimum and increment. Divide its two heights
by eight to change cell width from $1/64$ to $1/4096$.
The cell time fraction has absolute error below $10^{-12}$
and each of the two heights relative error below $2\cdot10^{-13}$
by that calculation. The scaled-down heights are below $1/8$,
so 8192 such terms cost at most $2.1\cdot10^{-10}$ total error.
The guards on each computed minimum and endpoint keep absolute
values below 16, so rounding their additions costs less than
$2\cdot10^{-11}$ more. Thus even including multiplication by
$S$, the scaled values before flooring have error below one.
The floor minus one and floor plus two enclose each exact value.
The shared-cell comparison uses a margin of $10^{-9}$ in the
time fractions.

All later scores are exact signed 64-bit integers. Indeed
$|m_{ij}|<17S$, $|d_{ij}|<49S$, $|H|<257S$, $g<513S$ and
$\alpha<1223S$. The finite intermediate quantities and final
result are bounded in absolute value by
$$
 [16(2\cdot49^2+2\cdot1223\cdot17)+2\cdot1223\cdot257+16]S^2
 <1.5\cdot10^{18},
$$
well below the magnitude of the unreachable sentinels.

**Validation and replay.** We ran one validation with 12288
fresh draws and no retries after choosing the settings. The
[raw upper scores](../sim/homogeneous/strip-validation.txt)
after division by $2S^2$ average $-0.176779621$ to nine decimal
places, with ordinary standard error about $0.02957$. The
product at $a=0$ exceeds 87432. At $a=0.083809$ it exceeds
100, giving the stated confidence bound. The standard error is
descriptive only.

From the simulation directory, run
[the integer check](../sim/homogeneous/strip-e.py) with
`python3 strip-e.py strip-validation.txt`. It recomputes
the product comparisons exactly. The original run used GCC 14.2
on x86-64. To run an independent experiment, build and run
`g++ -O3 -std=c++17 -fno-fast-math -ffp-contract=off strip-test.cpp -o /tmp/strip-test`
then `/tmp/strip-test > fresh.txt` and
`python3 strip-e.py fresh.txt`.
The sampler reads the operating system’s pseudorandom stream
from `/dev/urandom`. Independence and uniformity are modelling
assumptions. Only the integer scores are archived, so the input
words of this run cannot be replayed.

### A sign change on regular meshes with step tending to zero

**Theorem (Paper).** Fix $k\ge2$. Use $n$ steps per minimum
width, $(k+1)n+1$ steps in total, price zero and step length
$h_n$ with $n h_n^{3/2}\to\gamma\in(0,\infty]$. Let all feasible
mesh partitions compete. For each $r\ge2$, take independent
standard normals $F_1,\ldots,F_r$ conditioned to sum to zero
and to have negative partial sums at all intermediate times.
Put $\xi_r=-E[F_1F_r]$ under this bridge law. Then
$$
 n E(N-m)\longrightarrow -A_k^{\rm mesh}+B_k^{\rm mesh}/\gamma,
$$
$$
 A_k^{\rm mesh}=\frac1{2\pi}\sum_{i,j\ge1,\ i+j\le k}(ij)^{-3/2},
 \qquad
 B_k^{\rm mesh}=\frac4{\sqrt{2\pi}}\sum_{r=2}^k\frac{r-\xi_r}{r^{3/2}}.
$$
Thus $\gamma=B_k^{\rm mesh}/A_k^{\rm mesh}$ separates the two signs, with the limiting
coefficient zero there. For $k=2$, $\xi_2=1/2$ gives the threshold
$3\sqrt\pi$. As $k\to\infty$ after the first limit,
$$
 \frac{B_k^{\rm mesh}}{A_k^{\rm mesh}}\sim\frac{8\sqrt{2\pi}}{\zeta(3/2)^2}\sqrt k .
$$

In particular $h_n=(\gamma/n)^{2/3}$ with fixed $\gamma>0$
lets the step tend to zero while the minimum width diverges.
An independent AI agent checked the argument. No human has read this.

**Proof.** Use the [expansion for moving cuts](#proof-of-the-expansion) with $w=1/n$,
$\epsilon=\sqrt w$, $d=n h_n$ and $t=d^{3/2}$, so
$t\epsilon\to\gamma$. Smaller counts still have an exponentially
small effect in $t^2$. The ordered parameters now belong to
$\{0,1\}$. The list with its first $j$ entries zero and the
others one puts the extra step in bin $j+1$. In particular
both width powers in the normalised score are constant.

Thus we may drop $H_w^*$ entirely, even if $t w^{3/2}$
diverges. The expansion (OM) applies on this finite set of
times with $H=0$, since its scale derivatives already exist
by changing the terminal Gaussian densities. Write $F_i=V_i(1)$
and $P_j=\sum_{i\le j} F_i$, including $P_0=0$.
The limiting cut list has $J$ initial zeros with $J$ maximising
$P_j$. Each $L_iR_i$ vanishes. For neighbouring indices the
products in the formula sum to $F_i F_{i+1}$ except across
$J$, where they vanish. The first term of (OM) thus uses
$E[F_J F_{J+1}]$, using zero outside the index range.

Let $p_l$ be the chance of positive partial sums through time
$l$, with $p_0=1$, and $a_l=E[F_1 1_{\{P_i>0,\ 1\le i\le l\}}]$.
Splitting the walk at the maximum and reversing its left portion
gives $\sum_{j=0}^l p_j p_{l-j}=1$ and
$$
 E[F_J F_{J+1}]=-\sum_{j=1}^{k-1}a_j a_{k-j}.
$$
Gaussian integration by parts in $F_1$ yields
$$
 a_l=\sum_{i=1}^l\frac{p_{l-i}}{\sqrt{2\pi}\,i^{3/2}} .
$$
Indeed each boundary $P_i=0$ contributes its normal density at
zero times $p_{l-i}$ for subsequent partial sums and $1/i$ for
strictly positive intermediate bridge values. Of the $i$ cyclic
shifts of a Gaussian bridge exactly one has this property almost
surely, by starting at its unique minimum. Equivalently, condition
on the other increments first and integrate over the half-line for
$F_1$ with the largest threshold. Substitution gives $-A_k^{\rm mesh}$.

**The scale Hessian.** Write $v$ for a fixed scale direction.
With binary times the expected maximum as a function of the
scales is $E\max_{0\le j\le k}\sum_{i\le j}a_i F_i$, after
dropping a common centred term. The second directional derivative
at $\mathbf1$ is the sum over $j<l$, $r=l-j$, of
$$
 \frac1{\sqrt{2\pi r}} E\left[
 \left(\sum_{j<i\le l} v_i F_i\right)^2
 1_{\{P_j=P_l=\max P\}}\ \middle|\ P_l-P_j=0\right].
$$
Indeed the first derivative is the mean of the slope at the
winner. For the change in this slope when scales become
$\mathbf1+sv$, split off the normal coordinate $P_l-P_j$
and set it equal to $sx$, with $s>0$. At zero no third tie
occurs almost surely. If $j,l$ share the lead there, the two
choices of $l$ in the limit are given by $x>0$ and
$x+\sum_{j<i\le l}v_i F_i>0$. Integrating the difference of
these indicators in $x$ and multiplying by the slope difference
gives its square. Other leaders contribute zero. A change
between these two indices requires $|x|\le C_v\|Z\|$ for
small $s$, where $Z$ comprises the remaining independent normal
coordinates, by absorbing the term proportional to $sx$. Thus
dominated convergence applies.

For the trace with $\Lambda$, average over a random direction
$v$ with mean zero and that covariance, independent of $F$.
The conditional second moment in the direction is twice the sum
of squared bridge increments less twice the sum of adjacent products.

Given $P_l-P_j=0$, the leader condition contributes
$p_jp_{k-l}$ for the two outer walks and $1/r$ for the
intervening negative bridge. For $r=1$ the slope difference
vanishes. For $r\ge2$ the average on that bridge is as follows.
Under the negative bridge law the first sum has mean $r-1$,
and the cyclic sum of adjacent products has mean $-1$.
Indeed cyclically invariant quantities retain their ordinary
bridge means by the unique cyclic shift property. Removing the
last-to-first product gives mean $-1+\xi_r$ for the open sum.
Thus the conditional mean square is $2(r-\xi_r)$.
Sum over $j$ using $\sum_jp_jp_{k-r-j}=1$ and then over $r$,
and multiply by two as in (OM).

Finally $0\le\xi_r\le(r-1)/2$ by the signs and the squared
increments bound. Also $\xi_r=O(\log r)$ since the maximum
squared increment is cyclically invariant and the unconditioned
bridge coordinates have variance less than one. This yields
$B_k^{\rm mesh}\sim 8\sqrt{k/(2\pi)}$ and the stated threshold asymptotic.

## Switching between unrestricted partitions

**Theorem (Paper).** On a deterministic finite mesh of $[0,L]$ with
floor $0<d\le L$ and price $\lambda\ge0$, let every feasible partition
compete. The next two calculations give the same $E(N-m)$ for the
winner. The first isolates small upward jumps at price zero. The
second integrates over a single Brownian bridge. An independent AI
agent checked the proof. No human has read this.

### Which jumps can cost noise?

Use orthonormal white noise coordinates on the elementary mesh
intervals. Thus $y=f+Z$ for independent standard normal coordinates
$Z$, with $f$ the projection of the signal $x\mapsto x$. A partition
also denotes its averaging projection $P$. Given $y$, draw $P,Q$
independently with probabilities proportional to
$\exp(\beta(\|Py\|^2-\lambda m_P)/2)$ for $\beta>0$. Denote the
joint expectation by $E_\beta$. On a bin $I$ of $Q$ of length $l$,
write $s_i$ for the interior cuts of $P$ measured from the left of
$I$, and $J_i$ for the right height of $Py$ minus the left height there.
Put
$$
 K_{ij}=\min(s_i,s_j)-s_i s_j/l,\qquad
 H_I=l(\overline{Py}_I-\bar y_I)^2+
       J^\top KJ-l\sum_i K_{ii}J_i.
$$
Then
$$
 E_\beta(\|PZ\|^2-m_P)=\frac{\beta}{2}E_\beta\sum_{I\in Q}H_I.
 \tag{S}
$$
Indeed Gaussian integration by parts on $PZ$ times the probability
of $P$ gives the trace $m_P$ and a term
$\beta E_\beta\langle PZ,(P-Q)y\rangle$. Interchange $P,Q$ and
average. The result is $\beta/2$ times the expectation of
$$
 \|(P-Q)y\|^2-\langle (P-Q)f,(P-Q)y\rangle .
$$
The square gives the first two terms in $H_I$, by separating the
mean and the centred steps on each $I$. In the second inner product,
symmetry gives $2E_\beta\langle f-Qf,Py\rangle$. Integrating the
line minus its mean against the step at $s_i$ gives $s_i(l-s_i)/2$,
which proves (S). As $\beta\to\infty$ the left side tends to the
desired excess by domination. Distinct projections tie on null
quadrics.

At price zero on a regular mesh with $d$ a multiple of its step,
retain just partitions with all widths in $[d,2d)$. Every width at
least $2d$ can be split, almost surely strictly profitably, so the
limiting winner is unchanged. Apply (S) on this reduced menu. Now
there are at most two jumps inside $I$ and
$$
 H_I\ \ge\ l(\overline{Py}_I-\bar y_I)^2
         -\sum_i K_{ii}(J_i)_+(l-J_i)_+ .
 \tag{J}
$$
Indeed in the two-jump case the three successive gaps $a,b,c$ satisfy
$b\ge d>a+c$, so $2K_{12}\le\min(K_{11},K_{22})$. Equal signs cause
no difficulty. For opposite signs label the positive jump $u$
and the negative one $-v$. If $u\le l$, the term $lK_{22}v$
pays for the cross term $-2K_{12}uv$. If $u>l$, apply positive
semidefiniteness to $(u-l,-v)$ and use the same comparison on
the remaining terms. Thus only upward jumps smaller than the length
of the opposing bin can give a negative contribution in (S).
A small probability of such jumps alone would not control the
factor $\beta$.

### Integrating one cut at a time

Write $Y(t)=W(t)+t^2/2$. Let $U(t)$ interpolate **the noise** $W$
linearly between the winning knots. For a possible interior cut $s$,
freeze all other mesh ordinates. The best score avoiding $s$ is a
constant $C_s$, attained by a partition $Q_s$ determined by those
other ordinates. Let $b_s$ be the interpolation of $W$ at
$s$ using $Q_s$. Write $F_s(z)$ for the best score through $s$ when
$W(s)=z$. It is the maximum of finitely many strictly convex
quadratics with positive leading coefficients. If $s$ is infeasible
omit it throughout. Let $[a_s,c_s]=\{z:F_s(z)\le C_s\}$, possibly
empty. Write $p_s$ for the conditional Gaussian density of $W(s)$.
Then the signed contribution at $s$ gives
$$
 E(N-m)=
 \sum_s E\big[(c_s-b_s)p_s(c_s)-(a_s-b_s)p_s(a_s)\big].
 \tag{B}
$$
Take zero for an empty or singleton interval.

To prove this, write $w$ for the vector of cumulative noise ordinates
excluding zero but including $L$, with covariance $\Sigma$. For a
fixed partition its interpolated vector is the conjugate of the
projection by the invertible map from standardised increments to
ordinates. Thus $N=U^\top\Sigma^{-1}w$. Its ordinary divergence
$\sum_s\partial_s U(s)$ is the count, since an included ordinate
has derivative one and an omitted one has derivative zero. This also
holds off the ties for the selected partition. In coordinate $s$ the
function $U(s)$ is $z$ outside the interval and $b_s$ inside.
Integrating against minus the derivative of the Gaussian density
adds the two jumps displayed in (B). The terminal coordinate is
always included and gives no jump. This proof uses the full menu
at any price.

### A bridge with all competitors present

Choose a deterministic open interval $D$ of length at most $d$.
Apply (B) with its two endpoints added to the observation mesh,
keeping the set of candidate cuts unchanged. Then condition on the
exterior path including both endpoints. Adding observations can
change the conditional densities in (B) but preserves its expectation.
Write $S$ for the interior candidate sites in $D$. Each partition
uses at most one. Compute the best score $C$ avoiding all of $S$ and
its interpolant $b_0(s)$. For $s\in S$, every $F_s$ is exterior
measurable as a function of $z$. In fact, with $y=z+s^2/2$, it is
$$
 \max_{u\le s-d}\left[A(u)+\frac{(y-Y(u))^2}{s-u}-\lambda\right]
 +\max_{v\ge s+d}\left[B(v)+\frac{(Y(v)-y)^2}{v-s}-\lambda\right],
$$
where $A,B$ are the best prefix and suffix scores at feasible mesh
endpoints. Write $b_t(s;y')$ for the interpolant at $s$ of the best
partition through $t\ne s$ with $W(t)=y'$. It uses no other value in
$D$. Define $I_j(q)=\{z:F_j(z)\le q\}$. For fixed ordinates at
sites $T\subseteq S$, put
$$
 D_T(q;z_T)=p_T(z_T)\,
 P\{W(j)\in I_j(q)\ \text{for all }j\in S\setminus T
        \mid W|_{D^c}, W|_T=z_T\},
$$
where $p_T$ is the Gaussian marginal density given the exterior.
The probability factors over independent bridges between consecutive
pinned points, including both ends of $D$. It is a sequence
of one-dimensional Gaussian transition integrals with interval
restrictions, divided by the unrestricted endpoint transition densities.

For each $s$, sum with sign $-$ at the lower endpoint $z$ of $I_s(q)$
and $+$ at its upper endpoint. Denote this operation by $\Delta_s(q)$
and give empty intervals zero. The conditional contribution to (B) is
$$
 \begin{aligned}
 &\Delta_s(C)\big[(z-b_0(s))D_{\{s\}}(C;z)\big]\\
 &+\sum_{t\in S\setminus\{s\}}
 \int_{\{y':F_t(y')>C\}}
 \Delta_s(F_t(y'))\big[(z-b_t(s;y'))D_{\{s,t\}}(F_t(y');z,y')\big]\,dy'.
 \end{aligned} \tag{D}
$$
Indeed the best alternative avoiding $s$ either uses no site in $D$
or uses exactly one other site $t$. In the first case its score is
$C$, in the second $F_t(y')$. All remaining scores must lie below
that level. Multiplying the conditional density in (B) by the density
of the other ordinates gives the joint density at this boundary.
Two distinct partitions avoiding $s$ have score difference a nonzero
polynomial in the other ordinates alone. Its zero set is null by
disintegration for almost every exterior, independently of the root
substituted at $s$. In particular ties between paths through $t$
affect only a null set of $y'$. Ties through $s$ at the root do not
matter since all these paths interpolate $s$ by $z$. The integrals
are absolutely convergent since for the fixed mesh the roots
grow at most linearly in the other ordinates, and conditional normal
densities are bounded. Summing (D) over $S$ gives the cell's contribution
to Gaussian integration by parts. It need not equal the conditional
expectation of the realised excess given that exterior.

For fixed $L,d,\lambda$ these formulas recover the unrestricted
expected excess by first taking the exact mesh winner, then sending
the mesh size to zero. Include the forced regular partition when
$L/d$ is an integer. Indeed every other optimal partition has
[strict slack](noise-response.md#which-bins-can-attain-the-floor)
and can be approximated on the mesh. The fitted step function is
almost surely unique. To see this, vary the white noise along an
indicator of a rational subinterval, conditioning on its orthogonal
complement. The optimal score is finite convex in that Gaussian
coordinate by maximisation over heights and cuts. At differentiability
all winning heights have the same integral over the subinterval.
Use countably many intervals. Adjacent winning heights differ almost
surely by the strict-slack proof, or by the continuous Gaussian laws
on the forced grid. Thus the partition is unique. Compactness gives
convergence of cut locations and eventual agreement of counts.
The squared path supremum and the fixed floor give an integrable
bound on $N$ independent of the mesh. This passage applies to the
total expectation, with no claim about individual boundary densities.

### Why averaging over a whole cell is still insufficient

**Theorem (Paper).** Consider zero price on $L=2d+r$ with $0<r<d$.
Every optimum almost surely has one cut $s\in[d,d+r]$. For each
fixed $d>0$, as $r\downarrow0$,
$$
 \frac{E(N-2)}{\sqrt r}\ \longrightarrow\
 \frac{4}{\pi\sqrt{d/2}}\,e^{-d^3/4}>0. \tag{E}
$$
But take $d=6^{1/3}$ and condition on the exterior of the centred
cell of length $d$. For all sufficiently small $r$ the sum of (D)
over the whole cell, in the limit of fine meshes, is **negative**
on an open set of exterior endpoint data of positive probability.
Even adding the full width cost $B+2-r_*L$ in conditional mean
does not restore the sign. An independent AI agent checked the
proof. No human has read this.

**Proof.** Write $Z(t)=W(t)-tW(L)/L$ in this calculation, and
$K(t,s)=\min(t,s)-ts/L$, $k_s=K(s,s)$. Parameterise $s=d+ru$,
$0\le u\le1$. The optimal split maximises
$$
 (Z(s)-Lk_s/2)^2/k_s,\qquad N=W(L)^2/L+Z(s)^2/k_s .
$$
A split strictly improves on the unsplit score almost surely, even
if just $s=d$ is offered. Set $A=(Z(d)+Z(d+r))/2$ and
$D=Z(d+r)-Z(d)$, now using $D$ for a difference. Then
$$
 Z(d+ru)=A+(u-1/2)D+\sqrt r\,B_0(u)
$$
where $A,D$ and the standard bridge $B_0$ are independent.
The unconditional means are zero, with variances
$a=d/2$, $b=2dr/(2d+r)$ for $A,D$. Given equal values $m_0$
of $Z$ at the two cell endpoints, the means are $m_0,0$ with
variances $v=(d-r)/4$, $w=r(1-r/d)$. These identities follow
by taking the sum and difference of the two ordinates at $d,d+r$
in the bridge covariances on lengths $L$ and $d$.

First use finitely many candidate cuts including $d,d+r$. The sum
of the conditional contributions (D) equals
$$
 \mathcal T_r=E\left[\frac{Z(s)}{k_s}
 \left(\frac a v(A-m_0)+(u-1/2)\frac b w D+\sqrt r B_0(u)\right)
 \right]-1 , \tag{F}
$$
with expectation under this bridge law and $s$ the winning cut.
Indeed the noise interpolant with its global linear part removed
is $K(\cdot,s)Z(s)/k_s$. Its ordinary divergence on the vector of
candidate ordinates is one, since only the chosen coordinate has
derivative one. Integrate against the negative gradient of the
conditional Gaussian density, then subtract this ordinary divergence
to leave exactly the jumps in (B). The inner product with the negative
log-density gradient multiplies the centred vector by the conditional
inverse covariance and then the unconditional covariance $K$.
Both covariances factor as $T\operatorname{diag}(a,b,C)T^\top$,
with $v,w$ replacing $a,b$ in the conditional case. Here $T$ is
the same invertible reconstruction from the two endpoint modes and
the interior bridge ordinates, with $C$ the latter's covariance.
The product therefore multiplies the three parts by $a/v,b/w,1$.
The removed global linear part integrates to zero.

For unequal cell endpoints replace $m_0$ by their mean and centre
$D$ in the parentheses at $r/d$ times their difference. The
conditional law on the candidate interval is equivalent to the
unconditional one, since only the two Gaussian endpoint modes change.
Thus [uniqueness of the split](knot-two.md#continuous-cut-locations)
and domination by a constant times $1+\sup |Z|^2$ for fixed parameters
give (F) also in the limit of dense candidate sets. For fixed $r$
this expression is continuous in the cell endpoints by Gaussian
domination in $(A,D)$ on compact parameter sets, keeping the rule
for choosing $s$ fixed in these variables.

Couple $A=m_0+\sqrt v\,G$, $D=\sqrt w\,H$ with independent standard
normals, also independent of the bridge. Put
$$
 v_0=d/4,\quad A_0=m_0+\sqrt{v_0}\,G,\quad
 T(u)=(u-1/2)H+B_0(u),\quad c=d^2/2.
$$
Since $k_s=a+r/4-r^2(u-1/2)^2/L$, subtracting
$(A-La/2)^2/a$ from the split objective and dividing by $\sqrt r$
gives almost surely uniform convergence to $2(A_0-c)T(u)/a$.
Thus the selected $T(u)$ tends to its maximum for $A_0>c$ and
its minimum for $A_0<c$. The process $T$ has the law of
$W(u)-W(1)/2$ on the unit interval, so these extrema have means
$\pm\sqrt{2/\pi}$ by reflection. Subtract
$E[A(A-m_0)/v]=1$ in (F) before dividing by $\sqrt r$.
The remaining integrand is bounded for small $r$ by a constant times
$1+G^2+H^2+\|B_0\|_\infty^2$. Expanding the product and taking
expectations gives, with $z=(c-m_0)/\sqrt{v_0}$,
$$
 \lim_{r\downarrow0}\frac{\mathcal T_r}{\sqrt r}
 =\frac{\sqrt{2/\pi}}a E[(A_0+2(A_0-m_0))\operatorname{sgn}(A_0-c)]
 =\frac{\sqrt{2/\pi}}a
 \left[m_0(1-2\Phi(z))+6\sqrt{v_0}\,\varphi(z)\right].
$$
Choose $d=6^{1/3}$ and $m_0=c/3$. Then $z=2\sqrt6/3$ and
$m_0/\sqrt{v_0}=z/2$. By the upper Mills bound the bracket divided
by $\sqrt{v_0}$ is at most $-z/2+7\varphi(z)<0$, since
$e^{4/3}>3.6$ and $1/\sqrt{2\pi}<0.4$. Also
$B+2-r_*L\le r^2(3d+r)/12$ by the width identity. Continuity and
the positive joint endpoint density give the claimed open set.

Finally leave the common level random. Without conditioning, use
$m_0=0$, $v=a$, $w=b$ in (F). The expression is exactly $E(N-2)$,
and the same expansion gives
$\sqrt{2/\pi}\,E[2A_0\operatorname{sgn}(A_0-c)]/a$
with $A_0\sim N(0,a)$, proving (E). The leading term in the
average of (F) is unchanged even if the difference of the cell
endpoints is held fixed. Indeed $A$ is independent of this
difference by reflection symmetry, so its variance remains $a$.
Averaging the common mode term in (F) conditional on $A$ gives
$A$ by Gaussian regression. The mean shift of $D$ is $O(r)$
for a fixed difference and $b/w\to1$. This identifies precisely
what fails when conditioning on the entire exterior in this example.

### Which switches can lose noise after two integrations?

**Proposition (Paper).** On a finite mesh let every partition
respecting the floor compete, at any price $\lambda\ge0$. At
price zero discard strictly refinable partitions. Call a switch *simple* if
it replaces one interior cut with one other cut and keeps the rest.
In the second integration by parts below, every simple interface
has zero interior contribution to $E(N-m)$, and every corner
incident only to simple interfaces has nonnegative contribution
after the incident terms are added. Thus negative contributions
require an interface changing the count, one changing several
cuts, or a corner incident to such an interface. At most four
fits meet at a generic corner, including corners with arbitrary
switches. An example below shows why this qualification
on the corners is needed, even with only upward jumps and
strictly feasible winning cuts.

Here a corner means a stratum of codimension two in the data
space. All claims disregard sets null for the surface measures
in question. The result localises possible negative terms.
The total sign still depends on the other interfaces and corners.
An independent AI agent checked the argument and the example.
No human has read this.

#### The second integration

Use the [finite white noise coordinates](#which-jumps-can-cost-noise)
$y=f+Z$ and write $\phi=\phi(y-f)$ for their Gaussian density.
On an interface of winning projections $P,Q$ set
$$
 D=P-Q,\quad \tau=\|Dy\|,\quad n=Dy/\tau,\quad
 H=I-nn^\top,\quad r=n^\top D n,\quad \Delta=\operatorname{tr}D .
$$
The full excess $E(N-m)$ equals the following two sums.

* Integrate over each interface once, using surface measure,
$$
 \left[\frac{\|HDH\|_{\rm F}^2+r^2+r(\lambda-1)\Delta}{\tau}
           -r\langle f,n\rangle\right]\phi .
 \tag{I}
$$
* At each corner integrate the sum over all incident interface
  sides of
$$
 (Dn)\cdot t\,\phi ,
 \tag{C}
$$
  where $t$ is the unit conormal pointing into that side and
  tangent to it.

Indeed the region for $P$ has integrand
$-\operatorname{div}(PZ\phi)$. The outward unit normal towards $Q$
is $-n$, giving the joint flux $(Dn)\cdot Z\,\phi$.
Its normal part is $r(\lambda\Delta/\tau-\langle f,n\rangle)\phi$
since $y^\top D y=\lambda\Delta$. Integrate the tangential part by parts on this
interface. The tangential divergence of $Dn-rn$ is
$[\|HDH\|_{\rm F}^2-r(\Delta-r)]/\tau$, since
the derivative of $n$ is $HD/\tau$. This gives (I) and (C).

Here are details justifying these steps. Partition subspaces
are spanned by the constant and the jumps at their internal cuts.
Consequently their intersection and sum correspond to intersection
and union of cut sets, even for an infeasible union.
The rank of $D$ equals the size of their symmetric difference,
since $\ker D$ is the orthogonal direct sum of their intersection
and the orthogonal complement of their sum. Refinability can be
tested by a single additional cut. At price zero strict refinement
improves the score almost surely
by the squared contrast in the new direction, so only maximal
cut sets are needed there.

Use a finite smooth semialgebraic stratification of the quadratic
comparisons, refining by $Dy=0$ and any linear factors of the
ties. All fitted vectors lie on the sphere with centre $y/2$ and
radius $\|y\|/2$ by orthogonal projection.
Three distinct ones give two independent gradients of score
differences, since they are noncollinear. Coinciding fits at zero price
require $Dy=0$, of codimension at least two. At positive price
distinct winning partitions cannot give coinciding fits, since
the common fit also uses only the intersection of their cuts.
Thus generic interfaces involve just two distinct fits.
If $\lambda\Delta\ne0$, the second integration has $\tau$ bounded
away from zero for each tie. Otherwise we integrate on the smooth
cone $y^\top Dy=0$, $Dy\ne0$. When the rank $k\ge3$,
$1/\tau$ is locally integrable there. On the range of $D$ the
section by the unit sphere is smooth and compact, $\tau$ is
comparable to the radial variable $s$, and the surface element
has factor $s^{k-2}\,ds$. Cutting away $s<\epsilon$ adds vanishing
flux since $Dn$ is bounded. Rank two is handled by splitting the
two flat ties at their common axis as below. These divergence
calculations can be made on bounded pieces and then extended by
Gaussian domination. In bounded smooth charts the lower-dimensional
strata can be deleted with vanishing artificial boundary measure
by covering sets of zero boundary-dimensional Hausdorff measure
with balls of arbitrarily small total boundary area.
The strata of boundary dimension themselves give the indicated
incident sides.

For a simple switch the two projections have a common part
and one extra unit direction each, say $v,w$. The two nonzero
eigenvalues of $D$ are $\pm\sigma$,
$\sigma=\sqrt{1-\langle v,w\rangle^2}$. On a tie plane,
$n$ is constant on each side of the axis where both contrasts
vanish. Also $Dn$ is tangential there, since $D^3=\sigma^2D$.
Here $HDH=0$ because $n$ is locally constant on the plane.
This proves the zero contribution in (I).

#### Corners in the unrestricted menu

A generic coincidence at a zero-price corner is between two projections
exchanging a single cut, by the rank formula. No third maximal
projection can tie generically there. Indeed its quadratic form
would have to agree on $\ker D$ with that of $P$, so its range
would contain the common subspace and lie in the sum. The only
maximal possibilities between these cut sets are $P,Q$, since
their union is infeasible. At the axis of their two tie planes,
$Dn$ on each of the four sides is $\sigma$ times the unit
vector pointing away from the axis in that plane. This gives a
positive sum in (C).

In all other cases with three or more distinct tied fits, the
fits lie in an affine plane by the gradient condition, hence on a
circle. The incident interfaces join consecutive vertices around
the circle. Indeed the first variations of the scores are the
linear functionals with these fitted vectors as coefficients,
up to a common factor two. In the two-dimensional normal plane
each consecutive pair wins along the interior of its normal ray
to first order, with the other functionals strictly smaller.
The implicit function theorem continues each ray locally. No
nonconsecutive pair is exposed in that plane.

**At most four fits meet at a generic corner, even allowing arbitrary
switches and prices.** To prove this, suppose that there are at
least five vertices. At each cut the jump is a linear functional
of the fitted vector and thus vanishes at at most two vertices
unless identically zero on the circle. Every pair of nonzero jump
locations must then occur together in some fit. At zero price
their union is therefore feasible since the only constraints are
pairwise separations. Projecting on that union must give all
the distinct fits at once. Indeed each fit is also the projection
on its nonzero jump set, and equality under refinement forces
identical projections of these data.

At positive price every winning cut has nonzero jump. The
partition $A$ with the entire union of cuts must itself win.
Each pair of consecutive endpoints in the union occurs in a
winning list and forms a bin there, and every winning prefix is
optimal up to its endpoint. Thus each such bin earns exactly
the difference of the optimal prefix scores, and the scores
telescope. Likewise any bin in a winning partition can replace
the corresponding block of $A$, and any collection of such
replacements with disjoint interiors can be made together.

Call a single replacement of at least two bins by one a skip.
Every fit other than $A$ is a collection of skips. Each internal
cut of $A$ goes missing in at most two fits. Also, at most one
vertex can be a strict coarsening of another vertex different
from $A$. Indeed nested projections give a right angle at the
middle fit of any strict three-term chain starting at $A$, so
the coarsest fit must be diametrically opposite the fit on $A$.

If two skips have disjoint interiors, their joint replacement
is such a coarsening. Any fifth vertex must then be a single
skip. It cannot omit a cut already omitted by either skip,
since each such cut is absent also in their joint replacement.
Thus this new skip overlaps each of the first two in at most
one bin of $A$. Its change in fitted vector must lie in the
span of the first two changes as the fits lie in a plane.
But those changes have disjoint supports and each has integral
zero on its block. Neither can be supported on a single bin
of $A$, proving impossibility.

Otherwise the skip interiors pairwise intersect and so contain
a common open bin of $A$. Every skip omits at least one of its
two endpoints and each endpoint is omitted at most twice.
Having at least four skips thus requires exactly two ending at
the right endpoint and two starting at the left, with none
omitting both. Each pair is nested, producing two distinct
coarsest fits of strict three-term chains. This contradiction
proves the four-vertex bound.

#### Corners with only simple switches

Suppose every incident switch is simple, so all active cut sets
have equal sizes. Two active sets differing by one exchange must
exchange inside a single interval of their common partition.
Indeed cuts in separate intervals could be added together and
their gains add. At zero price this contradicts maximality.
At positive price optimality against the intersection and union
forces each individual unpriced gain to equal $\lambda$. This
extra condition cannot hold generically at such a corner.
The adjacent simple ties are homogeneous linear equalities after
fixing the signs of their contrasts. Two independent ones define
the codimension-two space containing the stratum, and every
further equality must hold identically on that space to retain
this dimension. In particular a homogeneous quadratic gain cannot
be identically a positive constant there.

Three pairwise single exchanges must share a common set with a
single extra cut each. The only other combinatorial possibility
is three different single omissions from their union. This would
make the union feasible by pairwise separation, and again some
two omitted cuts would be nonadjacent. Thus the projections on a
triangle have a common part plus one extra direction each.
Choose the signs of the unit directions $v_i$ to give equal
positive contrasts. On the edge between $i,j$ we have
$Dn=\|v_i-v_j\|(v_i+v_j)/2$. The inward conormals are the outward
edge normals of the triangle of the $v_i$ in its plane, so their
sum in (C) before the density factor equals twice the triangle
area by the [one-direction calculation](knot-two.md#a-gaussian-identity-for-choosing-one-direction).

For four vertices, opposite cut sets cannot differ by a single
exchange. Otherwise the preceding three-set argument on the two
triangles with this diagonal gives a common part with just one
extra cut per vertex. Each extra jump would then vanish at three
vertices, impossible since the two fits on each incident edge
are distinct. Thus opposite sets differ by two exchanges. Removing
the common part, the four sets consist of one of $p,r$ together
with one of $q,s$, in all four combinations. To see this write
the first and third sets as the common part plus disjoint pairs.
Each intermediate set must take one from each pair, and the
two intermediate choices must be disjoint.

If the two exchanges lie in separate intervals of the common
partition, they give independent choices in orthogonal spaces.
Opposite sides then have the same $Dn$ and opposite inward
conormals, so (C) sums to zero.

It remains to rule out both exchanges in one interval, translated
to $[0,T]$. Neither $q$ nor $s$ can lie between $p$ and $r$, since
then one of the exchanges would change two different intervals.
Likewise neither $p$ nor $r$ lies between $q$ and $s$. Relabel to
get $p<r<q<s$. For each such cut $i$ let $v_i$ be the unit
centred indicator of $[0,i]$ on this interval. The four vectors
are linearly independent. After removing the common subspace,
the four projections are onto $\operatorname{span}(v_i,v_j)$ for
$i\in\{p,r\},j\in\{q,s\}$. At a generic corner all these quadratic
forms agree identically on a two-dimensional linear subspace
of the four-dimensional span. Indeed the two independent linear
tie conditions from consecutive simple exchanges give this subspace,
and any further condition must vanish identically there to retain
codimension two. The common quadratic form is positive definite
on the subspace since the four projections have trivial common
kernel in that span.

Use the common form as the inner product on the subspace.
Each projection onto a cross pair is then an isometry onto its
plane. Therefore the four functionals $y\mapsto\langle v_i,y\rangle$
have unit dual norms and cross inner products
$$
 \langle v_i,v_j\rangle
 =\sqrt{\frac{i}{T-i}}\sqrt{\frac{T-j}{j}}.
$$
This cross matrix has rank one, but its rows are neither equal
nor opposite, and likewise for its columns. Thus each pair of
functionals is a basis in the two-dimensional dual space, forcing
cross rank two. This contradiction completes the proof.

#### A negative mixed corner

Take $L=11$, floor $14/5$, price zero. On the mesh with cuts at
the integers use the data vector of elementary averages
$$
 y=(0,0,0,5/8,5/8,1,11/8,11/8,2,2,2).
$$
Only
$A=(3,8)$, $B=(5,8)$ and $C=(3,6)$ win, all at score 17.
Indeed the three other feasible two-cut scores are below 16.9,
and a single cut gives at most $517/32$. Each of the three winning
fits has only upward jumps and strict slack. These same three cut
lists also maximise over continuous locations for the cumulative
piecewise linear interpolation of the data. With two cuts, split
their feasible triangle at breakpoints $3,5,6,8$ in each coordinate.
The score is convex within each piece by convexity of $z^2/l$.
Every vertex either takes both coordinates from
$\{14/5,3,5,6,8,41/5\}$ or takes one there and puts the other
at distance $14/5$. Substitution gives at most $121355/7168<17$
at vertices outside the stated three. With one cut it suffices
to test that same six-point set.

Write also $A,B,C$ for the averaging projections, and put
$p=(B-A)y$, $q=(C-A)y$. Directly
$$
 \|p\|^2=\|q\|^2=3/2,\qquad p\cdot q=11/16,\qquad
 h=\sqrt{\|p\|^2\|q\|^2-(p\cdot q)^2}=\sqrt{455}/16 .
$$
Thus the two ties with $A$ are transverse. The two simple edges
in (C) contribute $-q^\top(B-A)p/h=-1/(2h)$ and
$-p^\top(C-A)q/h=-1/(2h)$ before the density factor.
For the third edge the inward conormal points along $(p+q)/2$,
giving $(p+q)^\top(C-B)(q-p)/(2h)=-11/(24h)$.
The sum is strictly negative on a relatively open part of this
corner. This example gives the sign of one term in the surface integral.

## The cost of pooling downward jumps

**Proposition (Paper).** On $[0,L]$ take all cuts, a fixed
floor $0<d\le L$ and fixed price $\lambda\ge0$. Let $\pi$ be
the original empirical winner and $g$ its fitted heights. Pool its heights
by weighted nondecreasing isotonic regression and write $u$ for the
result, $\nu$ for the coarsening into maximal constant intervals,
$D=m_\pi-m_\nu$, and $H$ for the number of strictly downward jumps of
$g$. The pooled fit $u$ is the empirical fit on $\nu$. For a partition
$\rho$ let $P_\rho$ average over its bins. Use
$$
 q_\rho=P_\rho x,\quad B_\rho=\|x-q_\rho\|^2,\quad
 N_\rho=\|P_\rho W\|^2,\quad C_\rho=2W(q_\rho-x),\quad
 R_\rho=B_\rho+N_\rho,
$$
where $x$ denotes the identity function and $W(f)=\int f\,dW$
is read by parts at random step functions. Put
$$
 A=\langle x,u-g\rangle,\qquad
 \mu=\sqrt{d^3/2},\quad \alpha=\sqrt\lambda,\quad b=\mu+\alpha,\quad
 \rho_b=\varphi(b)/\bar\Phi(b),\quad
 \gamma=\mu(\rho_b-\mu),\quad \beta=b\rho_b-\mu^2.
$$
Write $P$ for the number of pools containing at least two bins.
Then $A\ge0$ and
$$
 E(R_\pi-R_\nu)\ge ED+EA,\qquad EA\ge\gamma EH.
 \tag{PR}
$$
If $d\ge1$, at every price we also have
$$
 E(R_\pi-R_\nu)\ge ED+\min(\beta,d^3) EP,\qquad
 E(N_\pi-N_\nu)\ge (1+\mu^2+\min(\beta,d^3))ED.
 \tag{PP}
$$
When $\beta\le d^3$ this gives the sharp noise coefficient
$1+b\rho_b$. This case includes all prices up to $1.48$ at
$d\ge1.9$, and up to $0.64$ at $d\ge1.5335$. At zero price
$\gamma=\beta<1$, so it covers every $d\ge1$ there.
The loss comparison with independently refitted
heights can be made on the monotone coarsening, crediting a full
unit of risk for every deleted bin in expectation. In particular
$E(R_\nu-m_\nu)\ge E B_\pi$ would suffice for nonnegative
expected excess noise on the selected bins. This condition
remains to be checked.
An independent AI agent checked this argument. No human has read this.

**Stein's inequality.** Start with a finite menu of partitions,
and on their common refinement let $Y=x+W$ denote the data in
orthonormal white noise coordinates, with $x$ projected onto the
refinement. Use weights proportional to
$\exp(\tau(\|P_\pi Y\|^2-\lambda m_\pi)/2)$, and denote expectation
including this draw by $E_\tau$. Suppose $T$ on the refinement
is Lipschitz and monotone in the sense
$\langle Tf-Th,f-h\rangle\ge0$. For $g=P_\pi Y$,
$$
 E_\tau W(Tg)\ge E_\tau\operatorname{div}_Y(T(P_\pi Y)).
 \tag{ST}
$$
Indeed Gaussian integration by parts gives an extra term
$\tau E_\tau\langle Tg-Tg',g-g'\rangle/2\ge0$ where $g'$
is a second conditionally independent draw. Lipschitz functions
are differentiable almost everywhere and the terms are
integrable by at most quadratic growth. Let $\tau$ increase to infinity.
Distinct
partitions tie with probability zero, so (ST) holds at the winner.

**The residual.** The map $g\mapsto v=g-u$ is the residual of
orthogonal projection on the cone of nondecreasing functions,
hence monotone and Lipschitz. Equivalently, it is projection on
the polar cone, comprising the functions whose cumulative
integral is nonnegative and vanishes at both endpoints. This
description follows by testing both signs of a constant and the
increasing steps. Write
$$
 V(s)=\int_0^s v(x)\,dx.
$$
Projection on the polar cone minimises $\int (V'-g)^2$ with the
given constraints. The minimising $V$ is linear on each original
bin, since linear interpolation at its ends preserves the
constraints and minimises the derivative energy. By orthogonality,
$\langle u,v\rangle=0$, so $V=0$ at every strict jump of $u$.
Consequently $u=P_\nu Y$ and $A=\int V$.

For fixed $\pi$ the derivative of $v$ in the data is
$P_\pi-P_\nu$ away from pooling ties. All adjacent block means are
distinct almost surely, by a finite union of nondegenerate normal
comparisons, so (ST) gives $E W(v)\ge ED$. Now
$$
 W(v)=\|v\|^2+A,\qquad R_\pi-R_\nu=\|v\|^2+2A
$$
since $g=P_\pi Y$ and $v$ is orthogonal to $u$. This proves
the first inequality in (PR).

**A ceiling on the primitive.** For $h>0$ additionally require
$V\le h$ in the polar projection. Denote the minimising primitive by
$V_h$ and its derivative by $v_h$. This again gives a monotone
Lipschitz function $g\mapsto v_h$, namely projection on a closed
convex set. The primitive is linear on each bin as before.
Both minimisations may be taken over all absolutely continuous
primitives with square integrable derivative, since interpolation
can only decrease the energy. Thus $V_h\le V$. Indeed
try $\min(V_h,V)$ in the capped
problem and $\max(V_h,V)$ in the uncapped problem. The sum of the
two energies is unchanged, so uniqueness gives the claim.

In particular $V_h$ vanishes at every jump of $u$.
Thus $\langle u,v_h\rangle=0$. For an interior cut $x_i$ put
$V_i=V(x_i)$, $H_i=V_h(x_i)$ and
$$
 \Delta_i=(l_i+l_{i+1})/2\ge d,\qquad
 \theta_i=1/l_i+1/l_{i+1}\le 2/d.
$$
For $J_i=g_{i+1}-g_i$, trapezoid integration and summation
by parts give
$$
 A=\sum_i \Delta_i V_i,\qquad
 W(v_h)=\int V_h+\langle g,v_h\rangle=\sum_i(\Delta_i-J_i)H_i.
$$
For fixed $\pi$ the divergence of $v_h$ in the data is the
number of internal cuts with $0<H_i<h$. In fact the map
from internal vertex values to the piecewise constant derivative
is injective and the vertices range over a box. On each affine
piece of the projection map the derivative is orthogonal
projection onto the space of variations of its free vertices.
The exceptional boundaries have measure zero for the full
Gaussian data on the bin space.

**Nested ceilings.** The capped maps satisfy
$0\le V_k-V_h\le k-h$ for $0\le h\le k$, taking $v_0=0$.
Use the same minimum and maximum comparison for the first
assertion. For the second compare $V_h$ with
$\max(V_h,V_k-k+h)$ and $V_k$ with
$\min(V_k,V_h+k-h)$. Again the sum of energies is unchanged.
The free vertices of $V_h$ therefore stay free at level $k$.
By the derivative formula above, the map $g\mapsto v_k-v_h$
is monotone. Indeed on a fixed common refinement its derivative
on each affine piece is the difference of nested orthogonal
projections, hence positive semidefinite. Integrate on segments
and extend by continuity. The same argument applies to $v-v_h$.

Use finite menus closed under merging neighbouring bins,
which can increase to a dense family as below. At a winning
cut write $J_i=g_{i+1}-g_i$. The merge comparison gives
$|J_i|\ge\alpha\sqrt{\theta_i}$. Put
$$
 t=\alpha\sqrt{d/2}.
$$
Then $|J_i|\ge\theta_i t$. At the ceiling $t$ the exact solution
is $V_t(x_i)=t1_{\{J_i<0\}}$, by testing the sign of the
energy derivative at each vertex. Half that derivative is
$J_i+\theta_i H_i-H_{i-1}/l_i-H_{i+1}/l_{i+1}$, so a
positive jump pins the vertex to zero and a negative jump
pins it to the ceiling. Ties have probability
zero. Thus the divergence there is zero and (ST) gives
$$
 E W(v-v_t)\ge ED,\qquad
 W(v_t)=t\sum_{J_i<0}(\Delta_i+|J_i|).
 \tag{P1}
$$
At all downward jumps $V_i\ge t$ and $|J_i|\le\theta_i V_i$
by the uncapped energy derivative. For any $k>t$ apply (ST) to
$v_k-v_t$, observing that
$W(v_k)=\sum_i(\Delta_i-J_i)V_k(x_i)$.
If $J_i<0$ and $V_i<k$ then this vertex is free at $k$.
Indeed $V_k(x_i)<k$ by comparison. A lower constraint
$V_k(x_i)=0$ is impossible since the right derivative of
the energy there is
$2(J_i-V_k(x_{i-1})/l_i-V_k(x_{i+1})/l_{i+1})<0$.
At the upward cuts $V_k(x_i)\le\min(k-t,V_i)$.

**A translated ceiling law.** Use a bounded increasing concave
function $f$ satisfying
$$
 f(0)=0,\qquad f'(z)=1+(d+2V/d)f(z)-dV/\gamma,
 \qquad V=z+t .
$$
Indeed with $q(V)=dV+V^2/d$ take
$$
 f(z)=\frac{d^2}{2\gamma}-
 \left(1+\frac{d^3}{2\gamma}\right)
 \int_0^\infty e^{-q(w)-2Vw/d}\,dw.
$$
Completing the square shows
$\gamma=d\int_t^\infty V e^{-q(V)}dV/\int_t^\infty e^{-q(V)}dV$,
which gives $f(0)=0$ by integration by parts.
Integrate the preceding Stein bound against the nonnegative
weight $-f''(k-t)\,dk$ on $k>t$. The integral of
$\min(k-t,z)$ against this weight equals $f(z)$ by parts,
since $f(0)=0$ and $f'(\infty)=0$. This gives
$$
 E\sum_{J_i<0} f'(V_i-t)
 \le E\sum_{J_i<0}(\Delta_i+|J_i|) f(V_i-t)
       + E\sum_{J_i>0}(\Delta_i-J_i)_+ f(V_i).
 \tag{P2}
$$
Write $K=(1+\alpha/\mu)\gamma$ and
$\Gamma=b(\rho_b-b)$. Then $0<\Gamma<1$ since a standard normal conditioned to
exceed $b$ has mean $\rho_b>b$ and positive variance
$1-\rho_b(\rho_b-b)$. Also $K f'(0)=\Gamma$ and
$K=\alpha b+\Gamma$, so $\gamma f(z)\le Kf(z)\le z$.
At a downward jump put $V=V_i$, $z=V-t$, $X=|J_i|$,
$\Delta=\Delta_i$ and $Q=1-f'(z)+(\Delta+X)f(z)$.
The differential equation and $X\le2V/d$ give
$\gamma Q\le \Delta V$. At an upward jump
$\gamma (\Delta_i-J_i)_+ f(V_i)\le\Delta_i V_i$.
This proves $EA\ge\gamma EH$ by (P2).

**Paying for each pool.** Suppose $d\ge1$ and $\alpha\le\mu$,
so $2t/d^2\le1$. We show
$$
 EA+E W(v_t)\ge\beta EP .
$$
Indeed (P2) allows a charge of $K$ per downward jump by
paying $KQ$ at each such jump and $K(\Delta_i-J_i)_+ f(V_i)$
at the upward jumps. Add $dt$ per downward jump, giving
$dt+K=\beta$. We may lose part of this amount in pools with
more than one downward jump.

At a downward jump the available amount from $A+W(v_t)$
less $dt+KQ$ is, by the differential equation,
$$
 \Delta V+t(\Delta+X)-dt-KQ
 =(\Delta-d)(V+R)+R(X-2V/d),\qquad R=t-K f(z).
$$
If $R\le0$, both terms on the right are nonnegative since
$Kf(z)\le z$. Otherwise
$$
 X=\theta_i V-V_{i-1}/l_i-V_{i+1}/l_{i+1},
 \qquad \theta_i\ge2/\Delta.
$$
Substitution gives a lower bound of
$$
 (\Delta-d)(V+R-2VR/(d\Delta))
       -t(V_{i-1}/l_i+V_{i+1}/l_{i+1}).
$$
The first term is nonnegative since $R\le t$. In a pool with
just one downward jump, each neighbour with positive primitive
is an upward jump. There the unused amount is at least
$$
 \Delta_j V_j-K(\Delta_j-J_j)_+ f(V_j)
 \ge \min(J_j,\Delta_j)V_j\ge t\theta_j V_j
$$
because $t\theta_j\le d$. This covers the two subtractions.
The primitive is zero at the ends of a pool.

For a pool with several downward jumps, return to the expression
with $R>0$ and use $X\ge\theta_i t\ge2t/\Delta$ instead.
The lower bound becomes
$$
 (\Delta-d)(V+R-2tR/(d\Delta))-(2z/d)R\ge -(2z/d)R .
$$
Since $(d+2V/d)R=K(1-f'(z))-dz\le K-dz$, the loss at
each downward jump is at most
$$
 \frac{2z(K-dz)}{d^2+2t}\le\frac{K^2}{4\mu b}\le\beta/2.
$$
Indeed $(2\mu-\alpha)b\ge2\mu^2\ge1>\Gamma$ gives
$K=\alpha b+\Gamma\le2\mu b$, and $K\le\beta$. The total
remaining credit is at least $\beta$ for this pool too. Every
pool of two or more bins has a downward jump, since adjacent
bin values are distinct almost surely. This proves the claim.

**Noise and sharpness.** Use (P1) and $R_\pi-R_\nu=W(v)+A$
to get the loss bound in (PP). A pool of $k\ge2$ bins increases
$B$ by at least $d^3(k^3-k)/12$ by expanding the cube. This is
at least $(k-1)\mu^2+(k-2)d^3$, so adding the credit $\beta$
pays at least $(k-1)(\mu^2+\min(\beta,d^3))$. Add
$E(B_\nu-B_\pi)$ to the loss bound.

If $\alpha>\mu$, keep the actual price in the selection and
in (ST). Apply the same ceiling proof with the weaker merge
threshold $\mu\sqrt{\theta_i}$, taking $\alpha=\mu$ in the
ceiling parameters only. For either threshold $\beta>3\mu^2>d^3$
since $b\ge2\mu$ and $\rho_b>b$. Thus (PP) is unchanged.

For $L=2d$ the candidate split has right minus left empirical
height $\sqrt{2/d}(Z+\mu)$ for standard normal $Z$. It wins
with a downward jump exactly on $Z<-b$, when $D=P=H=1$.
Conditionally, $A=\mu(-Z-\mu)$ has mean $\gamma$, and the
removed squared noise $Z^2$ has mean $1+b\rho_b$. Otherwise
all differences vanish. This proves sharpness for the stated
noise coefficient and for the second inequality in (PR).
For $L=2d$ at price zero (PR) has equality throughout.

**Checking the price ranges.** Write
$I_j=\int_0^\infty z^j e^{-bz-z^2/2}\,dz$. Then
$\Gamma=b I_1/I_0$ and $I_4=(b^2+3)I_0-(b^3+5b)I_1>0$
by integration by parts. Thus
$$
 d^3-\beta>2\mu^2-2\mu\alpha-\alpha^2-1+2/(b^2+5).
$$
The right side decreases in $\alpha$ and increases in $\mu$
for $0\le\alpha\le\mu$, $\mu\ge1$. For the two quoted ranges
it exceeds zero by substitution at $(\mu,\alpha)=(1.851,1.217)$
and $(1.34,0.8)$ respectively.

**Continuum cuts.** Increase the finite menus to a dense union
in all the feasible cut simplices. The empirical winner is almost
surely unique. One way to see this is to condition on all but
one Gaussian coordinate as in the [area argument](homogeneous-gap.md#resampling-the-bin-heights-at-an-area-maximiser). The maximum
of the empirical scores is convex and finite in the remaining
coordinate. At differentiability all winning fits agree in that
coordinate. A countable basis shows the fits agree almost
everywhere. No winner can have neighbouring blocks of consecutive
bins with equal empirical averages, by the observation below.
Thus the partition too is unique, and the finite winners converge
by compactness and continuity. Their coarsenings and counts
stabilise in combinatorial type. On fixed $L,d$, all energies
are bounded by a constant times one plus the squared Brownian
supremum, so the inequalities pass to the limit.

To justify the exclusion, almost surely all widths at the winner
exceed $d$ unless the entire partition is the rigid lattice,
by the [support argument](noise-response.md#which-bins-can-attain-the-floor).
On the lattice each equality is a null ordinary Gaussian event.
Otherwise fixing adjacent heights and varying any one cut
shows that each cut is a local extremum of the cumulative
data minus some linear function, with a nonzero jump.
A zero jump could be merged at positive price, or would force
the cumulative data to be affine on a neighbourhood at zero price.
On a short rational interval containing a given cut $s$ this
gives, for some sign $\sigma$ and positive integer $M$,
$$
 \sigma(W(t)-W(s))\le M|t-s|
$$
throughout the interval.

For fixed interval, sign and $M$, only finitely many points in
the middle half of the interval have this property almost surely.
Indeed cover that half by $O(1/\epsilon)$ cells of width
$\epsilon$. For a cell containing such a point, on either side
of it the outward Brownian increments with that sign and drift
$-M$ have maxima at most $R+M\epsilon$ through a fixed positive
distance, where $R$ is the range on the cell. These two paths
are independent of each other and the cell increments.
By reflection the maximum over fixed time has a bounded density
near zero, so the chance of a successful cell is
$O(E(R+M\epsilon)^2)=O(\epsilon)$. Fatou's lemma gives finite
expected count. The points are measurable as a finite closed
set given the increments inside the interval, by continuity
and compactness.

Choose the support intervals disjoint and sufficiently small.
Conditional on their internal increments, the possible cut
locations form a finite menu and the increments across the
intervening gaps are independent nondegenerate normals.
An equality between empirical averages on adjacent blocks
has probability zero, since one of those gap increments has a
nonzero coefficient. Countably many localisations suffice.
The argument also excludes any fixed deterministic offset
depending on the positions in that equality.

### Strictness of the pooling cost on long intervals

**Corollary (Paper).** At each fixed $d\ge1$, $\lambda\ge0$,
put $c=\mu^2+\min(\beta,d^3)$ with the notation of (PP). Then
$$
 \liminf_{L\to\infty} ED/L>0,\qquad
 \liminf_{L\to\infty}
 \frac{E(N_\pi-N_\nu)-(1+c)ED}{L}>0 .
$$
Both lower limits are bounded away from zero on compact
parameter sets. This proof has had no independent AI review.
No human has read this.

**Proof.** For a pool of $k\ge4$ bins, the width increase alone
has an additional margin in the calculation after (PP). Indeed
$$
 d^3(k^3-k)/12-(k-1)\mu^2-(k-2)d^3
 =(k-2)d^3((k+3)(k-1)/12-1)\ge (k-1)d^3/2 .
$$
It suffices to force three consecutive downward jumps on a
positive fraction of disjoint deterministic blocks. Each such
jump is internal to a pool by positivity of the residual
primitive at that cut. Hence every run uses three distinct
deleted cuts in a pool of at least four bins. Multiple runs in
one pool still use distinct cuts.

Use blocks of length $20d$. In floor units the cumulative data,
up to an affine term, are $W(x)+d^{3/2}x^2/2$ on $[0,20]$
with $W$ standard Brownian motion. Fix a compact parameter
set, choose $U>1+\sqrt{6\max\lambda}$ and require these data
to be within $1/8$ uniformly of $-Ux^2/2$. This event has
probability bounded below uniformly by Brownian full support
and compactness of the family of target noise paths. Indeed
cover that family by finitely many balls of radius $1/16$
centred on it and take the smallest probability of those balls.

Each of the five consecutive intervals of length four must
have a fitted cut in its interior. Otherwise insert the three
inner unit marks of that interval into its single covering bin.
The two middle unit bins have empirical heights differing by
at least $U-1/2$. Refitting just these two heights gains at
least $(U-1/2)^2/2>3\lambda$ against the old common height.
All new widths are legal. This contradicts optimality.

Between the first and last of these cuts are at least four
consecutive whole bins. Their heights strictly decrease, since
the ideal adjacent averages fall by at least $U$ and each
height error is at most $1/4$. This forces the claimed run.
Summing over the disjoint blocks proves both inequalities.

### A local test using the lowest selected cut

**Proposition (Paper).** For the original empirical winner at
fixed $d>0,\lambda\ge0$, include the two ends among its cuts.
Write $Y(y)=W(y)+y^2/2$. For $0\le a\le L$ and $h>0$ let
$z_h(a)$ minimise
$$
 Y(y)-a y \qquad\text{over selected cuts with } |y-a|\le h.
$$
Put $r_h(a)=(z_h(a)-a)^2$, using $h^2$ if there is no cut.
Ties are immaterial for integration. With $l_i,l_{i+1}$ the
widths on either side of a downward jump, write $X_i=g_i-g_{i+1}>0$.
Then
$$
 E R_\pi\ \ge\
 E\int_0^L r_h(a)\,da
 +E\sum_{\rm downward}
 \left[1+\frac{l_i l_{i+1}}2 X_i+
 t\left(\frac{l_i+l_{i+1}}2+X_i\right)\right],
 \qquad t=\sqrt{\lambda d/2}.
 \tag{LC}
$$
In particular for $h=2d$ the first term at a location needs
at most five cut ordinates, regardless of horizon. The test
uses the **original selected cuts**. Minimising separately
over arbitrary lists can change its value. This argument
has had no independent AI review. No human has read this.

**Proof.** First use all selected cuts and let $z(a)$ be the
minimiser. It is the length of the initial interval on which
the nondecreasing pooled fit $u$ lies below $a$, apart from
finitely many slopes, by the [lower hull description](#the-noise-per-surviving-bin-near-full-slope-removal).
Clip $u$ to $[0,L]$, writing the result as $\bar u$. Then
$$
 R_\nu\ge\int_0^L(\bar u(x)-x)^2\,dx
       =\int_0^L(z(a)-a)^2\,da
       \ge\int_0^L r_h(a)\,da .
$$
Indeed integrate $2|x-a|$ between $x$ and $\bar u(x)$ in
the two orders. In the other order $x$ ranges between $a$
and $z(a)$. If the global minimiser is absent in the shorter
search then its distance already exceeds $h$. This also shows
that $r_h$ is nondecreasing in $h$ almost everywhere.

Each downward jump is deleted by pooling and satisfies
$V_i\ge X_i/\theta_i$ by the primitive calculation.
Thus $D\ge H$ and $A\ge\sum_{\rm downward}l_i l_{i+1}X_i/2$.
Use (P1) and $R_\pi-R_\nu=W(v)+A$.

**Stationary version.** At the origin of the
[stationary experiment](knot-noise.md#the-original-fit-with-data-chosen-width-and-price)
the search simply takes the lowest $W(y)+y^2/2$ among selected
cuts in $[-h,h]$. At the right end of the bin covering zero
take the bracket in (LC) divided by this bin's width if there
is a downward jump, zero otherwise. Call the result $J$.
Then
$$
 R(d,\lambda)\ge E[r_h(0)+J].
$$
Indeed choose $a$ uniform on $[0,L]$ independently, recenter
and use local convergence. The right-end charge is zero on
the terminal bin. Its spatial integral gives exactly the sum.
Cuts at the origin or the fixed window edges and ties of
ordinates or empirical heights are null by the joint densities
of finite consecutive records. Thus both statistics pass to
the limit in distribution and Fatou gives the inequality.
One may drop any nonnegative terms. In particular one can
use just the unit charge divided by width and omit it when
either incident bin extends beyond the window.

### What pooling costs on long lattices

**Simulation.** The short search in (LC) with just a unit
charge per downward jump stayed above the equal-bin benchmark
on the nine settings below, at all four resolutions tried.
The excess of noise over count had both signs. The sample,
settings and diagnostics were used for exploration. These are
neither integral bounds nor estimates of a discretisation error.
No human has read this.

Use the same 96 paths of length $512d$ as in the
[long lattice experiment](../sim/homogeneous/knot-long.csv),
varying the parameters on common paths. The table uses 128
steps per floor. All columns after the price are sample means
per unit length. The two noise columns give $N-m$ on the
original and pooled cuts. The next columns use $R_\nu$,
the integral of $r_{2d}$ and that same integral plus $H$,
the number of downward jumps in the original fit. Parentheses
give the standard error across paths for the integral plus $H$.
The last column gives the original realised loss.

| Floor | Price | Original noise excess | Pooled noise excess | Pooled loss | Local integral | Plus falls (SE) | Original loss |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 1.17 | 0.00 | 0.9408 | -0.1347 | 0.8190 | 0.7841 | 0.9797 (0.0033) | 1.8297 |
| 1.42 | 0.48 | 0.4762 | -0.1173 | 0.8850 | 0.8783 | 0.9594 (0.0036) | 1.3753 |
| 1.58 | 0.00 | 0.3453 | -0.1042 | 0.8925 | 0.8905 | 0.9541 (0.0037) | 1.2246 |
| 1.58 | 0.24 | 0.3179 | -0.1051 | 0.9008 | 0.8988 | 0.9542 (0.0036) | 1.2166 |
| 1.74 | 0.24 | 0.1722 | -0.0876 | 0.9381 | 0.9373 | 0.9674 (0.0032) | 1.1143 |
| 1.90 | 0.00 | 0.1003 | -0.0641 | 0.9704 | 0.9699 | 0.9887 (0.0029) | 1.0680 |
| 1.90 | 1.48 | -0.0327 | -0.0843 | 1.0954 | 1.0948 | 1.0987 (0.0036) | 1.1324 |
| 2.10 | 0.00 | 0.0334 | -0.0438 | 1.0350 | 1.0348 | 1.0425 (0.0027) | 1.0747 |
| 2.40 | 0.00 | -0.0049 | -0.0260 | 1.1567 | 1.1566 | 1.1583 (0.0026) | 1.1652 |

At $d=1.9,\lambda=0$ the mean noise excess of the original
fit is about $0.10$. At the same width and price $1.48$ it is
about $-0.033$. Thus it is worth testing the loss itself even
where a hypothesis about noise alone looks doubtful.

**Replay.** In the [simulation directory](../sim/homogeneous/)
run the [pooling diagnostic](../sim/homogeneous/knot-pooling.cpp)
with GNU C++17 and libstdc++.

~~~sh
g++ -O3 -march=native -std=c++17 -fopenmp knot-pooling.cpp -o /tmp/knot-pooling
OMP_NUM_THREADS=4 /tmp/knot-pooling
~~~

This calls the [original fit](../sim/homogeneous/knot.cpp)
at 128, 64, 32 and 16 steps per floor. At $d=1.58,\lambda=0.24$
it checks counts, falls, width cost and noise against the saved
values. It pools by joining adjacent blocks with heights out
of order. It checks the inverse calculation of the pooled loss
including the endpoints. To integrate the short search, split
at each location where a cut enters or leaves the window. Within
each piece the slopes choosing a given cut form an interval by
affine comparisons. Integrate the squared distance exactly up
to floating point error and check that the intervals cover the
piece. Extra columns compare the bounds in (PR) and (PP) and
the ratio of pooled noise to count at four remaining slopes.

### How the number of pools changes with the slope

**Proposition (Paper).** For $s\ge0$ write $u_s$ for the
nondecreasing isotonic projection of $g-sx$, $\nu_s$ for its
maximal constant intervals and $m_s$ for their count. Every
$\nu_s$ coarsens $\pi$. For $0\le a\le b$,
$$
 E(m_a-m_b)\le \frac12\int_a^b E C_{\nu_s}\,ds .
 \tag{PC}
$$
In particular the expected count is locally Lipschitz, with
its rate of decrease bounded by the selected linear noise term
on the current pools. An independent AI agent checked this
argument. No human has read this.

**Proof.** On any fixed refinement the projection of $g-sx$
pools whole bins because the input is nonincreasing inside each
bin. Indeed replacing a nondecreasing trial fit by its average
on a bin can only reduce the squared distance there, by the
opposite ordering. The same argument applies to data constant
on any coarser grid. Inside a pool each proper prefix has mean
at least the mean of the entire pool, by the nonnegative
primitive property above. This remains true after decreasing
the input by a further multiple of $x$. Thus the finer details
in any one pool still cannot improve the squared distance to a
nondecreasing fit. To see this, the covariance of the new input
with an increasing trial on that pool is nonpositive by summation
by parts. So increasing $s$ can only merge pools.

For a fixed common refinement the map $g\mapsto u_a-u_b$ is
Lipschitz and monotone. On each open linearity region its
derivative is $P_{\nu_a}-P_{\nu_b}$, an orthogonal projection
by nesting. Integrate along a segment, approaching exceptional
segments by continuity. For input $g=P_\pi Y$ the divergence
in $Y$ is $m_a-m_b$, by the same computation in the coarser
bin space. Therefore (ST) and the continuum limit above give
$E(m_a-m_b)\le E W(u_a-u_b)$. Finally $u_s$ is continuous and
piecewise affine in $s$, with derivative $-q_{\nu_s}$ between
mergers. Taking expectations and using $E W(x)=0$ gives (PC).
On a fixed horizon the expected Brownian supremum bounds the
integrand uniformly up to a constant depending on $L,d$.

### The noise per surviving bin near full slope removal

**Theorem (Paper).** Keep the original winner at fixed $d,\lambda$.
Subtract $(1-p)x$ from its fitted heights and pool as above.
Write $\rho(p)=\nu_{1-p}$, $0\le p\le1$, and set
$$
 M=E\sup_{t\in\mathbb R}\{W(t)-t^2/2\},\qquad k=4M/3 .
$$
Here $W$ in the supremum is two-sided. As $p\downarrow0$ and
$Lp^{2/3}/(1+\log(L/d))\to\infty$,
$$
 \frac{1}{Lp^{2/3}}
 E\left(m_{\rho(p)},\,N_{\rho(p)},\,p^2 B_{\rho(p)},\,
              \tfrac p2 C_{\rho(p)}\right)
 \ \longrightarrow\ k(1,\,1/3,\,1/6,\,2/3).
 \tag{PS}
$$
In particular the ratio of mean noise to mean count tends to
$1/3$. After removing the entire slope,
$$
 E m_{\rho(0)}\le E N_{\rho(0)}\le2(1+\log(L/d)).
$$
Thus a lower bound of one noise unit per bin cannot hold throughout
this family of coarsenings. The original winner still includes
all the removed cuts. An independent AI agent checked the
asymptotic argument. No human has read this.

**One score on the original cuts.** Put
$$
 b(p)=E B_{\rho(p)},\quad n(p)=E N_{\rho(p)},\quad
 f(p)=\tfrac12 E C_{\rho(p)},\quad D(p)=n(p)+p f(p).
$$
Use the expected maximum
$$
 S(p)=E\max_h\{2 W(h-px)-\|h-px\|^2\},
$$
where $h$ is nondecreasing and constant on the original bins
of $\pi$. The cuts of $\pi$ stay fixed as $p$ varies. The
optimiser is $u_{1-p}$, the isotonic fit on $\pi$ of $px+W$,
since the averages of $g$ agree with the original data there.
Thus
$$
 S=n+2pf-p^2 b,\qquad S'=2f-2pb,\qquad
 S''=-2b,\qquad D=S-pS'/2. \tag{SE}
$$
Indeed the first derivative follows by testing each optimiser
at the other parameter. On each path the first derivative is
continuous and piecewise affine with second derivative of the
score $-2B_{\rho(p)}$ between mergers. These quantities are
dominated at fixed $d,L$ by a constant times one plus the
squared Brownian supremum. Fixed parameters have no pooling
ties by the argument above, so expectations give (SE). Here $b$
is nonincreasing by nesting. By (ST) for the translated isotonic
projection,
$$
 D(p)=E W(u_{1-p})\ge E m_{\rho(p)} .
$$
The derivative trace counts the pools. The difference of the two
sides is nondecreasing by (PC) and $D'=f$.

At $p=0$ the fitted value at $x$ is at most the average of
the noise from the start of its pool to $L$, and at least the
average from zero to the end of that pool. Thus the expected
squares of its positive and negative parts are at most
$1/\max(d,L-x)$ and $1/\max(d,x)$ respectively. Indeed
$\sup_{t\ge a} W(t)/t$ has the law of the Brownian maximum
up to $1/a$ by time inversion and hence second moment $1/a$.
Integrate and use $\|u_1\|^2=N_{\rho(0)}$.

**Upper score.** Write $H=W+px^2/2$ and put
$$
 M_\pi(c)=\max_{y\text{ a cut of }\pi}
       \{W(c)-W(y)-p(y-c)^2/2\},
$$
including both ends. The pools are the faces of the lower convex
hull of $H$ at these cuts. Indeed the primitive of $h=u_{1-p}$
lies below these points, with equality at the pool boundaries.
Consequently
$$
 \max_{y\text{ a cut of }\pi}\{vy-H(y)\}
 =\int_0^L(v-h(x))_+\,dx.
$$
The maximum over the hull occurs at a vertex, and the slopes
before the maximising vertex are at most $v$, those after it
at least $v$. Take $v=pc$ and integrate in $c$. This gives
the exact identity
$$
 S(p)=2p E\int_0^L M_\pi(c)\,dc
      +E\int_0^L\{(h)_-^2+(h-pL)_+^2\}\,dx .
$$
Indeed $M_\pi(c)$ is the last maximum plus $W(c)-pc^2/2$.
The integrated positive part, multiplied by $2p$, gives
$(pL-h)_+^2-h_-^2$ pointwise. Adding the two endpoint terms
completes $(pL-h)^2$. Now use $\int h=H(L)$ and
$\int h\,dH=\int h^2$.

The endpoint terms cost at most $2(1+\log(L/d))$ as at $p=0$,
since the added signal lies between zero and $pL$. Extending
the maximum to the whole real line and scaling Brownian motion,
$$
 S(p)\le 2M L p^{2/3}+2(1+\log(L/d)).
$$
Also $S(1)\ge-O(L)$ by testing $q_\pi$, using the
[area bound](homogeneous-gap.md#the-area-left-after-cancelling-the-noise)
with $-W$ and the [mean width cost](knot-noise.md#the-original-fit-with-data-chosen-width-and-price)
$E B_\pi=O(L)$.

**Lower count.** In the units
$z=p^{2/3}x$ and with heights multiplied by $p^{1/3}$ the data
are a standard Brownian motion plus $z^2/2$ on $[0,T]$ with
$T=Lp^{2/3}$. The grid of original cuts can depend on this path.

Choose $a$ uniformly on $[0,T]$ independently. Within any fixed
distance $R$ of $a$ the largest grid gap tends to zero in
probability. In fact, for gap lengths $l$ in the scaled units,
the chance of meeting a gap longer than $\epsilon$ is bounded by
$$
 \frac1T E\sum_{l>\epsilon}(l+2R)
 \le\frac{\epsilon^{-2}+2R\epsilon^{-3}}T E\sum l^3
 =O_{R,\epsilon}(p^{4/3}).
$$
Here $\sum l^3=12p^2 B_\pi$. The chance of meeting either end
also tends to zero.

Count changes of the grid minimiser of the scaled data minus
$(a+r)z$ along a fixed dyadic subdivision of $0\le r\le1$.
Each change between successive samples uses at least one
distinct face with slope in $[a,a+1]$. Ties at the sample slopes
have probability zero by the independent uniform shift. Averaging
in $a$, the expected number of recorded changes is therefore at
most $E m_{\rho(p)}/T$.

After translation by $a$ the objective, up to a constant, is
$\widetilde W(y)+y^2/2-ry$ with $\widetilde W$ standard two-sided
Brownian motion, extending beyond the ends. For each sampled $r$
its grid minimiser converges in probability in distance to the
whole-line minimiser on this same path. Indeed the law of the
translated path is fixed, the objective grows at infinity and
its minimum is almost surely unique. Outside any neighbourhood
of that minimum the objective has a positive gap. Continuity and
the grid estimate suffice even with dependence. Thus the chance
of missing any adjacent pair with distinct whole-line minimisers
tends to zero.

By [Groeneboom, Lemmas 2.3–2.4 and Remark 2.5](https://arxiv.org/pdf/1011.0028),
the process of rightmost whole-line minimisers has expected
jump count $k$ on this slope interval. This uses reflection in
height and the parabola coefficient $1/2$, so the parameter
of the translated parabola is exactly $r$. Refining the dyadic
subdivision detects every jump in the interior, with no jumps
at the deterministic ends almost surely. Consequently
$$
 \liminf E m_{\rho(p)}/T\ge k.
$$

**Matching the limits.** Integrate (SE) to get
$$
 \frac{S(p)}{Lp^{2/3}}
 =p^{4/3}\frac{S(1)}L+
 \int_1^{1/p}\frac{2D(pv)}{Lp^{2/3}v^3}\,dv .
$$
Fatou and the lower count give a lower limit at least
$2k\int_1^\infty v^{-7/3}\,dv=3k/2=2M$, matching the upper score
under the stated growth condition. For each fixed $v>0$ therefore
$S(pv)/(Lp^{2/3})\to 2M v^{2/3}$. These functions are concave,
so their first derivatives converge by left and right secants.
The first derivatives are themselves convex since $b$ is
nonincreasing. Repeat the secant argument for their derivatives.
At $v=1$ substitution in (SE) gives
$$
 \frac{(D,p^2 b,pf,n)}{Lp^{2/3}}\to k(1,1/6,2/3,1/3).
$$
The count is squeezed between its lower limit and $D$.

## Selection from a fixed tree

**Theorem (Lean in finite Gaussian coordinates).** In Gaussian white noise of unit intensity on
$[0,L]$, fix a deterministic finite binary tree of interval splits.
Each internal node has a specified cut strictly inside its interval.
A pruning may stop at any node or use its cut and continue on both
children. Take any nonempty deterministic menu of prunings, with any
finite deterministic penalty $p(S)$ for each pruning $S$. Select the
largest fitted squared energy minus penalty and fit the empirical
heights. For any deterministic square-integrable signal $f$ the
expected integrated squared loss is at least
$$
 \min_{S\in\mathcal J}\{ B_f(S)+m(S)\},\qquad
 B_f(S)=\|f-P_S f\|^2 ,
 \tag{1}
$$
where $P_S$ is bin averaging, $m(S)$ counts bins, and $\mathcal J$
consists of common refinements of nonempty subfamilies of the menu.
In particular, if the menu is closed under common refinement, the
lower bound is the risk of the **best fixed member of the menu**.
This includes all prunings subject to a minimum width.

[`SplitTree.tree_oracle`](../lean/HaarRisk/KnotPruning.lean) proves (1)
for arbitrary signal coefficients, with the noise of the global constant
integrated separately. [`Menu.closed_oracle`](../lean/HaarRisk/KnotIdentity.lean)
and [`Menu.floor_oracle`](../lean/HaarRisk/KnotPruning.lean) give the
two special cases. All declarations here are in `OracleCount.Knot`.
The [axiom checks](../lean/KnotCheck.lean) cover the four fixed-tree
results, including sharpness, and both many-tree theorems below.

**Paper.** The passage from an arbitrary $L^2$ signal and continuous
white noise to these finitely many independent Gaussian coordinates
uses the orthonormal basis below. For arbitrary signals, Lean starts
with this joint law, the signal energy and its coefficients. It verifies the
[bin energy and count formulas](../lean/HaarRisk/KnotTree.lean)
by the inverse Haar transform. For the unit-slope Brownian experiment,
the [many-tree proof](#choosing-a-tree-on-the-same-data) also derives
the joint law from the path.

For $f(x)=x$, every term in (1) is at least $r_* L$ by the
[width identity](knot-tilt.md#what-to-measure), even for a menu at a
prescribed count. The [quantitative version below](#how-much-width-cost-must-remain)
shows how much of the width cost survives selection. An independent
AI agent contributed to the proof and checked the argument. No human
has read this.

### A random common refinement

Identify $S$ with its set of used splits. These sets contain the
ancestors of all their members, so union gives common refinement.
Each bin of the refinement is a bin of some contributing pruning,
since tree intervals containing a given point are nested. This
explains why a minimum width is preserved. Write $\mathcal P(S)$
for the bins.
Use the orthonormal system consisting of the global constant of norm
one and the unit Haar contrast at each possible split. The contrast is
constant on each child, vanishes outside its parent and has mean zero.
The global constant and the contrasts in $S$ form a basis for the
histogram space of $S$. In particular $m(S)=1+|S|$.

Write $\mu_i$ for the signal coefficient at split $i$, $h_i=\mu_i^2$,
$Z_i$ for the independent standard normal noise coefficients and
$V_i=(\mu_i+Z_i)^2$. The selector $\widehat S$ maximises
$$
 F_S=\sum_{i\in S}V_i-p(S).
$$
There are almost surely no ties between distinct sets. Let $d_i$
be the deficit of the best member containing $i$ relative to the
maximum, or $\infty$ if none contains it. Draw one independent
mean-one exponential $E_0$ and let
$$
 S^+=\{i:d_i\le 2E_0\}.
$$
This is the union of all members within $2E_0$ of the best score.
Writing $\mathcal L=B_f(\widehat S)+N(\widehat S)$ for the realised loss,
we have the exact identity
$$
 E\mathcal L= E[B_f(S^+)+m(S^+)]
       +\sum_i h_i E[(d_i/2)e^{-d_i/2}] ,
 \tag{2}
$$
with zero summand at infinite deficit. The same exponential for all
coordinates makes the first term an average over $\mathcal J$.

**Lean.** [`Menu.refinement_identity`](../lean/HaarRisk/KnotIdentity.lean)
proves (2). The coordinate set contains only splits used by some menu
member. The proof uses one uniform draw
$u=e^{-E_0}$ for the whole [refinement](../lean/HaarRisk/KnotJoin.lean).
The Lean variable `deficit` is $d_i/2$. With the other coordinates
fixed, inclusion occurs above a threshold $t$ for $V_i$, with ties
on a [null set](../lean/HaarRisk/KnotThreshold.lean).
[`scalar_identity`](../lean/HaarRisk/KnotScalar.lean) integrates the
threshold indicator directly. On the omission interval put
$q=(t-(\mu+z)^2)/2$. The derivative of
$[(z+\mu q)e^{-q}-z]\varphi(z)$ is
$[(1-\mu^2+\mu^2q)e^{-q}-(1-z^2)]\varphi(z)$, and the primitive
vanishes at both ends. Outside the interval $q$ is set to zero.
Integrating and using $E(1-Z^2)=0$ gives the split identity below.

**Paper, general test functions.** For a single $V=(\mu+Z)^2$, $h=\mu^2$, and any bounded
measurable $\psi$, use
$$
 E[(Z^2-h)\psi(V)]
  =E[(1-2h+h E_0)\psi(V+2E_0)] .
$$
For $\psi(v)=e^{-tv}$, $t\ge0$, both sides divided by $E e^{-tV}$
are $(1-2h)/(1+2t)+h/(1+2t)^2$, by completing the Gaussian square.
Uniqueness of Laplace transforms for finite signed measures gives
the identity. Condition on all the other coordinates and use the
indicator of inclusion of $i$ as $\psi$. Raising $V_i$ by $2E_0$
forces inclusion precisely when $2E_0\ge d_i$, up to null ties.
Integration over the exponential gives
$$
 E[(Z_i^2-h_i)1_{\{i\in\widehat S\}}]
  =(1-h_i)P(i\in S^+)+h_i E[(d_i/2)e^{-d_i/2}].
$$
Sum and add the risk of the one-bin fit, since using split $i$
replaces squared signal error $h_i$ by squared noise $Z_i^2$.
This proves (2) and hence (1).

## How much width cost must remain?

**Theorem (Lean in finite Gaussian coordinates).** Under the fixed-tree hypotheses above, take
$f(x)=x$, $d_*=\sqrt[3]6$ and $r_*=3/(2d_*)$. Put
$$
 G(S)=B(S)+m(S)-r_*L=\sum_{I\in\mathcal P(S)}
       (l_I-d_*)^2(l_I+2d_*)/12,\qquad w= E G(\widehat S)/L ,
$$
where the sum runs over the bins of the pruning. Then
$$
 \frac{E\mathcal L}L-r_*\ \ge\ \frac{w\min(w,1)^2}{4096}.
 \tag{3}
$$
The cubic power for small $w$ is sharp over these menus, including
menus with a fixed count and a common penalty. An independent AI
agent contributed to the proof and checked the argument. No human
has read this.

[`SplitTree.tree_cubic`](../lean/HaarRisk/KnotPruning.lean) proves (3)
with [`SplitTree.widthCost_eq`](../lean/HaarRisk/KnotTree.lean)
identifying the sum over bin lengths.
[`Menu.retained`](../lean/HaarRisk/KnotCost.lean) proves (4) for
arbitrary signal coefficients, writing $b$ as `target` and $\sqrt a$
as `b`. For a sufficiently wide omission interval,
[`scalar_cubic`](../lean/HaarRisk/KnotCubic.lean) subtracts a derivative
whose primitive vanishes at both ends of the interval.
The hyperbolic-function calculation below is an alternative paper proof.

The distinction from (2) is that $G$ is evaluated at the **actual**
cuts. In particular, negative expected excess noise can cancel only
part of a positive expected width cost.

### Keeping a fraction of the width cost

For any signal $f$, take any deterministic lower bound $b$ on
$B_f(S)+m(S)$ over $\mathcal J$, and write $G_f=B_f+m-b$. For
$0<a\le1/256$ we claim
$$
 E\mathcal L-b\ \ge\
 a E G_f(\widehat S)-8a^{3/2} E[m(\widehat S)-1].
 \tag{4}
$$
In (2) keep the fraction $a$ of $G_f(S^+)$ and discard the rest,
which is nonnegative. Adding split $i$ changes $B_f+m$ by $1-h_i$.
With $r_i=d_i/2$, the remainder after subtracting $a E G_f(\widehat S)$
is therefore bounded below by
$$
 \sum_i E\left[1_{\{i\notin\widehat S\}}e^{-r_i}
                  (h_i r_i-a(h_i-1))\right] .
 \tag{5}
$$
It suffices to bound each term below by $-8a^{3/2}P(i\in\widehat S)$.

Fix the other coordinates. Only $h=h_i>1$ needs attention, and
we may orient the contrast so $\mu=\sqrt h$. Write $y=|\mu+Z_i|$.
The best score including the split is $y^2$ plus a constant, and
the best excluding it is constant. Thus omission occurs for $y<s$
with $r_i=(s^2-y^2)/2$ there. Always or never using the split gives
zero contribution, so take $0<s<\infty$.

On $[0,s]$ the density of $y$ times $e^{-r_i}$ is proportional to
$\cosh(\mu y)$. Under this weight the average of $h r_i$ is
$x\coth x-1$ for $x=\mu s$, by integrating $y^2\cosh(\mu y)$ twice
by parts. For $x>0$,
$$
 x\coth x-1\ge x^2/(3+x).
$$
Indeed after clearing positive factors the difference has numerator
$(2x-3)e^{2x}+2x^2+4x+3$, with zero coefficients through degree
three and positive coefficients thereafter. When $s\ge\sqrt a\,\mu$,
the last lower bound is at least
$$
 \frac{a h^2}{3+\sqrt a\,h}\ge a(h-1)
$$
since $h^2-(3+h/4)(h-1)=(3h^2-11h+12)/4>0$. Thus the conditional
contribution to (5) is nonnegative.

Otherwise $s<\sqrt a\,\mu$, so any loss is at most
$$
 a h P(y<s)\le 2a^{3/2}\mu^3\varphi(3\mu/4)<4a^{3/2},
$$
where $\varphi$ is the standard normal density and the maximum of
$\mu^3\varphi(3\mu/4)$ occurs at $\mu=4/\sqrt3$. Since $s<\mu$,
the conditional inclusion probability is at least $1/2$. This proves
the required bound and (4) by summation.

For the straight line take $b=r_* L$. Since $m\le G+r_* L$ and
$8\sqrt a\le1/2$, (4) yields
$$
 E\mathcal L-r_* L\ge (a/2)E G(\widehat S)-8a^{3/2}r_* L .
 \tag{6}
$$
Take $\sqrt a=\min(w,1)/32$ and use $r_*<1$ to obtain (3).
For $w=0$ use (1).

### Sharpness and negative excess noise at a fixed count

**Lean.** [`midpoint_sharpness`](../lean/HaarRisk/KnotSandwich.lean)
gives both bounds on the loss per length and
$-2<E(N-m)\le -2+C/n^2$ for every maximizing rule.
[`midpointMenu_negative`](../lean/HaarRisk/KnotExample.lean) gives
eventual negativity. The [tree construction](../lean/HaarRisk/KnotBlocks.lean)
verifies the widths, scores and counts.
[`Blocks.mean_loss`](../lean/HaarRisk/Knot.lean) and
[`Blocks.mean_noise`](../lean/HaarRisk/Knot.lean) integrate the root
and forced boundary contrasts. For the upper bound,
[`sharp_upper`](../lean/HaarRisk/KnotSharp.lean) pairs the two signs
in the Gaussian density directly. The conditional sign argument below
is a paper proof.

Use $n\ge2$ consecutive blocks of length $2d_*$, forcing their
boundaries. Allow the midpoint split of each block, requiring
**exactly** $n-1$ splits among the $n$ blocks. Every candidate is a
pruning of one tree and has $2n-1$ bins. Use the same penalty throughout.
The complete midpoint grid has deterministic risk $r_*L$.
Each midpoint contrast has $h=(2d_*)^3/16=3$, so omitting a split adds
$2$ to the width cost. All menu members have $G=2$ and $w=1/(nd_*)$.

Write $U=\min_{1\le i\le n}|\sqrt3+Z_i|$ for independent standard
normals and $I$ for the minimiser. The fit omits just $I$. Compared
with the complete grid its loss changes by $3-Z_I^2$. Conditional on
the magnitudes, the mean sign of the winning observation is
$\tanh(\sqrt3 U)$ by the two normal densities. Consequently
$$
 0< E\mathcal L-r_*L
 = E[2\sqrt3\, U\tanh(\sqrt3 U)-U^2]\le 5 E U^2=O(n^{-2}).
$$
Positivity follows from (3). For the last estimate the density of
$|\sqrt3+Z|$ is bounded below on $[0,1]$ by a constant $c>0$,
so $P(U>u)\le e^{-cnu}$ there. For $u>1$ retain the tail of one
observation and bound the other $n-1$ tails by their values at one.
After division by $L=2nd_*$ the gap is of order $w^3$ by (3).

Thus $E(N-m)=-2+O(n^{-2})$. This also shows why (1) needs common
refinements for arbitrary menus. Every fixed member costs $r_*L+2$,
while the full grid is available in $\mathcal J$. Independent copies
on consecutive deterministic groups repeat the same per-length
comparison on arbitrarily long horizons at any sufficiently large fixed $n$.

## Choosing a tree on the same data

**Theorem (Lean).** In the unit-slope experiment let $L$ tend to
infinity along any deterministic sequence. Specify a deterministic
collection of $\exp(o(L))$ finite trees, each with its own deterministic
menu and penalties as in (1). There is no bound on the size of an
individual tree and no minimum width is required. Choose a tree and
a pruning $\widehat S$ from its menu, both measurably from the data.
Assume the score deficit **within the chosen menu** is $o_P(L)$.
Write $W_L=G(\widehat S)/L$ and $w_L=E W_L$. With empirical heights,
$$
 \begin{aligned}
 \mathcal L/L &\ge r_*+W_L\min(W_L,1)^2/4096-o_P(1),\\
 E\mathcal L/L &\ge r_*+w_L\min(w_L,1)^2/4096-o(1).
 \end{aligned}
 \tag{7}
$$
The trees may have incompatible cuts and may share all the data.
An independent AI agent checked the paper argument. No human has read this.

[`Many.brownian_many`](../lean/HaarRisk/KnotBrownian.lean) proves
both bounds from the increments of $Y(t)=t^2/2+W(t)$ and the actual
bin losses. Measurable evaluations and the Brownian finite-dimensional
laws suffice. [`Cut.haar_law`](../lean/HaarRisk/KnotHaar.lean)
derives the independent Gaussian law within each tree.
[`SplitTree.Layout.fromPath_eq`](../lean/HaarRisk/KnotBins.lean)
recovers the bin increments from the same path.
[`Many.many_trees`](../lean/HaarRisk/KnotMany.lean) allows arbitrary
dependence between the trees, using just their marginal Gaussian laws.

The key is to compare two maximised scores. Their difference is stable
even when a small change in the observations changes the winning cuts.

### Tilting the score

Fix $0<a\le1/256$, $\beta=a/2$ and $q=a^{3/2}$. Within one tree
write $n=|S|=m-1$, $N'=\sum_{i\in S} Z_i^2$ and $B'=B+1$.
We have replaced the squared noise of the global constant by its mean.
Thus $G=B'+n-r_*L$. Using the Haar score $F_S$ from the proof of (1), set
$$
 D'_S=B'+N'-\beta G,\qquad H(u)=\max_S\{F_S-uD'_S\}.
$$
Let $S_q$ win at $q$. Dividing the tilted score by $1-q$ gives the
usual fitting problem with coefficients $\mu_i/(1-q)$ and changed
deterministic penalties. Scale the base cost $L^3/12+1$ by
$(1-q)^{-2}$ as well. This replaces $B'$ by $B'/(1-q)^2$, so the
fixed cost remains at least $r_*L$ on every common refinement.
Apply (4) at this scale and use $(1-q)^{-2}-1\le4q$ to return to
the original loss. At $S_q$ this gives
$$
 E[B'+N']-r_*L
 \ge a EG-8q En-4q EB'
 \ge \beta EG-8q r_*L,
$$
since $8q\le a/2$. Testing that same winner at zero gives
$H(0)-H(q)\ge qD'_{S_q}$. Hence
$$
 E[H(0)-H(q)]/q\ge (1-8q)r_*L .
 \tag{8}
$$
[`Menu.tilt_bound`](../lean/HaarRisk/KnotTilt.lean) also proves (8)
for every nonempty deterministic submenu, by sending a surcharge on
excluded candidates to infinity. In the other direction, testing any
candidate $S$ with deficit $e=H(0)-F_S$ at $q$ gives
$qD'_S\ge H(0)-H(q)-e$.

### Uniformity over the trees

The sum of $4^{-n}$ over all prunings of one tree is at most two.
At a leaf the sum is one, and at a fork the two child sums $A,B$
give $1+AB/4$. For any submenu put
$$
 U_+=e^{-L}\sum_S e^{N'/4-4n},\qquad
 U_-=e^{-L}\sum_S e^{-32N'+n/4}.
$$
Each split contributes a factor at most $1/4$ in expectation by the
Gaussian square moment formula. Thus $EU_\pm\le2e^{-L}$
([`SplitTree.mass` and `charge_bound`](../lean/HaarRisk/KnotMass.lean)).
Applying $x\le L+e^{x-L}$ to each exponent gives
$$
 N'\le16n+4L+4U_+,\qquad n\le128N'+4L+4U_-.
$$
For $L\ge1$, use $U_-$ on the full menu. Since $\beta\le1/512$,
[`Menu.coarse`](../lean/HaarRisk/KnotTail.lean) gives
$D'_S\ge-L-U_-$ everywhere and $D'_S\ge L-U_-$ outside the trim
$B'\le2L$, $n\le256L$. This handles even a tree with no retained
prunings. A retained candidate's deficit can only decrease on trimming.

On a nonempty trimmed menu let $X=[H(0)-H(q)]/L$ and take $U_+$
on this menu. By (8), $EX\ge v=q(1-8q)r_*$. Bounding $qD'_S/L$
for each candidate gives $-1\le X\le5000+4U_+$. On $U_+\le1$,
two inputs at Euclidean distance at most $t\sqrt L$ have $X$ values
within $10000t$. To see this, subtract the common linear term
$2\sum_i\mu_i Z_i$ from both maxima. For each candidate the remaining
linear term uses only omitted coefficients, with squared energy at
most $B'\le2L$. The quadratic term uses coordinates with $N'\le4104L$
at both inputs. Cauchy–Schwarz bounds each difference, and taking
a maximum preserves the bound
([`Menu.oscillation`](../lean/HaarRisk/KnotOsc.lean)).

Fix $0<\eta\le1$ with $\eta L\ge24000$. The event
$A=\{U_+\le1,\ X\ge v-\eta\}$ has probability at least $\eta/12000$.
Indeed $X\le v-\eta+6000(1_A+U_+)$ and $EU_+\le2e^{-L}$.
The event $\{U_+\le1,\ X<v-2\eta\}$ is at distance at least
$\eta\sqrt L/10000$ from $A$. [Gaussian enlargement](../lean/RegularSecond/Maxima/Gradient.lean)
therefore bounds its probability by
$(12000/\eta)\exp[-(\eta/10000)^2L/5]$.
[`shortfall`](../lean/HaarRisk/KnotEnlarge.lean) bounds the expected
shortfall using $X\ge-1$ on this event and on $U_+>1$.

Sum the error bounds over the $k$ trees. Pay once for the event
that the chosen deficit $e$ exceeds $\eta L$. Restoring the root
noise can reduce the loss by at most one. For $R=\mathcal L/L$,
[`Many.Selection.finite_bound`](../lean/HaarRisk/KnotForest.lean)
gives
$$
 q E\big[((1-8q)r_*+\beta W_L-R)_+\big]
 \le 3\eta+\frac{30002k}{\eta}e^{-(\eta/10000)^2 L/5}
       +2P(e>\eta L)+\frac1L .
$$
Let $L\to\infty$ first and then $\eta\downarrow0$. For each fixed
$a$ the positive part tends to zero in mean. In particular,
$$
 R-\beta W_L\ge (1-8q)r_*-o_P(1).
 \tag{9}
$$
The same bound holds in expectation with $o(1)$. A finite mesh of
positive $a$ suffices for both conclusions. Round $a$ upwards so that
the coefficient of $W_L\ge0$ only increases and only the intercept
needs approximating. Choose $\sqrt a=\min(W_L,1)/32$ in (9) and
$\sqrt a=\min(w_L,1)/32$ in its mean version. Letting the mesh size
tend to zero proves (7), with no upper bound on $W_L$
([`Many.optimize_many`](../lean/HaarRisk/KnotMesh.lean)).

## Why preassigned trees miss the free optimum

**Theorem (Lean).** In the [unit-slope experiment](homogeneous-gap.md#the-experiment)
take Brownian motion with continuous paths and measurable evaluations.
Fix $\delta>0$ and $\lambda\ge0$. Let $F$ be fitted squared energy
minus $\lambda$ times the bin count, and $F^*$ its maximum over
**all** partitions of $[0,L]$ with widths at least $\delta$. There
are $c_1,c_2>0$ depending only on $\delta,\lambda$ such that for any
fixed $C\ge0$ and any deterministic list of at most $e^{CL}$ feasible
partitions, with probability tending to one as $L\to\infty$,
$$
 F^*-F(\pi)\ \ge\ c_1 e^{-c_2 C} L
 \quad\text{for every partition $\pi$ on the list.}
 \tag{10}
$$
The conclusion holds for all feasible prunings of $e^{CL}$ preassigned
binary trees as well, after changing $c_1$. An independent AI agent
refereed the paper proof. No human has read this.

[`ListGap.comparison` and `ListGap.tree_comparison`](../lean/HaarRisk/KnotListGap.lean)
prove (10) for real horizons.
[`Free.attained`](../lean/HaarRisk/KnotFreeMax.lean) proves attainment
on every continuous path for $L\ge\delta$.
[`ListGap.optimum_measurable`](../lean/HaarRisk/KnotListFit.lean)
proves measurability of the optimal value. For $L\ge26\delta$,
[`ListGap.universal`](../lean/HaarRisk/KnotListWiener.lean) bounds the
failure probability for a list by $4/(p^2 n)+e^{-n}$, with
$n=\lfloor L/(26\delta)\rfloor$ and $p>0$ as below. The constants are
chosen on Wiener space before the Brownian realisation, rate $C$,
horizon and list.

This is a bound on **fitting score**. It rules out applying (7) by
covering the unrestricted near maximisers with a small family of
trees. It gives no ordering of the true losses for the two searches.

### Three peaks force a movable cut

Use disjoint complete blocks of length $T=26\delta$. In a block
starting at $a$ work with
$$
 y(t)=Y(a+t)-Y(a)-at=t^2/2+W(a+t)-W(a).
$$
Subtracting an affine function leaves comparisons between partitions
of the same interval unchanged. Take three centres
$5\delta,12.5\delta,20\delta$ with open windows of radius $\delta/16$.
For $A>2$ call a block successful if $|y|\le A+1$ throughout,
$y\ge A-1$ at the centres and $|y|\le1$ at distances in
$[\delta/16,3\delta]$ from any centre. Take $A$ so large that
$$
 2(A-2)^2/(3\delta)-24/\delta-3\lambda\ge1.
$$
It suffices that $y$ be within one in supremum norm of three
triangular tents of height $A$, each falling linearly to zero at
the ends of its window. On a fine mesh the Brownian increments can
track the required values while the independent bridges stay small.
[`Free.path_support` and `Free.success_probability`](../lean/HaarRisk/KnotFreeSupport.lean)
give a common lower bound $p>0$ for success.
[`Free.block_tests`](../lean/HaarRisk/KnotIndep.lean) proves independence
across disjoint blocks for the success tests and, separately, for
the tests of missed improvements below.

In a successful block, if a partition misses a window, we can improve
its penalised score by at least one. Starting from the missed centre,
look on each side for the nearest partition point at distance at
least $\delta$. Keep it as an anchor if its distance is at most
$3\delta$. Otherwise
insert an anchor at distance $2\delta$. This insertion respects the
floor since there was no point at distance in $[\delta,3\delta]$ on
that side. Inserting the anchors loses at most $2\lambda$ since
splitting increases or preserves the fitted energy.

Between the anchors all old ordinates of $y$ at partition points
have absolute value at most one, including the anchors. No other
window is this close. There are at most six bins, so their fitted
energy computed with $y$ is at most $24/\delta$. Replace all
intermediate cuts by the missed centre. The two resulting bins have
lengths in $[\delta,3\delta]$ and earn at least $2(A-2)^2/(3\delta)$.
The replacement costs at most one additional price, proving the claim.

Now fix a deterministic partition hitting all three windows. The
distance between the middle and last hits lies in
$[59\delta/8,61\delta/8]$. There are at most seven gaps between them,
so one gap has length at least $\delta+3\delta/56$. Choose such a
gap deterministically. Its left endpoint $x$ has a predecessor in
the block because of the first hit. Moving $x$ right by any
$u\in[0,\delta/20]$ is feasible.

### Small probability of missing the improvement

Let $m_l,m_r$ be the two adjacent heights computed from $y$ before
the move, and put $D=m_l-m_r$. By the tangent inequality for the
convex function $(z,l)\mapsto z^2/l$, the increase is at least
$$
 2D[y(x+u)-y(x)]+u(m_r^2-m_l^2).
$$
On success both heights have magnitude at most $M=2(A+1)/\delta$.
Write $B_u=W(a+x+u)-W(a+x)$. The best gain from this move is at least
$$
 2|D|\sup_{0\le u\le\delta/20}
       \{\operatorname{sgn}(D)B_u-(T+M)u\} .
$$
Here $D$ is unconditionally normal with variance at least $2/T$
since both intervals are fixed and contained in the block. For
$0<\epsilon<1$, the probability of success with gain below
$\epsilon$ is at most
$$
 P(|D|<\sqrt\epsilon)+
 2P\left(\sup_{0\le u\le\delta/20}(B_u-(T+M)u)
                    \le\sqrt\epsilon/2\right)
 \le K\sqrt\epsilon .
$$
We took a union over both signs, without conditioning the increments
on the heights or on success. [`ListGap.jump_law`](../lean/HaarRisk/KnotListSmall.lean)
gives the variance bound for the normal density estimate. For the
second term put $t=\delta/20$, $b=T+M$ and let $\tau$ be the first
time $B_u-bu$ reaches $2z$ for $z>0$. If the supremum through $t$ is
at most $z$, then $\tau>t$. The first-passage transform, with
$e^{-\infty}=0$, gives
$$
 P(\tau>t)\le\frac{1-Ee^{-\tau}}{1-e^{-t}}
 =\frac{1-\exp[-2z(b+\sqrt{b^2+2})]}{1-e^{-t}}
 \le\frac{2z(b+\sqrt{b^2+2})}{1-e^{-t}} .
$$
[`ListGap.low_bound`](../lean/HaarRisk/KnotPassage.lean) applies this
with either sign of the Brownian increment. Thus $K\ge1$ can be chosen
independent of the deterministic partition. The missed window case has
no such failure.

### Counting the successful changes

Put $n=\lfloor L/T\rfloor$. By Chebyshev the probability of fewer
than $pn/2$ successes is at most $4/(p^2n)$. For a fixed candidate,
the events used to bound missed improvements are independent across
blocks. Hence the probability that some candidate has at least $pn/4$
such failures is at most
$$
 e^{CL}2^n(K\sqrt\epsilon)^{pn/4},
$$
provided $K\sqrt\epsilon<1$. Take
$\epsilon=K^{-2}\exp[-8(2TC+\log 2+1)/p]$. Since $L\le 2Tn$ for
$n\ge1$, this probability is at most $e^{-n}$. Outside the two
exceptional events every candidate admits gains of at least
$\epsilon$ on at least $pn/4$ blocks
([`ListGap.block_comparison`](../lean/HaarRisk/KnotList.lean)).

[`Free.gain`](../lean/HaarRisk/KnotFree.lean) combines all these
improvements in one partition. Process the blocks in any order.
Each change preserves all cuts outside that block's interior. Even if
a bin crosses several blocks, any later anchor insertion still costs at
most the price allowed for it, and the cuts needed for later moves are
unchanged. The total gain is at least $pn\epsilon/4$,
which gives (10) with
$$
 c_1=\frac{p}{8TK^2}e^{-8(\log 2+1)/p},\qquad c_2=16T/p .
$$

Finally all feasible prunings of a fixed tree use a subset of the
cuts in their common refinement, itself feasible. There are at most
$2^{L/\delta}$ such subsets. [`Free.tree_count`](../lean/HaarRisk/KnotTreeCount.lean)
allows any deterministic map giving one partition per feasible
pruning. Replacing $C$ by $C+(\log 2)/\delta$ proves the assertion
for trees.
