# The universal Brownian histogram constant

This supplements [the oracle limit](sharp-honest-oracle.md). All infima use
arbitrary **finite** partitions. There need not be a finite minimizer.

For a continuous path W on [0,T] let

    B(P) = sum h_i³/12,       Q(P) = sum (Δ_i W)²/h_i,
    V(P) = B(P)+Q(P).

Write A(T) for the expectation of the infimum for standard Brownian motion
and D(T) for the free version omitting the first and last Q charges (once
if there is only one piece). The constant C in the histogram theorem satisfies

    0.172709 < C < 0.238192 .

Both endpoints are **Computer-assisted**. The weaker range $0.11826<C<0.32509$ is **Lean**
([`sharpC_between`](../lean/BrownianRange/Main.lean), section 3a). Section 3k compares the
polygon at two times using the squared error left over from the
bin test of section 3j. Section 3i bounds the cost
of a normal shift by following how the endpoints of the maximizing chord
move with the curvature. It uses the contact law of section 3c, the slope
tests of sections 3f and 3g and the shift argument of section 3h.
Section 3b evaluates the chords
between contacts with an exponential smoother. [Section 3m](#3m-following-one-chain-of-hull-contacts)
integrates the savings from five levels of recursive parabolic splits.
[Section 3n](#3n-an-upper-estimate-for-the-long-gaps) sharpens the cubic cost for long gaps.
Sections 3d and 3e give the quartic rule and the minimum law used in
the recursion. Section 3a gives analytic bounds (**Lean** for the upper one, **Paper** for the lower one).
AI agents [reviewed the original sections 3a through 3h](../reviews/histogram-constants.md).
A further [independent AI review](../reviews/histogram-constants.md#independent-review-of-the-histogram-bounds)
covers sections 3i through 3k and the paired confidence limits.
It also covers the sharper noise estimate in section 3b and the arguments
in sections 3m and 3n. A [second AI review](../reviews/upper-constant-referee.md) checked these again, audited the
rounding and replayed the production meshes. The separate statistical
calculation in section 3l has not been reviewed.
No human has read this.

**Paper.** Sections 1, 2 and 4 give the scaling and boundary arguments,
a simpler upper bound and deterministic approximation estimates.
Section 3 derives a lower bound by sliding windows. The paired
confidence review also checks the use of the displacement estimate
in section 4. Sections 1 through 3 remain outside these reviews. For a related rule on Brownian bridge excursions see [parabolic-excursions.md](parabolic-excursions.md).

**Simulation.** The estimated cost is $C\approx0.220$. See also [the continuous-height
range calculation](constant-c.md#route-3-optimize-over-the-entire-range-of-each-cell),
which estimates both $C$ and the grid correction $c$. The [paired experiment](#paired-confidence-limits-without-extrapolation)
gives a 95% interval of $[0.21743,0.22216]$ under ideal sampling,
including time discretization and finite-horizon effects.
Neither endpoint above uses simulation. The [supporting-slope calculation](#3l-integrating-the-supporting-slopes)
gives a separate one-sided statistical upper endpoint of $0.237763$
under its stated random input model.

## 1. Existence, bounded boundary error and a scaling identity

**Lean.** Both A(T)/T and D(T)/T tend to the constant `sharpC` of the histogram theorem, and D(T)/T ≤ C ≤ A(T)/T
for every T>0 ([`sharpC_brownian`](../lean/BrownianC/Main.lean), [`sharpC_brownian_open`](../lean/BrownianC/Main.lean),
[`sharpC_bracket`](../lean/BrownianC/Main.lean)). The infima are over all finite partitions, and any Brownian motion may be used. The proof
for the free ends is simpler than the one below. Stretch the end bins into intervals of length S added on
both sides, let T tend to infinity and then S. The uniform bound on A(T)-D(T) is **Paper**.

Concatenation gives subadditivity of A. Cutting gives superadditivity of
D, since extra boundary pieces lose their Q charges and splitting decreases
B. Both are nonnegative and bounded above by 1+T³/12. Tiling with fixed
blocks and one remainder therefore gives limits inf A(T)/T and sup D(T)/T.

In fact **A(T)-D(T) is bounded uniformly in T**. For T≥4 take a measurable
free partition within 1 of its infimum (rational internal knots suffice).
Retain its knots in [1,T-1]. Repair each end up to the first retained knot
from that end. If there are no retained knots repair the entire path once.
A repaired length L≥1 contains an original piece of length at least
(L-2)_+, because there are no knots in the intervening interior. For
separate end repairs these credits come from disjoint pieces.

From the corresponding endpoint take floor(L)-1 unit steps and one last
step of length in [1,2). In coordinates from this end, the cost of the
step starting at integer j is bounded by

    U_j = 2/3 + sup_{0≤s≤2} |W(j+s)-W(j)|².

Use the time-reversed increment process at the right endpoint and extend
both beyond T if needed. Both have Brownian laws. The net repair cost is at most

    sum_{j=0}^{floor(L)-1} U_j - (L-2)_+³/12
    ≤ sum_{j≥0} (U_j-j)_+ + sup_{x≥1} [x²/2-(x-2)_+³/12].

The random series has finite expectation by the reflection principle
(or sum the identical marginal tail integrals using E U_0² < infinity).
This bound allows the repair length to depend on the entire path. All
remaining charges were already paid. Taking expectations proves the claim.
In particular for some finite K and all T,

    D(T)/T ≤ C = lim A(T)/T ≤ A(T)/T,     A(T)-D(T) ≤ K.

This controls the order of boundary effects. It does not imply that the
two finite-size biases cancel in their midpoint.

**Cost shares.** (**Lean** for the local model on a mesh, [`cost_shares`](../lean/SharpRisk/Shares.lean). **Paper** for samples.) For any b>0 the limiting expected minimum per time of
bB+Q equals b^(1/3) C, by changing the time unit to b^(-1/3) and using
Brownian scaling. For any sequence of partitions with E V/T→C, testing
them in the b problem gives

    b^(1/3) C ≤ liminf [E V/T + (b-1) E B/T].

Taking b down to 1 from above and up to 1 from below squeezes E B/T
to C/3, hence E Q/T→2C/3. This applies to either boundary convention. It
also holds directly for the histogram oracle after multiplying its
approximation error by b in the local limit proof. The derivative a in
that proof becomes sqrt(b) a. The shares refer to expected costs, not to
the number of bins.

## 2. A constructive upper bound via Brownian bridge zeros

On [0,T] subtract the endpoint chord of W. In rescaled time on [0,1]
the residual divided by sqrt(T) is a standard bridge. Place knots only
at its zeros. Every chord then has the same slope W(T)/T, so Q is
W(T)²/T with expectation 1, no matter how many such knots we add.

Approach the full zero set with finite nested subsets dense in it. The
sum of cubed relative lengths decreases to the sum of cubed excursion
lengths. To see this, write the sum as the integral over three independent
uniform times of the indicator that all three lie in one piece. Almost
surely the zero set has zero Lebesgue measure by Fubini. Monotone limits
of these indicators give the claim. This is a pathwise competitor bound
on the infimum, so no measurable choice of the dense subsets is needed.

For 0<s<t<1 the probability that the bridge has no zero between s and t is

    p(s,t) = (2/π) asin sqrt(s(1-t)/(t(1-s))).

Indeed the bridge has the law (1-u)W(u/(1-u)); by reflection the
probability for Brownian motion between times a<b is
P(sqrt(a)|Z_1| > sqrt(b-a)|Z_2|) for independent standard normals,
giving the formula by rotational symmetry. Equivalently

    p(s,t) = integral_{0<g<s, t<d<1} dg dd /
             [2π sqrt(g(1-d)) (d-g)^(3/2)].

Differentiate in s and integrate in d to check the identity, using
p(0,t)=0. Integrating over the min and max of three uniforms, or
interchanging integrals, gives the expected sum of cubes as

    integral_{0<g<d<1} (d-g)^(3/2) / [2π sqrt(g(1-d))] dg dd
      = (1/2) integral_0^1 u^(3/2) du = 1/5.

Consequently A(T)/T ≤ 1/T + T²/60. Minimize at T³=30 to get the upper
bound. The improvement over deterministic equal spacing is a factor
5^(-1/3) in this bound alone.

## 3. A deterministic lower bound from sliding windows

Fix r,t>0 and L=2r+t. Slide a window [x,x+L] inside [0,T]. Let G_x be
the distance between the vertical ranges of W on its first and last
r units, zero if they overlap. Set λ=9r²/32. If both strips contain
knots, the polygonal interpolant of W at the knots has derivative p
satisfying G_x² ≤ L integral_window p² by Cauchy-Schwarz. Thus

    integral_0^{T-L} min(G_x²/L², λ) dx
        ≤ Q + 2λ sum_i (h_i-r)_+ ≤ Q+B.

The first bound uses Fubini and the measure of starts whose first or
last strip lies in a single gap. The second uses
max_h (h-r)_+/h³ = 4/(27r²). This holds simultaneously for all pinned
partitions. Take infimum and expectation, divide by T, send T to infinity.

By reversing the left strip from its inner endpoint, taking the independent
middle increment and reflecting the right strip as appropriate, G_x has law

    (sqrt(t) |Z_0| - sqrt(r)(|Z_1|+|Z_2|))_+

for independent standard normals. The sign of the middle increment
determines which one-sided maxima are needed. Conditional on that increment,
both maxima have the half-normal law by reflection. Integrate the survival
probability over v in [0,λ]. Jensen applied to the convex Gaussian upper
tail on positive arguments gives

    C ≥ integral_0^λ 2 Φbar((L sqrt(v)+2 sqrt(2r/π))/sqrt(t)) dv.

**Computer-assisted.** With r=0.78, t=7.6 the right side exceeds 0.030004. The integrand is
convex as a decreasing convex function of a concave function. Thus
midpoint quadrature underestimates it. [Rational arithmetic](../sim/brownian_lower.py)
checks 128 midpoints with upward-rounded square roots and an integrated
even Taylor polynomial majorizing exp(-x²/2). It uses π>3.14159265.

## 3a. Two bounds from smoothing the path

**Lean** for $0.11826<C<0.32509$ ([`sharpC_between`](../lean/BrownianRange/Main.lean)). The [last part of this section](#what-lean-proves) says how that proof differs.
**Paper** for the two closed forms. The lower bound had one independent AI referee and the upper bound had two. [Reports](../reviews/histogram-constants.md). No human has read this. The bounds are analytic.

**Proposition.** For standard Brownian motion, with finite partitions and the costs above,
$$
  0.11826 < \left(\frac{27}{4096\,KJ}\right)^{1/3}
  \le C \le \frac34\left(\frac{\log^2 2+\pi^2/12}{16}\right)^{1/3}
  < 0.32509 .
$$

Here $\lambda=33/40$,
$$
 K=32/7+1/2-\pi^2/12,\qquad
 J=\frac{12}{\lambda}\int_0^1\frac{p^2(1-p)^2}{1-\lambda(p^2+(1-p)^2)}\,dp .
$$

The same smoothing problem works in both directions. For a lower bound, the polygon through the knots must approximate the path if the bins are short. For an upper bound, take an exponential smoother and put knots wherever it meets the path.

The smoothing problem itself is solved in [Kabluchko and Lifshits (2015)](https://arxiv.org/abs/1506.08369). They minimize $\int_0^T(f-W)^2+f'^2$ over all smooth enough $f$, given the path. The mean minimum per unit of time tends to $\frac12$ (Theorem 3.1 and (18), p. 12), and with the weight $b^2$ on the first term to $b/2$ (Remark 3.4, p. 13, and a short integral). The minimizer is close to the exponential smoother ((7), p. 7). They have no partitions, and no bounds on $C$.

### Lower bound

For a partition let $v$ interpolate $W$ at its knots. Then $Q=\int v'^2$. Write $D_v=\int_0^T(W-v)^2$. For any $b>0$, even if $v$ is chosen after seeing the path,
$$
 \mathbb E(Q+b^2 D_v)\ \ge\ \sum_{j\ge1}\frac{b^2}{b^2+(j\pi/T)^2}
 = bT/2+O(1).
$$
Indeed, expand in orthonormal cosines. At frequency $k=j\pi/T$ the Brownian coefficient has second moment $1/k^2$ by integration by parts against the sine. Minimize $k^2 v_j^2+b^2(W_j-v_j)^2$ separately, and compare the decreasing sum with its integral.

It suffices to find a constant $D$ such that, for every $b>0$,
$$
 \mathbb E D_v\le b^{-2}\mathbb E B+D b^2 T .\tag{*}
$$
Indeed, take partitions within 1 of the optimum, chosen measurably using rational internal knots. Divide by $T$ and pass to the limit. Then $C\ge b/2-Db^4$. Optimizing at $b^3=1/(8D)$ gives $C^3\ge27/(4096D)$.

We prove (*) with $D=KJ$. At a deterministic time $t$, let $u,w$ be the distances back and forward to the ends of its bin. Extend $W$ to the line. The paths $X(s)=W(t-s)-W(t)$ and $Y(s)=W(t+s)-W(t)$, $s\ge0$, are independent Brownian motions. Write
$$
 A_X(d)=\sup_{s\ge0}(X(s)-ds),\quad F_X(d)=A_X(d)^2 .
$$
Let $H>0$, $0<d<H$, $l=u+w$, $p=w/l$, $k=p(1-p)$ and $S=p^2+(1-p)^2$. The positive part of $v(t)-W(t)$ is at most
$$
 p A_X(d)+(1-p) A_Y(H-d)+Hlk
 \le \sqrt{\frac{F_X(d)+F_Y(H-d)}{\lambda}+\frac{H^2 l^2 k^2}{1-\lambda S}}.
$$
Use Cauchy–Schwarz with unit vector $(\sqrt\lambda\,p,\sqrt\lambda\,(1-p),\sqrt{1-\lambda S})$. The estimate holds simultaneously for all $u,w$. Write $M_+$ for the infimum of $F_X(d)+F_Y(H-d)$ over $d$. For the negative part define $M_-$ in the same way with $-X,-Y$. Thus
$$
 (v(t)-W(t))^2\le \frac{\max(M_+,M_-)}{\lambda}+\frac{H^2 l^2 k^2}{1-\lambda S}.
$$
We can vary the charge in the last term with the position in the bin. Its integral over all bins is exactly $\lambda J H^2 B$. The choice $\lambda<1$ reduces the charge near bin ends.

To compute the mean of the infimum, $F_X$ is decreasing, convex and locally absolutely continuous. Put $Z_X(d)=-F_X'(d)$, using the right derivative for measurability. The identity
$$
 \inf_{0<d<H}\{F_X(d)+F_Y(H-d)\}
 =F_X(H)+F_Y(H)+\int_0^H\min\{Z_X(d),Z_Y(H-d)\}\,dd
$$
follows by writing the two decreases as integrals. The smaller derivative magnitude switches from the $Y$ term to the $X$ term at the minimum, since $Z_X$ is decreasing and $Z_Y(H-d)$ increasing.

By Brownian scaling $Z_X(d)$ has law $d^{-3}Z$ at each fixed $d$, where $Z=2M\tau$ for the maximum $M$ of $X(s)-s$ and its time $\tau$. The maximum is unique almost surely, and maximizers for nearby positive drifts stay in a common compact interval, giving the derivative. For independent copies $Z_1,Z_2$, Tonelli thus reduces the integral in expectation to the mean of
$$
 \int_0^H\min\{Z_1/d^3,Z_2/(H-d)^3\}\,dd
 =\frac{(Z_1^{1/3}+Z_2^{1/3})^3-Z_1-Z_2}{2H^2}.
$$
Only the one-time laws are used. The two derivatives need not be constant multiples of $d^{-3}$ along a path.

Here $M$ is exponential of rate 2 and
$$
 \mathbb E Z^p
 =2^{-p}\frac{\Gamma(2+p)\Gamma(1+3p)}{\Gamma(2+2p)},\qquad p\ge0 .
$$
For details, the joint density in $m,s>0$ is twice the first passage density
$m\exp(-(m+s)^2/(2s))/\sqrt{2\pi s^3}$ of drift $-1$ to $m$ (reflection and exponential tilting). To see the factor two, integrate a bounded continuous test function of $m$ and its first passage time over $(M-\varepsilon,M)\cap(0,\infty)$ and divide by $\varepsilon$. On each path this tends to the test function at $(M,\tau)$. At first passage the chance of a further maximum below $\varepsilon$ is $1-e^{-2\varepsilon}$ by the strong Markov property. This gives the density by dominated convergence. Substitution $m=xs$ in its moment integral gives the displayed formula by the gamma and beta integrals and duplication.

In particular $\mathbb E Z^{1/3}\mathbb E Z^{2/3}=3/7$. Thus $\mathbb E M_\pm=(1+3\cdot3/7)/H^2=16/(7H^2)$ for each sign.

To deduct the overlap of the two signs, use Brownian time inversion $\widetilde X(s)=sX(1/s)$ and likewise for $Y$. The resulting processes are independent Brownian motions by their covariances. If $M_+\le x^2$, $x>0$, the minimizing drift has $A_X(d)\le x$ and $A_Y(H-d)\le x$. It exists since both zero-drift suprema are infinite. Inverting the inequalities gives
$$
 A_{\widetilde X}(x)+A_{\widetilde Y}(x)\le H .
$$
Apply the same implication for the other sign. At each fixed $x$, the four inverted maxima have the joint law of $(P,Q,R,S')/x$ where $(P,R)=(A_X(1),A_{-X}(1))$ and $(Q,S')$ is an independent copy. Integrating the joint tail gives
$$
 H^2\mathbb E\min(M_+,M_-)\ge\mathbb E\min((P+Q)^2,(R+S')^2).
$$

Each marginal is exponential of rate two. For fixed $Q,S'$ the chance of exceeding two thresholds simultaneously is at least the positive part of the sum of the marginal probabilities minus one. All these bounds are attained together by taking $P=-\log U/2$, $R=-\log(1-U)/2$ with $U$ uniform. This replacement can therefore only reduce the expectation. Repeat on the other side with an independent uniform. The smaller sum is the one using $u,v$ when $u+v\ge1$, so the resulting expectation is
$$
 \frac12\int_{u+v\ge1,\ 0<u,v<1}(\log u+\log v)^2\,du\,dv
 =\frac{\pi^2}{12}-\frac12.
$$
Each log square integrates to $1/4$. For the product subtract the integral on the complementary triangle from one, differentiating $\Gamma(a)\Gamma(b)/\Gamma(1+a+b)$ in both parameters at $a=b=1$.

Consequently $\mathbb E\max(M_+,M_-)\le K/H^2$. Integrate and choose $\lambda J H^2=b^{-2}$ to get (*). For the [arithmetic check](../sim/constc/bound.py), polynomial division and $y=2p-1$ give
$$
 \lambda J/12=\frac1{12\lambda}-\frac{1-\lambda}{4\lambda^2}
 +\frac{(1-\lambda)^2}{4\lambda^2}\frac{2}{2-\lambda}
 \sum_{j\ge0}\frac{(\lambda/(2-\lambda))^j}{2j+1}.
$$
After twenty terms bound the remaining denominators below by 41.

### Upper bound

On the whole line let $g$ be the convolution of $W$ with $e^{-|x|/h}/(2h)$, $h>0$. On $[0,T]$ take the zero set of $R=W-g$ and both endpoints. As in section 2 use increasing finite subsets dense in the zero set. For the **free** cost every charged chord joins points of $g$, so by Cauchy–Schwarz $Q_{\rm free}\le\int_0^T g'^2$. The free and pinned limits agree by section 1.

Here $g'$ is white noise convolved with the same kernel, so $\mathbb E g'^2=1/(4h)$. The residual is white noise convolved with $\operatorname{sgn}(x)e^{-|x|/h}/2$, by integration by parts. Thus $R$ is stationary Gaussian, with variance $h/4$ and correlation $(1-z)e^{-z}$ at separation $hz$. For $z\ge0$ this is at most $e^{-2z}$.

By Slepian's inequality the chance of staying on one side of zero over an interval of length $hz$ is at most that for a stationary Ornstein–Uhlenbeck process of correlation $e^{-2z}$ in scaled time. Compare $2R/\sqrt h$ to the unit-variance process on nested finite grids with dense union. Take each sign separately. Allowing zero contacts only enlarges the event. The comparison process has the representation $e^{-2z}B(e^{4z})$ with $B$ a standard Brownian motion. By reflection its probability of keeping either sign from 0 to $z$ is $(2/\pi)\arcsin(e^{-2z})$.

On each gap $I$, $|I|^3/12=\frac12\int_{s<t\,\in I}(t-s)\,ds\,dt$. At separation $v$ the normalized length of available starts is $(1-v/T)_+\le 1$. Thus the limiting expected cubic cost per time is at most
$$
 h^2 D,\qquad D=\frac1\pi\int_0^\infty z\arcsin(e^{-2z})\,dz
 =\frac1{8\pi}\int_0^{\pi/2}\log^2(\sin x)\,dx
 =\frac{\log^2 2+\pi^2/12}{16}.
$$
The first equality of integrals follows by exchanging the order of integration, and the last evaluation by differentiating the beta integral for $\sin^p x$ twice at $p=0$. Minimize $1/(4h)+h^2D$ at $h^3=1/(8D)$. This proves the upper bound.

### What Lean proves

**Lean.** $0.11826<C<0.32509$ ([`sharpC_between`](../lean/BrownianRange/Main.lean)). Both halves come from a general statement with free parameters, [`lower_bound`](../lean/BrownianRange/Lower.lean) and [`upper_bound`](../lean/BrownianRange/Upper.lean). They use the smoother on $[0,T]$ in place of the whole line.

**Upper bound.** The rule is the one above. The interval is cut into short cells, and each cell with a zero of $R$ gives one knot ([`open_upper`](../lean/BrownianRange/Knots.lean)). On $[0,T]$ the correlation of $R$ is still at most $e^{-2z}$, with no boundary terms ([`resid_corr`](../lean/BrownianRange/NoZero.lean)). [Slepian's inequality](../lean/BrownianRange/Slepian.lean) is proved for the event that all coordinates are positive. Move the covariance in small steps. In each step two coordinates trade separate noise for common noise, and $P(A)P(B)\le\min(P(A),P(B))$ for nested half-lines $A$ and $B$. The integral $\int_0^\infty z\arcsin(e^{-2z})\,dz$ is bounded by twenty terms of the arcsine series, with the rest of the mass put on the next power. Its closed form is not in Lean.

**Lower bound.** The mean of the larger sign is the one above. These steps differ.

* There is no cosine expansion. Let $g$ be the smoothed path, $p=g'$ and $v$ the polygon through the knots. Then $\int v'^2\ge\int(2pv'-p^2)$. Integrate by parts and complete the square in $v-W$. This gives a bound for each path, and its mean is at least $bT/2$ minus the price of the distance from $W$ to $v$ ([`pin_lower`](../lean/BrownianRange/Certificate.lean), [`base_mean`](../lean/BrownianRange/Mean.lean)).
* The drifts $d$ run over a finite grid. Then $F_X$ needs no derivative: the least of a decreasing and an increasing convex sequence is bounded by a sum of minima of their steps ([`split_sum`](../lean/BrownianRange/SplitSum.lean)).
* The joint law of $M$ and $\tau$ is replaced by an upper bound for increasing functions of $2M\tau$, which is all that is used ([`peak_mean`](../lean/BrownianRange/Peak.lean)). Let $T_m$ be the first time $X(s)-ds$ reaches $m$. On a time grid the Markov property at the first crossing shows that the maximum lies in $(m,m+\varepsilon)$ with chance at most $1-e^{-2d\varepsilon}$, whatever the crossing time is ([`hits_step`](../lean/BrownianRange/Crossing.lean)). Also $2mT_m\ge2m(m-A_X(d'))/(d'-d)$ for $d'>d$, so no maximizer is needed. Integrate over $m$ and let $\varepsilon\to0$.
* The density of $T_m$ comes from its Laplace transform ([`pass_law`](../lean/BrownianRange/Passage.lean)). The product of moments $3/7$ is [`peak_product`](../lean/BrownianRange/PeakLaw.lean), and the mean $16/(7H^2)$, up to the grid error, is [`best_mean`](../lean/BrownianRange/OneSign.lean).
* **No time inversion** for the overlap of the signs. If $M_+\le x^2$ then some $d$ has $A_X(d)\le x$ and $A_Y(H-d)\le x$. Both maxima decrease in the drift. So given $Y$ only the largest $d$ with $A_Y(H-d)\le x$ matters, and only the tail of $A_X$ at this one $d$ is needed. The two Fréchet bounds are then the ones above ([`both_mean`](../lean/BrownianRange/Signs.lean)), and so is the integral $\pi^2/12-1/2$ ([`overlap_int`](../lean/BrownianRange/Overlap.lean)).
* The charge is a polynomial of degree 7 in $k$ above $k^2/(1-\lambda S)$. The difference is $k(1-4k)$ times a square, by the choice of the polynomial ([`sharpC_gt`](../lean/BrownianRange/LowerNumber.lean)). The grid has $10^{12}$ points.

## 3b. The cost between successive contacts

**Computer-assisted.** The unrefined construction gives $C<0.272329$.
AI agents [reviewed the original argument and moment bounds](../reviews/histogram-constants.md).
An independent AI agent [checked the sharper odd tilt](../reviews/histogram-constants.md#partial-review-of-the-upper-bound)
and its implementation, and a [second AI review](../reviews/upper-constant-referee.md) replayed the numbers. No human has read this. The [interval calculation](../sim/constc/excursion.py) checks the Gaussian moment bound and the final one-dimensional integrals.

Use the same exponential smoother as in section 3a. That argument overpays twice. It bounds gap lengths by comparison with another process, and charges the energy of the entire smoother even though only its chords are used. We can compute both costs from the law of the gap containing a fixed time.

### A stationary process and one gap

Start at scale $h=1$. Write $R=W-g$ and $U=-g'$. In law this stationary Gaussian pair solves
$$
 dU=R\,dt,\qquad dR=dB-(2R+U)\,dt
$$
for a Brownian motion $B$ in the forward filtration. Indeed $U'=R$ by the smoothing equation and the convolution kernels give independent $U_0,R_0$ of variance $1/4$. The stationary solution of the displayed stable system has the same covariance matrix at zero (by the covariance equation), and covariance $(1+|t|)e^{-|t|}/4$ for $U$, as does the convolution. This identifies the process and its derivative. The driving noise $B$ here need not be the original $W$. Time reversal changes the sign of $U$ if $R$ is kept fixed, by the same covariances.

Write $L$ for the length of the gap of $\{R=0\}$ containing zero, and $\bar U$ for the mean of $U$ over this gap. Both ends are finite by the persistence estimate of section 3a. Put
$$ b=\mathbb E L^2/12,\qquad q=\mathbb E\bar U^2. $$
Over every complete gap the noise of the chord equals the integral of the squared gap mean. End gaps have free noise and truncating a gap only lowers its cubic cost per time. Thus stationarity, finite approximation as in section 2 and Brownian rescaling give
$$ C\le h^2 b+q/h,\qquad C\le 3(bq^2/4)^{1/3}. $$
For the finite approximation, charged chords cost at most $\int g'^2$ in total. Their contributions on each fixed complete gap converge to the chord cost. The rest is bounded by the energy outside finitely many such gaps between the first and last hits, arbitrarily small since the zero set is null by Fubini. The two boundary chords are free.

### The exact weight

For a standard positive Brownian excursion $e$ of duration one put
$$
 A=\int_0^1 e,\quad V=\int_0^1 e^2,\quad Z(s)=\int_0^s e-A/2,\quad
 D=\int_0^1 Z,\quad J=\int_0^1(Z-D)^2 .
$$
The law of $L$ and of $|R|$ in its gap, rescaled in time and height to unit Brownian scale, is
$$
 \frac{dt}{\pi\sqrt t}\,w(t,e)\,\mathbb P_{\rm exc}(de),\qquad
 w(t,e)=\frac{e^t}{\sqrt{1+t/4}}\exp\left(-t^2 V-\frac{t^3}2 A^2
 -\frac{t^4}2\left[J+\frac{D^2}{1+t/4}\right]\right).
 \tag{1}
$$
Moreover
$$
 \mathbb E(\bar U^2\mid t,e)=\frac1{4+t}+\frac{t^3 D^2}{(1+t/4)^2}.\tag{2}
$$

**Derivation.** Conditional on $R_0=x>0,U_0=y$ the two halves are independent by the Markov property. Stop each on first hitting zero. Compare to independent Brownian paths from $x$ using Girsanov. On a forward half of length $v$ the log likelihood relative to Brownian motion, with $U$ recovered by integration, is
$$
 -\int(2R+U)\,dR-\tfrac12\int(2R+U)^2
 = x^2+v+xy-\int R^2+y^2-U_v^2-\tfrac12\int U^2 .
$$
This follows by Itô's formula. Localize first at bounded times and bounded coordinates, and exhaust the stopped paths by these events. On the backward half start with $-y$. Multiplying by the initial density $2e^{-2x^2-2y^2}/\pi$ cancels all terms at zero. With lengths $s,t-s$ the remaining exponent is
$$
 t-\int R^2-U_{\rm left}^2-U_{\rm right}^2-\tfrac12\int U^2 .
$$
Both integrals now cover the entire gap. For fixed gap path replace $y$ by the average $m$ of the two endpoint values of $U$ (Jacobian one). Thus $U=m+t^{3/2}Z$ on the rescaled gap. Completing the square in $m$ gives the factor $\sqrt{2\pi/(4+t)}$, the exponential in (1) and a conditional Gaussian gap mean with variance $1/(4+t)$ and mean $t^{3/2}D/(1+t/4)$. A negative gap reverses this mean.

For the two Brownian reference paths the first-passage densities are $f_s(x)=xe^{-x^2/(2s)}/\sqrt{2\pi s^3}$ and $f_{t-s}(x)$. Their product integrates over $x>0$ to $1/(2\sqrt{2\pi}\,t^{3/2})$. Normalized, their joined path is a duration-$t$ Brownian excursion. Indeed the product normalized in $x$ is its Maxwell density at $s$ (the norm of a three-dimensional Brownian bridge), and the two conditional halves have the first-passage bridge laws. This last fact follows by using the killed Brownian transition density between interior times and taking the two endpoints down to zero, since the inward endpoint derivative of the killed kernel is $2f_s(x)$. Integrating $s$ from 0 to $t$, including both signs and the Gaussian factor above, yields (1). The measure has mass one, and conditional on the duration and rescaled excursion the observation time is uniform in the gap.

### Noise

Under the conditional excursion law in (1), $D=\int_0^1(1/2-s)e(s)\,ds$ is centered by time reversal. Its second moment is at most
$$
 \min\left\{\frac1{720},\frac1{24t^2}\right\}.
$$
Here is a justification of the Gaussian variance comparison used here. Start with a scalar Brownian bridge from $\varepsilon$ to $\varepsilon$ and condition it to be positive, then let $\varepsilon\downarrow0$. Tilt by the exponential in (1). All the subtracted terms are positive semidefinite quadratic forms. Keeping only $t^2V$ gives a Gaussian reference with covariance $K_{\sqrt2t}=(-d^2/ds^2+2t^2)^{-1}$ with Dirichlet boundary conditions. The remaining factor and positivity restriction are log-concave. By the Brascamp–Lieb variance inequality, the variance of the linear functional is bounded by that under this Gaussian reference. To apply the finite-dimensional result, impose positivity on nested finite grids and approximate the remaining squares by positive weighted Riemann sums of squares of linear forms. For instance use $\int Z^2-(\int Z)^2$ with weights summing to one for $J$. Use grids and weights symmetric under time reversal to preserve centering. Convex constraints follow by smooth convex penalties. Take limits by continuity and domination for fixed $\varepsilon$. Positive bridges converge to excursion as in [the excursion note](parabolic-excursions.md), and the tilt is bounded and continuous for fixed $t$. Use lower semicontinuity for the second moment, with mean zero throughout. Finally bound the covariance first by $K_0$ and then by $(2t^2)^{-1}I$. The quadratic forms on $1/2-s$ are $1/720$ and $1/(24t^2)$ respectively.

After averaging (2) over excursions at fixed length, the second estimate gives $\mathbb E(\bar U^2\mid L=t)\le1/4$. With $f(t)=\mathbb E_{\rm exc} w(t,e)$, using the first estimate on $[0,4]$ yields
$$
 q\le\frac14-\int_0^4\left(\frac14-\frac1{4+t}-\frac{t^3}{720(1+t/4)^2}\right)\frac{f(t)}{\pi\sqrt t}\,dt .\tag{3}
$$

### A lower estimate for the weight

For $0<t\le4$ put $\eta(t)=0.840+0.096t$ and $x=t\sqrt{2+t\eta(t)}$. Tilt the excursion law by $\exp(-x^2 V/2)$ and denote the resulting expectation by $\mathbb E_x$. The three-dimensional bridge representation gives the norm of three independent centered Gaussian bridges of covariance $K_x=(-d^2/ds^2+x^2)^{-1}$ with Dirichlet endpoints. The normalizing integral is $(x/\sinh x)^{3/2}$ by the sine eigenvalues and Euler's product. Write $G=K_0$. Since $(Ge)'=D-Z$, integration by parts gives $J=\langle e,Ge\rangle$. With $l=\min(s,u)$ and $v=1-\max(s,u)$ the kernel of the quadratic form $A^2+tJ+tD^2/(1+t/4)$ is
$$
 1+tG(s,u)+\frac{t(1/2-s)(1/2-u)}{1+t/4}
 =\frac{(2+tl)(2+tv)}{4+t}.
$$
Thus for any upper bound $M$ on the tilted mean of this form, Jensen applied to the remaining exponential in (1) gives
$$
 f(t)\ge \frac{(x/\sinh x)^{3/2}}{\sqrt{1+t/4}}\,
 \exp\left(t+\frac{t^3}2\left[\eta(t)\frac{3(x\coth x-1)}{2x^2}-M\right]\right).
 \tag{4}
$$
Here $\mathbb E_x V=3\operatorname{tr}K_x=3(x\coth x-1)/(2x^2)$ by integration of the diagonal.

Put $S(y)=\sinh(xy)/x$, with $S(y)=y$ at $x=0$. Then $K_x(s,u)=S(l)S(v)/S(1)$. Write $\sigma(s)=\sqrt{K_x(s,s)}$ and $\rho=K_x(s,u)/(\sigma(s)\sigma(u))$ at interior times. Put $z=1-8/(3\pi)$,
$\beta=4/(3\pi)$, $\gamma=1/(15\pi)$ and $\delta=1/(70\pi)$. Then
$$
 \mathbb E_x[e(s)e(u)]\le P_x(s,u)
 :=\sigma(s)\sigma(u)\left[8/\pi+\beta\rho^2+\gamma\rho^4+\delta\rho^6
 +(3z-\beta-\gamma-\delta)\rho^8\right].
$$
Indeed, for a standard Gaussian triple $N$ put $R=|N|^2$. The mean of $\sqrt R$
is $\sqrt{8/\pi}$ and its variance is $3z$. In the covariance, the degree-$j$
Hermite projection contributes its squared norm times $\rho^j$.
Only even degrees occur. By rotation invariance the projection of $\sqrt R$
in degree $2i$ is proportional to the monic polynomial of degree $i$ in
$R$ orthogonal to lower powers. For $i=1,2,3$ these polynomials are
$$
 R-3,\qquad R^2-10R+15,\qquad R^3-21R^2+105R-105 .
$$
Their squared norms are $6,120,5040$ and their inner products with
$\sqrt R$ are $\sqrt{8/\pi}$ times $1,-1,3$, respectively. All these
identities follow from $\mathbb E R^r=2^r\Gamma(r+3/2)/\Gamma(3/2)$.
This gives $\beta,\gamma,\delta$. Bound the other terms by
$\rho^j\le\rho^8$ for $j\ge8$. Keeping just degree two gives the lower
covariance bound $\beta\sigma(s)\sigma(u)\rho^2$. We may therefore take
$$
 M=\frac{4A_x+2tB_x+t^2D_x}{4+t},\qquad
 (A_x,B_x,D_x)=\int_{[0,1]^2}P_x(s,u)\,(1,l+v,lv)\,ds\,du .
 \tag{4a}
$$

Each of these three integrals is convex in $x^2$. The diagonal of $K_x$ is log-convex in $x^2$ by the sine expansion and $1/y=\int_0^\infty e^{-ry}\,dr$. For $s\le u$, $\rho^2$ is the product of $S(s)/S(u)$ and $S(1-u)/S(1-s)$. Each ratio $S(b)/S(c)$ with $0<b\le c$ is log-convex in $x^2$ by Euler's product, since
$\log(1+\alpha x^2)-\log(1+\beta x^2)$ is convex in $x^2$ for $0\le\alpha\le\beta$. This proves convexity of $P_x$ and the integrals. Between tabulated values of $x^2$, linearly interpolate the upper bounds.

For the table, split the unit interval at $j^2/(2m^2)$ for $0\le j\le m$ and the reflected points, with $m=256$. On distinct cells in the order $s<u$, use
$$
 \sigma(s)\sigma(u)\rho^2=H(s)H(1-u),\qquad
 H(y)=\sqrt{\frac{S(y)^3}{S(1-y)S(1)}} .
$$
For $\rho^{2i}$, $1\le i\le4$, use $H_{2i}(y)=H(y)(S(y)/S(1-y))^{i-1}$. Thus each rectangle needs only the integrals of $\sigma,H_2,H_4,H_6,H_8$ against $1,y$ on a cell or its reflection. The function $\sigma$ is concave since its square is concave. Bound its weighted integral by the weight mass times its value at the weighted mean. The functions $H_{2i}$ are products of positive increasing convex factors, so integrate their secants as upper bounds. In particular $S(1-y)^{-a}$ is log-convex for $a>0$. The cell ending at one never needs the singular factors. For a pair of points in the same cell use $P_x\le3\sigma(s)\sigma(u)$ and replace $l,v$ by $s,1-u$, both upper bounds. This again gives products of one-dimensional integrals. Reflection and prefix sums suffice to add all the rectangles.

### A sharper bound for the noise

Keep the large-$t$ estimate from Brascamp–Lieb. For $0<t\le4$ we replace $1/720$ in (3) by a smaller upper bound on $\mathbb E(D^2\mid L=t)$. Start from the excursion tilted only by $\exp(-t^2 V)$, the norm of three centered Gaussian bridges of covariance $K_x$ with $x=\sqrt2t$. Write $\mathbb E_x$ for this expectation. The extra terms in the tilt split under time reversal. Write $e=e_++e_-$, where $e_\pm(s)=(e(s)\pm e(1-s))/2$. Then $A$ depends only on $e_+$, and $D$ only on $e_-$. Since $G$ commutes with reversal, the remaining factor in (1) is $\exp(-P_+-P_-)$, where
$$
 P_+=\tfrac12t^3 A^2+\tfrac12t^4\langle e_+,Ge_+\rangle,\qquad
 P_-=\tfrac12t^4\left(\langle e_-,Ge_-\rangle+\frac{D^2}{1+t/4}\right).
$$

**The even tilt.** Multiplication by $\exp(-P_+)$ and renormalization can only decrease the expectations of $D^2$ and $\|e_-\|_2^2$. To see this, start from a scalar Brownian bridge from $\varepsilon$ to $\varepsilon$, tilted by $\exp(-t^2 V)$. Use symmetric finite grids including the midpoint and impose positivity on the grid. Before imposing positivity, the even and odd parts are independent Gaussian processes. On the half-grid their densities have positive nearest-neighbor couplings, as is seen by adding the quadratic exponents from the two reflected halves of the Gaussian bridge. Indeed the OU transition between consecutive values $u,v$ a distance $\delta$ apart contributes $xuv/\sinh(x\delta)$ to the log density apart from terms in a single variable.

Put $r=|e_-|$. The joint density of $(e_+,r)$ on the half-grid is log-supermodular. For $e_+$ this follows from the positive couplings. For $r$ summing the signs on the odd chain, which has zero endpoints, replaces each interaction by a factor $\cosh(c_i r_i r_{i+1})$, $c_i>0$, whose logarithm has nonnegative mixed derivative. The constraints $e_+\ge r$ preserve log-supermodularity since their support is closed under coordinatewise minima and maxima. Thus increasing functions of $(e_+,r)$ have nonnegative covariance by FKG.

Conditional on these magnitudes and the even part, the sign correlation between two odd coordinates is the product of the intervening $\tanh(c_i r_i r_{i+1})$. Indeed adjacent sign products are independent under the chain weight. The half-interval representation $D=2\int_0^{1/2}(1/2-s)e_-(s)\,ds$ has nonnegative weights. The conditional expectation of its squared Riemann sum is therefore increasing in $r$, as is the sum for $\|e_-\|_2^2$. The factor $\exp(-P_+)$ is decreasing in $e_+$ since $G$ is nonnegative. FKG proves the assertion for the sums. Take nested dense grids and positive symmetric quadrature weights. Continuity and Gaussian moment bounds justify the limit at fixed $\varepsilon$. The positive bridges converge to excursion with uniformly bounded moments of the supremum as $\varepsilon\downarrow0$. Indeed, by the killed heat kernel they are three-dimensional Bessel bridges, hence mixtures of norms of Gaussian bridges with endpoint vectors of norm $\varepsilon$. The bounded tilts have positive limiting normalizers.

**The odd tilt.** Nonnegative covariance and reflection symmetry give
$$
 \mathbb E_x\|e_-\|_2^2\le
 \tfrac12\int_0^1\operatorname{Var}_x e(s)\,ds
 =\tfrac{3z}2\operatorname{tr}K_x .
$$
Let $d$ bound $\mathbb E_xD^2$ from above. Both estimates still hold
after the even tilt. Apply the factor involving $D^2$ in $P_-$ last.
Under any probability law, tilting by $\exp(-aD^2)$ for $a\ge0$
can only decrease the mean of $D^2$ by the opposite monotonicities.
For the remaining factor $\exp(-t^4\langle e_-,Ge_-\rangle/2)$
bound it by one in the numerator and use Jensen in the denominator.
On odd functions the norm of $G$ is $1/(4\pi^2)$ by the sine expansion, so
$$
 \mathbb E(D^2\mid L=t)\le
 d\,\exp\left(\frac{3z t^4\operatorname{tr}K_x}{16\pi^2}\right).
$$

**Calculating $d$.** Put $b(s)=1/2-s$, $I=[0,1/2]$ and
$(c_1,c_2,c_3,c_4)=(\beta,\gamma,\delta,3z-\beta-\gamma-\delta)$.
On $I^2$ the difference of the covariances at $(s,u)$ and $(s,1-u)$
enters with weight $2b(s)b(u)$ by reflection. For the first covariance
use all four terms of the upper estimate from (4a). For the subtracted
covariance retain just the first three terms, which are exact Hermite
contributions with a nonnegative remainder. Each product
$\sigma(s)\sigma(u)\rho^{2i}$ decreases with $x$, since the diagonal
and the ratios for $\rho^2$ in (4a) decrease. Write $H_{2i,x}$ for
the factors there at frequency $x$. Over $t\in[t_0,t_1]$, setting
$x_j=\sqrt2 t_j$, take
$$
 \begin{aligned}
 d={}&2\sum_{i=1}^4 c_i\int_{I^2} b(s)b(u)
 H_{2i,x_0}(\min(s,u))H_{2i,x_0}(1-\max(s,u))\,ds\,du\\
 &-2\sum_{i=1}^3 c_i\left(\int_I b(s)H_{2i,x_1}(s)\,ds\right)^2 .
 \end{aligned}
$$
In the exponential use $t_1^4$ and $\operatorname{tr}K_{x_0}$, taking
$\operatorname{tr}K_0=1/6$. Use the same 512 groups as in the certificate
and the 256 half-grid cells from (4a). For distinct cells in the double
integral, integrate the secants of the convex $H$ factors against $b$.
Within a cell use $\rho^2\le1$ and bound each integral of $\sigma$ by
weighted Jensen. For the subtracted terms, use weighted Jensen on the
$H$ factors to bound each integral below. The certificate checks that
the resulting bound on the conditional second moment is below $1/720$
throughout, so the omitted noise terms in (3) are still nonnegative.

### Long gaps

Set $u=t/\sqrt8$, $d=t^2(u\coth u+t/2)$, $p=t^{3/2}(1+t)$ and $v=(p^2/2)^{1/3}$. For $2\le t\le14$,
$$
 f(t)\le \frac{\sqrt{2\pi}\,p}{\sqrt{1+t/4}}
 \exp(t+p^2/(4d)-2.338v)(1+3e^{-1.562v}).\tag{5}
$$
Indeed $V+(t^2/2)J\ge u\coth(u)A^2$. For a function with endpoint difference $A$ the minimum of $\int (Y'^2+4u^2Y^2)$ is attained at $Y(s)=A\sinh(2u(s-1/2))/(2\sinh u)$ by integration by parts. Apply it to $Z-D$. Thus (1) contains suppression at least $d A^2$. Use $-d A^2\le p^2/(4d)-pA$ and the [excursion area transform](parabolic-excursions.md), $\mathbb E e^{-pA}=\sqrt{2\pi}p\sum_j e^{-a_j v}$, where $\operatorname{Ai}(-a_j)=0$ and the roots are in increasing positive order. Arb checks $a_1>2.338$, $a_2>3.9$. Up to $y\ge3.9$ consecutive roots are at least $\pi/\sqrt y$ apart by the Airy equation and the Dirichlet Poincaré inequality. The count starting from the second root is therefore at most $1+(y-3.9)\sqrt y/\pi$. Integrating against $v e^{-vy}$ gives at most $3e^{-3.9v}$ for $v\ge3$ (use $\sqrt{3.9+r}\le2+r$).

For the remaining tail let $P(s)=\mathbb E(1-s/L)_+$, the probability of no contact on an interval of length $s$ by the uniform observation time in (1). Section 3a gives $P(s)\le e^{-2s}$. When $L>14$, $\int_{10}^L s(1-s/L)\,ds\ge L^2/36$. Hence the contribution of those lengths to $b$ is at most $3\int_{10}^\infty s e^{-2s}\,ds=63e^{-20}/4$.

### Certificate

Take $b_0=4(29/32)^2$ and subtract $b_0^2/12$ using the unit mass in (1). Thus
$$
 b\le\frac{b_0^2}{12}+\int_0^{14}(t^2-b_0^2)\frac{f(t)}{12\pi\sqrt t}\,dt+\frac{63}4e^{-20}.
$$
Use (4) for the subtractions here and in (3), and (5) for the addition. For both subtractions use $t=4s^2$ and $2^{20}$ equal cells of $[0,1]$. Stop the first sum at $s=29/32$ and omit the first two cells in both sums, where the subtractions are nonnegative. Tabulate (4a) at $s=j/512$ for $0\le j\le512$. On each fine cell the factors $x/\sinh x$ and $\operatorname{tr}K_x$ decrease, so use the right endpoint for their lower bounds. For the addition use $t=b_0+(14-b_0)s$ on $2^{17}$ equal cells. Arb balls enclose the remaining operations over each whole cell. Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. With the reflection estimate the certificate gives
$$ b<0.062293,\qquad q<0.219164. $$
Using (3) unchanged gives $q<0.219699$. The calculations in sections
3d and 3e and the original test in section 3l use the coarser
rounding $q<0.219174$.

## 3c. A lower bound from chords over a parabola

**Computer-assisted.** $C>0.125781>1/8$. Three AI agents [reviewed the argument](../reviews/histogram-constants.md). No human has read this. The [certificate](../sim/constc/chord.py) encloses a one-dimensional integral. The probabilistic argument up to that integral is analytic.

At a fixed time let $X,Y$ denote the independent Brownian motions looking left and right as in section 3a. Put
$$
 \Delta(u,w)=\frac{wX(u)+uY(w)}{u+w},\qquad
 K_*=\mathbb E\sup_{u,w>0}\{\Delta(u,w)^2-uw\}.
$$
The supremum tests **every** possible bin around this time. The two ends may be chosen using the whole path. The error at a knot is zero and is covered by taking a limit. Rescaling both distances by $1/\alpha$ gives $K_*/\alpha$ when $uw$ is replaced by $\alpha uw$. The integral of $uw$ over a bin of length $l$ is $l^3/6$, so for every selected partition
$$
 \mathbb E D_v\le 2\alpha\,\mathbb E B+TK_*/\alpha .
$$
Take $2\alpha=b^{-2}$. This gives (*) with $D=2K_*$. Applying the Fourier inequality of section 3a with this remainder gives $C^3\ge27/(8192K_*)$. We will show $K_*<53/32$.

### From all chords to the one crossing zero

For curvature $c>0$ (local to this argument) define
$$
 F_c=\sup_{u,w>0}\{\Delta(u,w)-cuw\}.
$$
This is the height at zero of the least concave majorant of two-sided Brownian motion minus $ct^2$. For each fixed $c$ write $U_c,V_c$ for the left and right contact distances and $R_c=\Delta(U_c,V_c)$. Suppress the subscript at $c=1$, so $R=F+UV$.

To see why the contacts exist, intersect the two functions of slope $p$
$$
 \sup_{u\ge0}(X(u)-cu^2-pu),\qquad
 \sup_{w\ge0}(Y(w)-cw^2+pw).
$$
The maxima are positive and attained away from zero by Brownian oscillation. The first function decreases strictly from infinity to zero, the second increases in the opposite direction. Their common value at the crossing bounds every penalized chord from above and is attained by their maximizing times. Ties for the first function are confined to its countably many points of nondifferentiability. Conditional on $X$, the independent second function has atomless values at each of these points, by the Brownian maximum law and absolute continuity on finite windows. Treat the other side in the same way. Thus both contacts are unique almost surely at a fixed $c$.

These quantities have moments of all orders, locally uniformly in $c>0$. For $c$ in a fixed compact interval the absolute crossing slope is bounded by the sum of the two zero-slope maxima at the smallest curvature, the largest curvature and $|X(1)|+|Y(1)|$ (test time 1 on the side favored by the slope). Beyond twice this slope bound divided by the smallest curvature, a maximizing time needs Brownian motion to exceed half the smallest curvature times the squared time. Reflection on successive unit intervals bounds both the zero-slope maxima and the last such times by variables with all moments. These bounds give compactness for differentiation, and measurability also follows by approximation on rational grids.

Scaling gives
$$
 (F_c,R_c)\ \stackrel{d}{=}\ c^{-1/3}(F,R),\qquad
 \mathbb E(R\mid F)=4F/3 . \tag{6}
$$
Indeed $F_c$ is convex in $c$ and at a unique maximizing pair its derivative is $-U_cV_c$. Differentiate $\mathbb E\phi(F_c)=\mathbb E\phi(c^{-1/3}F)$ at one for primitives $\phi$ of continuous compactly supported functions. The moment bounds justify the interchange and give $\mathbb E(UV\mid F)=F/3$.

### Pay a threshold once for the two signs

Use $x_+^2=\sup_{r>0}(2rx-r^2)$. The positive-sign supremum of $\Delta(u,w)_+^2-uw$ is therefore the supremum of
$$
 G(r)=2rF_{1/(2r)}-r^2,\qquad G'(r)=2(R_{1/(2r)}-r).
$$
Here $G+r^2$ is convex, finite, and tends to zero at zero by monotonicity of $F_c$. The derivative formula holds almost surely at each fixed $r$ and almost everywhere along almost every path. For $h>0$, the excess of the supremum over $h$ is bounded by the total upward variation above $h$, namely $\int_0^\infty (G')_+\mathbf{1}_{\{G>h\}}\,dr$, by local absolute continuity. Use the same estimate for the opposite sign. Bounding the maximum by $h$ plus both positive excesses, then applying Tonelli, (6) and $r=\sqrt2\,y^{3/2}$ gives
$$
 K_*\le h+2\,\mathbb E\int_0^\infty 6y(R-y)_+
                 \mathbf{1}_{\{4y^2 F-2y^3>h\}}\,dy .
$$

Only the joint law at a single curvature is used inside the expectation for each $y$. Take $h=1/3$ and $a=9^{1/3}/4$, so $h=(4a/3)^3$. For $F\le a$ the indicator always vanishes. For $F>a$ let $y_0$ be the first positive root of $4y^2F-2y^3=h$. The integral without the indicator is $R^3$. The conditional mean of the omitted part on $[0,y_0]$ is at least
$$
 \int_0^{y_0}6y(4F/3-y)\,dy=h
$$
by (6) and $(R-y)_+\ge R-y$. Hence
$$
 K_*\le h+2\mathbb E[(R^3-h)\mathbf{1}_{\{F>a\}}]. \tag{7}
$$
The threshold lets the more common small deviations of either sign share a single charge. No independence between the signs is needed.

### The law at the crossing

For Brownian motion $Z$ starting at $x>0$, let $\tau$ be its first hit of zero. Define a measure $\mu_x$ by
$$
 \mu_x(du)=\mathbb E_x\left[\exp\left(-2\int_0^\tau Z_s\,ds\right)\mathbf{1}_{\{\tau\in du\}}\right].
$$
Write $S(p,x)$ for the probability that $Z_t+pt+t^2$ stays positive forever, and set
$$
 L(p,x)=e^{px-p^3/12}S(p,x),\qquad g(p)=\partial_x L(p,0+).
$$
The derivative and its transform are justified below. For a single side, the joint measure of the maximum $x$ of $X(t)-pt-t^2$ and its time $u$ is
$$
 e^{-px+p^3/12}\,g(p+2u)\,dx\,\mu_x(du). \tag{8}
$$
Indeed the first passage to height $x$ has time measure $\mu_x(du)$ multiplied by
$\exp(-px-((p+2u)^3-p^3)/12)$. This follows by changing the drift of $Z$ to $p+2t$ until first hit, integrating the stochastic integral by parts on bounded time intervals. Once the level has been reached the chance of rising by less than $\varepsilon$ afterwards is $S(p+2u,\varepsilon)$. Divide by $\varepsilon$ as in section 3a, testing first on continuous functions of compact support inside $x,u>0$. The single maximum is unique by local absolute continuity and the parabolic drift confines it to finite time. This proves (8).

At the crossing the joint measure of $(F,U,V)$ is
$$
 (u+w)(g*g)(2(u+w))\,dx\,\mu_x(du)\mu_x(dw),\qquad x,u,w>0 . \tag{9}
$$
For details, write $A(p),B(p)$ for the two maxima at curvature one. The slope derivative of $A-B$ is minus the sum of the maximizing times almost everywhere. Integrate a continuous compactly supported test function of slope, height and both times against
$$
 \frac{\mathbf{1}_{\{|A-B|<\varepsilon\}}}{2\varepsilon}\,|(A-B)'|\,dp .
$$
The difference is strictly decreasing, locally Lipschitz and onto the line, so the measure has mass one by change of variable. Uniqueness at the crossing makes the maximizing times converge there. Take expectations and apply (8) independently on the two sides. The height strip averages converge to evaluation on the diagonal. Indeed $\mu_x$ is weakly continuous for positive $x$ by scaling the same Brownian path from height one, and all other factors are continuous and bounded on the compact support. The two prefactors in (8) cancel there. Integrating $g(p+2u)g(-p+2w)$ over $p$ gives (9).

### Two Airy transforms

Put $\rho=2^{-1/3}$, $d(z)=\operatorname{Ai}(\rho z)$. For $\operatorname{Re} z\ge0$ we use
$$
 f(z,x)=\int e^{-zu}\mu_x(du)=\frac{d(z+2x)}{d(z)},\qquad
 \int_\mathbb R e^{zp/2}g(p)\,dp=\frac{2/\rho}{d(z)}.\tag{10}
$$
The first transform is the bounded solution of $f_{xx}/2=(2x+z)f$, $f(z,0)=1$, by stopping the corresponding martingale for real $z\ge0$. Analytic continuation gives the complex formula. The Airy denominator has only negative real zeros. The Laplace transforms extend to a strip to the left of zero by the exponential decay below.

Here is a derivation of the second transform, including its normalization. Let $P_t$ be the Dirichlet heat semigroup on the positive half-line with generator $\tfrac12\partial_{xx}-2x$. The same drift change on a fixed interval, followed by the Markov property, gives
$$
 L(p,\cdot)=P_t L(p+2t,\cdot).
$$
The semigroup contracts bounded functions exponentially in time. Indeed $\sup_x P_1 1(x)<1$ by the chance of hitting zero for $x\le1$ and the chance of staying above $1/2$ for a unit of time for $x\ge1$. In particular $\mu_x([t,\infty))\le P_t1(x)$. For $p<0$ start with $L(0,\cdot)\le1$ and take $t=-p/2$. For $p<-2$, applying $P_1$ last and comparing with Brownian survival gives $L(p,x)\le C_0\min(x,1)e^{\delta p}$ for some $\delta>0$. For $p\ge-2$ use $S\le1$ and
$$ S(p,x)\le (2(|p|+1)+\sqrt{2/\pi})x $$
by comparison on $[0,1]$ with constant drift $|p|+1$ and reflection. The Dirichlet solution is smooth up to the spatial boundary for positive time by local heat equation regularity. On any bounded $p$ interval use a common later parameter in the semigroup identity. Thus $g$ exists and is continuous, and the bounds permit differentiation at zero under the transform by dominated convergence.

For real $z\ge0$ let $T_z(x)=\int e^{zp/2}L(p,x)\,dp$. Then $P_t T_z=e^{zt}T_z$ by Tonelli. Consequently $T_z''/2=(2x+z)T_z$, $T_z(0)=0$. The heat equation applies locally since $T_z(x)$ grows at most as $\exp(O(1+x^{3/2}))$ by the displayed bounds. For $p>0$ the constant-drift comparison also gives $S(p,x)\ge1-e^{-2px}$. Thus at large $x$, with $v=x+z/2$,
$$
 T_z(x)=\int_0^\infty e^{vp-p^3/12}\,dp+O(1)
 \sim\sqrt{2\pi}\,v^{-1/4}e^{4v^{3/2}/3}.
$$
The negative half is bounded and the positive-half comparison error is $O(1/x)$. The last asymptotic is Laplace's method at $2\sqrt v$. By the usual Airy asymptotics the coefficient of $\operatorname{Bi}(2\rho v)$ in $T_z$ is $2^{2/3}\pi$. The zero boundary value fixes the remaining coefficient. The Airy Wronskian $1/\pi$ now gives $T_z'(0)=(2/\rho)/d(z)$. The exponential bounds extend this identity to the imaginary axis.

### One finite integral

Let $f_j=\partial_z^j f$ and for $k=0,3$ put
$$
 M_k(z)=-2\sum_{i=0}^k {k\choose i}\int_a^\infty x^{k-i} f_i(z,x) f_{i+1}(z,x)\,dx .
$$
This is the integral of $(u+w)(x+uw)^k e^{-z(u+w)}$ against $dx\,\mu_x(du)\mu_x(dw)$ on $x>a$. Expand the power and use symmetry to replace $u+w$ by $2u$. All positive moments needed here are finite. For instance $\mu_x$ has uniformly bounded time moments by exponential decay, and its mass decays as an Airy function in $x$, so Cauchy–Schwarz gives integrability even with the polynomial factors. By Fourier inversion in (9) and (10),
$$
 \mathbb E[(R^3-h)\mathbf{1}_{\{F>a\}}]=
 \frac{(2/\rho)^2}{2\pi}
 \operatorname{Re}\int_0^\infty
 \frac{M_3(it)-hM_0(it)}{d(it)^2}\,dt . \tag{11}
$$
Here $t/2$ is the frequency conjugate to the slope and the convolution is evaluated at twice the length. The two frequency signs cancel the factor $1/2$ in the change of variable.

To bound the tail put $A(t)=d(it)$, $B=|A|^2$, $J=-\operatorname{Im}(A'\overline A)$. Then $A''=-itA/2$, $B''=2|A'|^2$, $J'=tB/2$, $B'''=2tJ$. Since $J(0)>0$, $B^{(4)}\ge t^2 B$ for $t\ge0$. The first three initial derivatives of $B$ are nonnegative. Iterating twice gives
$$
 B(t)\ge B(0)t^{12}/(3\cdot4\cdot5\cdot6\cdot9\cdot10\cdot11\cdot12).
$$
This also proves absolute integrability for Fourier inversion and Fubini in (11). With numerator bounded by $M_3(0)+hM_0(0)$, the absolute integral beyond 32 is less than $10^{-10}$.

### Certificate

The spatial integrals in $M_k$ require no quadrature. Each $f_i$ is a linear combination of $f,f_x$ with polynomial coefficients in $x$. The script differentiates numerator and denominator in (10) separately, using $d''(z)=zd(z)/2$, then applies the product rule to $d(z) f(z,x)=d(z+2x)$. In particular the first derivative of the numerator divided by $d$ is $f_x/2$. For higher derivatives of the numerator use $N^{(j+2)}=(x+z/2)N^{(j)}+(j/2)N^{(j-1)}$ with the last term omitted at zero. The denominator obeys the same rule at $x=0$.

Write $U_j,V_j,W_j$ for the integrals over $[a,\infty)$ of $x^j$ times $f^2,ff_x,f_x^2$ respectively, with no conjugation. Put $b=f(z,a)$, $g_0=f_x(z,a)$, $D_0=g_0^2-(4a+2z)b^2$. Starting with $U_0=D_0/4$, $V_0=-b^2/2$, use
$$
 \begin{aligned}
 B_j&=-a^j b g_0-j V_{j-1},\\
 U_{j+1}&=\frac{a^{j+1}D_0+(j+1)(B_j-4zU_j)}{8j+12},\\
 W_j&=B_j-4U_{j+1}-2zU_j,\qquad
 V_{j+1}=-(a^{j+1}b^2+(j+1)U_j)/2 .
 \end{aligned}
$$
Omit $j V_{j-1}$ at zero. These follow by integrating the derivatives of $f^2$, $ff_x$ and $f_x^2-(4x+2z)f^2$ against powers of $x$. The last derivative is $-4f^2$. The Airy decay removes the boundary terms at infinity.

Run `python3 oracle/sim/constc/chord.py` with `python-flint==0.9.0`. Complex ball integration of the meromorphic integrand on $[0,32]$ gives real part in $(0.65453640,0.65453642)$. The tail bound, (11) and (7) give $K_*<53/32$ and hence $C^3>27/13568$.

## 3d. One extra knot in a contact gap

**Computer-assisted.** $C<0.24879$. AI agents [reviewed the proof and calculation](../reviews/histogram-constants.md). No human has read this.

Take the exponential smoother of section 3b with $h=3/2$ or $h=13/8$. A split at the midpoint saves three quarters of the cubic charge, but can be expensive in noise. To find a low point without moving too close to the ends, divide the residual by a quartic that vanishes quadratically at either end and minimize the ratio. The rule takes **at most one** extra knot in each gap and can always keep the old chord.

### The rule and its saving

Use $t,e$ from (1), so the physical length is $ht$. Put $p(s)=s(1-s)$, $\phi(s)=4p(s)^2$ and
$$
 z=\min_{0<s<1}e(s)/\phi(s),\qquad u=\arg\min_{0<s<1}e(s)/\phi(s),\qquad p=p(u).
$$
Orient the gap so the residual is positive. Subtract the chord from the Brownian path and divide heights by $\sqrt{ht}$. The result is $e+t^2Ge$, since $g''=-R/h^2$ and $G$ in section 3b is the Dirichlet inverse of $-d^2/ds^2$. Define
$$
 Y=\frac{2}{p}(e+t^2Ge)(u).
$$
Inserting $u$ saves $(ht)^3p/4$ in cubic cost and adds $pY^2/4$ in noise by the two-chord identity. Insert it precisely when the difference is positive. The expected saving **per unit time** is
$$
 S_h=\mathbb E_{(1)}\frac{p}{4ht}\big[(ht)^3-Y^2\big]_+,\qquad
 C\le h^2 b+q/h-S_h . \tag{12}
$$
Indeed (1) samples the gap at a typical time, so one divides the saving by its length. In the finite approximations of section 3b retain both ends of successively more complete gaps, adding their chosen splits. The savings are nonnegative and bounded by the original cubic costs. For fixed $t,e$ the fraction of observation positions in $[0,T]$ allowing the whole gap tends to one as $T$ increases. Stationarity and dominated convergence give (12).

### Law at the minimum

Write $e=z\phi+d$. In the original excursion measure, before applying (1), the joint law of $u,z,d$ is
$$
 \frac{\phi(u)}{\sqrt{2\pi}\,p^{3/2}}
 \exp\left(-\tfrac12 z^2\|\phi'\|_2^2+z\langle\phi'',d\rangle\right)
 \,du\,dz\,(\mathbb P_u\otimes\mathbb P_{1-u})(dd). \tag{13}
$$
Here $0<u<1$, $z>0$ and the product means concatenation of two independent standard excursions of the indicated lengths. The inner products use Lebesgue measure on $[0,1]$.

We give details extending [the parabolic variation argument](parabolic-excursions.md#3-joint-law-including-the-split-location) to a nonconcave barrier and to the whole path. The ratio diverges at the endpoints as in that note. On compact interior intervals the excursion is locally absolutely continuous with respect to Brownian motion started with the corresponding initial distribution, by the killed heat kernel formula. It therefore cannot touch a fixed smooth barrier in the interior and stay above it, by immediate crossing at a first hit. Endpoint values have densities on compact interior intervals. Even conditional on those values, immediate crossing at the endpoints (using reversal at the right endpoint) rules out an endpoint minimum of the ratio. The same first-hit argument inside the interval gives atomlessness of the conditional minimum. Take two disjoint compact interior intervals and condition on their endpoint values. The two interiors are then independent, so ties are excluded using countably many rational intervals. Immediate crossing also excludes any fixed interior time as minimizer.

For a bounded continuous cylinder function $F$ and a smooth nonnegative barrier $\psi$ vanishing at the endpoints, translation gives
$$
 \mathbb E[F(e)\mathbf1_{e\ge\psi}]
 =e^{-\|\psi'\|_2^2/2}\mathbb E[F(e+\psi)e^{\langle\psi'',e\rangle}].
$$
Use it for $\psi=z\phi$ and small smooth perturbations supported in the interior. A scalar bridge from $\varepsilon$ to $\varepsilon$ conditioned positive converges as in section 3b. Its supremum has uniformly bounded exponential moments of each fixed order by the Gaussian bridge mixture there. Thus the endpoint correction vanishes and differentiation of the weights on compact $z$ intervals is justified even where $\psi''>0$.

For convergence of the barrier event one can couple the positive bridges as norms of the same centered Gaussian triple plus interpolated endpoint vectors. On an interior compact set use immediate crossing. Up to time $1/2$ the Gaussian triple bridge has bounded likelihood relative to three-dimensional Brownian motion started at its initial vector, uniformly for small endpoint vectors. On a dyadic interval $[a,2a]$ a hit below $K s$ requires a visit to the ball of radius $2Ka$. Its probability is $O_K(\sqrt a)$ by the three-dimensional hitting probability $\min(1,2Ka/|B_a|)$ and the Gaussian density bound at time $a$. Summing and reflecting gives the required uniform control.

Take a perturbation $\varepsilon b$ supported strictly between consecutive evaluation times of $F$ (include 0 and 1). First take $F$ a product of bounded continuous functions at those times. Denote the expectation on the right by $W$ and the same expectation with $e(s)$ inserted by $M(s)$. On the support of $b$, the forward and backward killed heat equations with potential $-\psi''(s)x$ give
$$
 M''(s)=-\psi''(s)W-\frac{F_{1,x}(s,0)F_{2,x}(s,0)}{2d_1^0},
 \qquad d_a^0=\sqrt{2/\pi}\,a^{-3/2}.
$$
Here $F_1,F_2$ are the kernels propagated in from the two endpoints with inward derivatives at those endpoints and the respective cylinder factors inserted along the way. In fact $d_1^0 M=\int xF_1F_2\,dx$. Differentiating once gives $-\int F_{1,x}F_2\,dx$, and differentiating again gives the displayed identity by integration by parts. Away from the insertions the kernels are smooth up to the absorbing boundary and have Gaussian decay, since the potential grows at most linearly (one may first truncate in space).

The derivative of the prefactor contributes $W\langle\psi'',b\rangle$, cancelling the bulk term in $\int b''M$. The boundary term cuts the kernel into two excursion expectations with their respective cylinder factors and exponential weights, multiplied by $d_s^0d_{1-s}^0$. Now take $b=\phi f$ and integrate against a smooth compactly supported test function of $z>0$. The pathwise threshold for the survival event is $\min(e/\phi-\varepsilon f)$, with derivative $-f(u)$ bounded in absolute value by $\|f\|_\infty$. Comparing derivatives gives (13), since $d_s^0d_{1-s}^0/(2d_1^0)=1/(\sqrt{2\pi}\,p(s)^{3/2})$. Evaluation times have zero location mass and the cylinder functions determine the law.

### A lower bound on the density

Use the nonnegative kernel $M_t$ of the quadratic form in (4a), so $M_t(s,r)=(2+t\min(s,r))(2+t(1-\max(s,r)))/(4+t)$. Define
$$
 \begin{aligned}
 a_t&=\tfrac{16}{105}+\tfrac{8t^2}{315}+
       \tfrac{t^3}{2}\left(\tfrac4{225}+\tfrac{131t}{51975}\right),\\
 F_t&=\phi''-2t^2\phi-t^3(2/15+tG\phi).
 \end{aligned}
$$
Indeed $\int\phi=2/15$, $\|\phi'\|_2^2=32/105$, $\|\phi\|_2^2=8/315$, $G\phi=p(s)(1+p(s)+2p(s)^2)/15$ and $\langle\phi,G\phi\rangle=131/51975$. The odd moment $D$ of $\phi$ vanishes. Thus the path-dependent exponential from (1) and (13), including the barrier energy, is
$$
 \exp\left[-a_t z^2+z\langle F_t,d\rangle-t^2\|d\|_2^2
              -\tfrac12 t^3\langle d,M_t d\rangle\right]. \tag{14}
$$

Call the two subintervals legs, with lengths $l=u,1-u$, each measured from its outside endpoint towards the split. On each leg rescale the excursion to unit Brownian scale and tilt as in (4) at an arbitrary frequency $x_l\ge0$. Write $N_x=(x/\sinh x)^{3/2}$, $T_x=3\operatorname{tr}K_x$, taking limits at zero. Denote the product expectation by $\mathbb E_*$. By Jensen, the integral of (14) against the original product excursion law is bounded below by $\exp(L)$, with
$$
 L=-a_t z^2+z\mathbb E_*\langle F_t,d\rangle
 +\sum_l\left[\log N_{x_l}+(x_l^2/2-t^2 l^2)T_{x_l}\right]
 -\tfrac12t^3\mathbb E_*\langle d,M_t d\rangle. \tag{15}
$$
Sums over legs count both even at $u=1/2$.

For reproducibility write $\mu_k(x)=\sqrt{8/\pi}\int_0^1 s^k\sigma(s)\,ds$. The linear term integrates a polynomial of degree six. A monomial $s^k$ in the distance from the outside endpoint contributes $l^{k+3/2}\mu_k(x_l)$. For the last expectation, multiply by $4+t$. An upper bound for the contribution within one leg is
$$
 l^3\left[(4+2t(1-l))A_x+
 (2tl+t^2l(1-l)/2)B_x+t^2l^2D_x\right],\quad x=x_l.
$$
Expand the kernel in the two rescaled coordinates and use (4a), with the integral of the smaller coordinate equal by reflection to $B_x/2$. For the two cross terms add $2\prod_l l^{3/2}(2+tl/2)\mu_0(x_l)$ by independence and reflection.

### A lower bound on the conditional saving

Now normalize (14) at fixed $t,u,z$. The auxiliary frequencies in (15) were only for bounding the mass. Let $y=\sqrt2 t$ and $K_{y,l}$ be the Dirichlet inverse of $-d^2/ds^2+y^2$ on a leg of length $l$. Under the conditional law, $d$ is stochastically bounded above, in pointwise order on paths, by independent harmonic excursions of frequency $y$ on the two legs plus the deterministic shifts
$$
 z K_{y,l}(F_t)_+ .
$$
A harmonic excursion is the excursion tilted by $\exp(-y^2\int d^2/2)$ on that leg.

Start from scalar bridges with endpoints $\varepsilon>0$, as in section 3b. Keep the harmonic weight, the positive linear tilt by $z(F_t)_+$ and the positivity constraint. This law is associated by FKG. On grids the Gaussian log density has positive nearest-neighbor couplings, the linear tilt changes only single-coordinate terms, and the constraint is closed under minima and maxima. Use nested grids and Riemann sums, then continuity and the exponential moment bounds used for (13). The remaining weight from (14) is decreasing on positive paths because $M_t$ is pointwise nonnegative. Restoring it can only decrease expectations of increasing functionals.

Complete the square in the Gaussian law with the positive linear tilt. This adds exactly the displayed shifts. Before adding them, the bridges are conditioned to stay above the negatives of the shifts. Strengthening that lower barrier to zero increases the paths in stochastic order, again by FKG under the first constraint. Pass to the excursion limit. Finally, **after** separating the shifts, any smaller harmonic frequency also gives an upper comparison for the random part by the same decreasing-weight argument. These comparisons hold first for bounded continuous increasing functionals, then for nonnegative increasing moments by truncation.

For each leg choose a unit-scale frequency $w_l\le yl$ for this last comparison. Write $d_l^*$ for the resulting harmonic excursion of length $l$. Put
$$
 U=\sum_l\int_0^l (2s/l)d_l^*(s)\,ds,\qquad
 \Delta=\sum_l\int_0^l (2s/l)[K_{y,l}(F_t)_+](s)\,ds.
$$
Indeed $2G(u,\cdot)/p$ on each leg equals $2s/l$. Define
$$
 a=8p+t^2\left[2(1+p+2p^2)/15+\Delta\right],\qquad
 B=(ht)^3-a^2z^2-2azt^2\mathbb E U-t^4\mathbb E U^2 .
$$
The comparison gives $\mathbb E(Y^2\mid t,u,z)\le\mathbb E(az+t^2 U)^2$, so the conditional mean of $[(ht)^3-Y^2]_+$ is at least $[B]_+$. On each leg the contribution to $\mathbb E U$ is $l^{3/2}\mu_0(w_l)$ by reflection. Its second moment is at most $l^3\int_{[0,1]^2}4srP_{w_l}(s,r)\,ds\,dr$. Add twice the product of the means for the cross term.

### Integrating the saving

Combine (12), (13), (15) and the conditional bound. Reflect about $u=1/2$. With $X=t+\tfrac32\log(p/t)-\tfrac12\log(1+t/4)+L$, we obtain
$$
 S_h\ge\frac{2}{h\pi\sqrt{2\pi}}
 \int_0^4\int_0^{1/2}\int_0^4 e^X[B]_+\,dz\,du\,dt . \tag{16}
$$
All omitted savings are nonnegative. We may replace $X,B$ by any lower estimates. Here are the details of the [interval calculation](../sim/constc/split.py).

* Divide $[0,4]\times[0,1/2]$ into $192\times96$ equal rectangles and omit the first strip in each variable. Divide $z$ at $0,1/4,1/2,1,2,4$. For (15) take $x_l$ a multiple of $1/80$ near $l\sqrt{2t^2+0.80t^3+0.09t^4+4zt}$ at the box center. Any choice works. For the saving take $w_l$ rounded down to a multiple of $1/80$ from $\sqrt2\,t_{\min} l_{\min}$, with the inequality checked in Arb. Thus floating point only selects frequencies.
* Use the table construction of (4a) with $m=80$ for these frequencies and the extra weight $4sr$. After reflection of the second cell, the factor $r$ becomes $1-r$. Integrate that weight against the secants of $H_2,H_4,H_6,H_8$. For $\sigma$ use weighted Jensen in the original coordinates. For $\mu_k$, $0\le k\le6$, enclose the integral between the weighted secant and weighted Jensen, taking the correct side for each signed monomial.
* For $\Delta$ let $t_0,l_0$ be the minima on the rectangle, $L_0$ the maximum leg length for the leg in question. Decrease $t$ to $t_0$ and enlarge the domain to $[0,L_0]$. The positive forcing $(F_t)_+$ increases weakly, as does the Green kernel by the maximum principle. Replace $2s/l$ by $2s/l_0$. Moving the inverse onto this last weight gives
$$
 \frac{L_0}{l_0 t_0^2}\left(\frac{s}{L_0}-
 \frac{\sinh(\sqrt2 t_0 s)}{\sinh(\sqrt2 t_0 L_0)}\right).
$$
This is concave. Use its midpoint on each of 64 equal subintervals and bound the forcing above by using the smaller endpoint value of $p(s)$, since $F_t=8-48p(s)-8t^2p(s)^2-2t^3/15-t^4G\phi(s)$ decreases with $p(s)$.

**Averaging on a rectangle.** For fixed $z$ let $E$ and $\operatorname{sd}$ refer to uniform $t,u$ in a rectangle. Taking the exponential tangent at $EX$ gives
$$
 E(e^X[B]_+)\ge e^{EX}\left(EB-\operatorname{sd}(X)\operatorname{sd}(B)\right).
$$
Indeed $E([B]_+)\ge EB$, and taking the positive part contracts standard deviation by the independent-copy formula for variance. Use Cauchy–Schwarz for the covariance. Even when the parenthesis is negative the left side is nonnegative, so we may use lower estimates of both the parenthesis and $EX$.

Both $X,B$ are quadratic in $z$ on each box after the indicated bounds. For each coefficient the code carries a constant $c$ and interval slopes $a,b$ such that its value at normalized coordinates $r,s\in[-1,1]$ is $c+ar+bs$ for some slopes in those intervals. The center $c$ is fixed and all constants are enclosed by Arb. Use ordinary addition. In a product of $c+\delta$ and $c'+\delta'$ write the deviation as $(c+\delta/2)\delta'+(c'+\delta'/2)\delta$, enclosing the multipliers by intervals. For square root, reciprocal and logarithm use the corresponding divided difference from the center. If $a,b$ have midpoints $a_0,b_0$ and radii $a_1,b_1$, the mean is at least $c-(a_1+b_1)/2$ and the standard deviation at most
$$
 \left(\sqrt{a_0^2+b_0^2}+a_1+b_1\right)/\sqrt3.
$$
Use independence for the midpoint terms and the triangle inequality for the remainders. Since $z\ge0$, add the coefficient bounds with weights $1,z,z^2$.

This leaves a polynomial of degree at most four times $e^{c-bz-az^2}$ with $a>0$. We can integrate over any subinterval of each $z$ cell, so the bisection selecting a profitable range requires no root accuracy assumption. Complete the square for the zeroth integral and integrate by parts for the next four. Writing $I_k$ for the integral with factor $z^k$ on $[v,w]$, use
$$
 2a I_{k+1}=kI_{k-1}-bI_k-[z^k e^{c-bz-az^2}]_v^w
$$
with the first term zero at $k=0$.

Run `python3 oracle/sim/constc/excursion.py` and `python3 oracle/sim/constc/split.py` with `python-flint==0.9.0`. The second script gives $S_{3/2}>0.0374928$ and $S_{13/8}>0.049602$. For one extra knot use the first scale, giving
$$
 C<\tfrac94(0.062293)+\tfrac23(0.219174)-0.0374928<0.24879.
$$
At the larger scale the first split saves more but the initial cost is also higher. Section 3e uses that scale for the two levels of splits.

## 3e. Refining both sides of the quartic split

**Computer-assisted.** $C<0.24499$. An independent AI agent [reviewed the refinement argument](../reviews/histogram-constants.md#review-of-section-3e) and found no error. No human has read this. It uses the [first split](../sim/constc/split.py) and an [additional interval calculation](../sim/constc/children.js).

Take $h=13/8$. For every contact gap consider two choices. The first keeps the whole chord. The other inserts the quartic knot of section 3d and then allows **one further knot on each side**, chosen to maximize the saving on that side. Take the cheaper choice. This gives at most four pieces. A first split that loses money by itself can still be worth taking. In particular the decision about that split must allow for the other two.

### What can be added to the first certificate

Condition on $(t,u,z)$ from (13) with weight (1). Let $D$ be the **signed** first saving, $D_l\ge0$ the supremum of the additional saving on the leg of length $l=u,1-u$, all divided by the full physical length $ht$. Each leg can stay unsplit. The one-knot improvements are measurable by taking the supremum over rational positions. They are bounded by the old cubic charge, so the finite approximation and boundary argument of (12) apply. Write $E$ for conditional expectation. For any region $\mathcal A$ in these three variables on which $ED\ge0$,
$
 E\left([D+\textstyle\sum_l D_l]_+\right)
 \ge [ED]_++\mathbf1_{\mathcal A}\sum_l ED_l . \tag{17}
$
On the region, drop the positive part on the left. Outside it, use Jensen. The calculation (16) bounds the integral of **$[ED]_+$** from below, since the conditional bound $B$ in section 3d bounds the signed gain before taking its positive part (up to the positive multiplier $p/(4ht)$). Thus we can retain the certified $0.049602$ and add the integral of the second term in (17). This does not assume that the actual saving from taking just the profitable first splits can be added to the two further savings.

### A comparison on one leg

Measure distance from the outside contact toward the first split. Write $s=lv$, $0<v<1$, $\tau=tl$, and let $G_l$ denote the Dirichlet Green operator on $[0,l]$. The difference of the path from the leg chord in units of $\sqrt{htl}$ is
$
 \frac{(I+t^2G_l)d(s)+z[\phi(s)-v\phi(l)+t^2G_l\phi(s)]}{\sqrt l}.
$
Indeed subtracting the end chord from a twice-integrated function replaces $G$ by $G_l$. Let $Y_l(v)$ be this difference times $2/p(v)$. As in (12),
$
 D_l=\sup_{0<v<1}\frac{p(v)}{4ht}[(h\tau)^3-Y_l(v)^2]_+.
$

To use the comparison of section 3d we need a bound that works even when the difference is negative. For $0\le t_0\le t\le t_1$ set
$
 \begin{aligned}
 n(l,v)&=8[1-2l(1+v)+l^2(1+v+v^2)],\\
 f(s)&=\max\{48p(s)-8,-2t_0^2\phi(s)-2t_0^3/15\},\\
 c(l,v)&=l^{3/2}\max\{0,n(l,v),
        \mathbb E[f(lX_v)+t_1^2\phi(lX_v)]\}.
 \end{aligned}
$
Here $X_v$ has triangular density $2\min(x/v,(1-x)/(1-v))$ on $[0,1]$. With $e_*$ a unit harmonic excursion of frequency $\sqrt2\,\tau$, a lower bound on $ED_l$ is obtained by replacing $|Y_l(v)|$ in the supremum by
$
 z c(l,v)+\frac{2}{p(v)}[(I+\tau^2 G)e_*](v) . \tag{18}
$

To see this, the signed height $Y_l$ is bounded below by $-zl^{3/2}n(l,v)$, by expanding $\phi(lv)-v\phi(l)$ and dropping all nonnegative contributions. Therefore $\max(0,zl^{3/2}n(l,v),Y_l(v))$ majorizes its absolute value and increases in $d$. With this replacement the supremum of savings decreases in $d$. We can now apply the stochastic upper comparison to $d$ before choosing $v$. First use finitely many rational test points, then take increasing dense sets. All the pointwise comparisons hold simultaneously.

For the shifted part of that comparison,
$
 (I+t^2G_l)K_{\sqrt2 t,l}=\tfrac12(G_l+K_{\sqrt2 t,l})\le G_l
$
on nonnegative functions by the resolvent identity and the maximum principle. Also $\phi(s)-v\phi(l)=G_l(-\phi'')(s)$. Thus the deterministic term, before height rescaling and with $z$ factored out, is at most
$
 G_l[-\phi''+t^2\phi+(F_t)_+]\le G_l[f+t_1^2\phi].
$
Use the expression for $F_t$ in (14) and drop its nonpositive term $-t^4 G\phi$ in the positive part. Finally $2G_l b(lv)/p(v)=l^2\mathbb E b(lX_v)$ by the Green kernel formula. This proves (18).

### A second application of the minimum law

On a box where $0<a\le\tau\le b$, first decrease the frequency of $e_*$ to $\sqrt2\,a$ by FKG. The comparison is valid for the supremum in (18) since the replacement height is nonnegative and increasing. Then multiply the height by $(a/\tau)^{3/2}$ and replace the cubic term by $(ha)^3$. This multiplies the positive saving by $(a/\tau)^3\le1$. We can bound the scaled height above by
$
 c_*+\frac{2}{p(v)}[(I+yG)e_*](v),\qquad y=\sqrt{a^3 b},
$
where $c_*\ge zc(l,v)$ on the box. The direct term has multiplier at most one and the integrated term has multiplier $a^{3/2}\sqrt{\tau}\le y$.

Evaluate this last bound at the quartic minimum $(v,w)$ of $e_*$, using (13) in the new coordinates. The excursion law now carries only the weight $\exp(-a^2\|e_*\|_2^2)/N_{\sqrt2 a}$. We detail both applications of the interval estimate so the choice of measure is explicit.

* **First split.** Use the law and conditional estimates (14)–(16). For the new integral use the lower bound (15) on the density and include only boxes where the signed conditional lower estimate is nonnegative. The first certificate itself stays unchanged.
* **Leg split.** In (14) replace $z$ by $w$, $t$ by $a$ and omit every $t^3$ and higher term. This leaves the coefficient $16/105+8a^2/315$ of $w^2$, the force $\phi''-2a^2\phi$ and the harmonic penalty $-a^2\|d\|_2^2$. Apply the same Jensen change of measure as (15), dividing by $N_{\sqrt2 a}$. In the conditional comparison use the shift with this force and the exact frequency $\sqrt2\,a$ before reducing the frequencies on the two subintervals.

For both applications let $r$ denote the split fraction, $m$ the barrier multiplier and $[a,b]$ the interval of durations under consideration (use $[a,b]$ for the original $t$ in the first application). Use $y=b^2$, $c_*=0$ in the first and the displayed $y,c_*$ in the second. A lower bound for the conditional signed bracket is
$
 K-(c_*+s)^2,\quad
 K=(ha)^3-y^2\operatorname{Var}U,\quad
 s=y\mathbb E U+m\left[8p(r)+y\left(\tfrac{2}{15}(1+p(r)+2p(r)^2)+\Delta\right)\right]. \tag{19}
$
Here $U,\Delta$ are as in section 3d for the two current subintervals. The random excursions used for $U$ are independent. The shift $\Delta$ uses the current force. In the second application we may take the positive part of (19).

For the first split, $[a,b]$ covers all $t$ in the rectangle. Test (19) with the largest $m=z$ and smallest $K$ and use the rectangle only if the result is nonnegative. This suffices for membership in $\mathcal A$ regardless of which leg we are integrating.

The first joint weight integrated over $(t,l,z)$ includes $e^t/(\pi\sqrt{t(1+t/4)})$ from (1) and $4\sqrt{p(l)}/\sqrt{2\pi}$ from (13). The second joint weight over $(v,w)$ includes $4\sqrt{p(v)}/\sqrt{2\pi}$. Include the gain multiplier $p(v)/(4ht)$ just once. Integrate $l$ over the full unit interval and double for the other leg by reflection. There is no independence assumption between the two realized savings.

### Bounds used in the calculation

For (19) and (15) only a few moments are needed. In a tilted unit excursion of frequency $x$ the mean is $\sqrt{8/\pi}\sigma$, as in section 3b. The covariance at $r,s$ is bounded by
$
 (3-8/\pi)\sigma(r)\sigma(s)\rho^2\le 0.454 K_x(r,s)
$
since $0\le\rho\le1$. For a subinterval of length $L$, the variance of the area is at most $0.454 L^3/(9.86+x^2)$ by the first Dirichlet eigenvalue. With weight $2s/L$ use $0.606$ in place of $0.454$ since the mean square of that weight is $4/3$. Its mean integral equals the mean area by symmetry. For the quadratic form in (15) use
$
 \mathbb E_*\langle d,M_t d\rangle
 \le (\mathbb E_*\textstyle\int d)^2+\operatorname{Var}_*(\textstyle\int d)
       +t\mathbb E_*\|d\|_2^2/9.86.
$
Indeed $J+D^2=\int Z^2\le V/\pi^2$ in the notation of section 3b. Extend $Z$ antiperiodically to a mean-zero function of period two and apply Poincaré.

For either application, bound the positive force by $(\phi'')_+$. This is bounded by the two tents $8(1-s/0.212)_+$ and its reflection, added together. To see this use $6(1-s)\ge1/0.212$ up to the first root of $\phi''$. Replace the shifted Green kernel by $G_L$. Its action on $2s/L$ is $(Ls-s^3/L)/3$, at most both $Ls/3$ and $2L(L-s)/3$. Integrate the two tents using these respective bounds. The contribution to $\Delta$ is at most
$
 \tfrac49 L\left[0.212^2+2(L-1+0.212)_+^2\right].
$

To bound $c(l,v)$ for a range of modes $v$, the code evaluates the triangular averages at the two ends and allows for curvature. Couple $X_v=(1-v)X_0+vX_1$ with $X_0,X_1$ the ordered values of two independent uniforms. This has the stated density and $\mathbb E(X_1-X_0)^2=1/6$. Each of $f,\phi$ becomes convex upon adding $Cs^2/2$ with $C=\max(96,16t_0^2)$ and $4$, respectively, by the second derivatives and preservation of convexity by a maximum. Thus the average on a mode interval of width $\delta$ is bounded above by its larger endpoint value plus $Cl^2\delta^2/48$. The polynomial $n$ takes its maximum on a rectangle at a corner by separate convexity. At a fixed mode integrate the triangular density exactly on 128 equal cells, using the range of $p(lx)$ on each cell for the other factors.

### Reproducing the numerical bound

Run `node oracle/sim/constc/children.js`. The integration uses lower sums. The grid omits terms only from nonnegative savings.

1. Use 2048 equal cells on $0\le t\le4$ and 1024 on $0\le l\le1$. Omit the first time cell and both end cells in $l$. Use $t_0$ rounded down to a multiple of $1/2$ and $t_1$ the time cell's right end in (18). Group $\tau$ using $a$ rounded down to a multiple of $1/256$ from the product of left endpoints. Omit $a=0$ and take $b=a+1/256+4/1024+4/2048$, covering the variation of the product. For each such group divide $v$ into 512 cells in sixteen equal blocks for the mode bound. Use steps of $1/256$ on $0\le z\le3$, $0\le w\le4$.
2. The auxiliary frequencies for Jensen are free choices. For (19) check the rounded frequencies against the lower endpoints as in section 3d. Enclose all powers of the distances in the positive linear terms by expanding $p(Lr)=Lr(1-L+L(1-r))$. The unit moments against $r^j(1-r)^k$, $0\le k\le j\le3$, use 256 equal cells, the larger value of $\sigma$ at the two endpoints and integration of the weight by the beta integral. The midpoint of the unit interval is a cell boundary. Use the smaller values for the unweighted mean needed with the opposite sign. On each $z$ or $w$ cell the exponential of a lower quadratic estimate for the log density is bounded below by the smaller endpoint value by concavity of the quadratic. Check the first signed bracket (19) at the worst endpoint before counting additional savings.
3. For fast evaluation over different heights $c_*$, let $s$ be its companion upper bound in (19) and $Y$ a lower bound on $\sqrt K-s$. Discard cells with $K\le0$ or $Y\le0$. Round $Y$ down to the height mesh $1/256$, cap it at 16 and round $c_*$ up on the same mesh. For $c_*<Y$ credit $2s(Y-c_*)+Y^2-c_*^2$, otherwise zero. Within a mode block, accumulate the mass and $2s$ times the mass by rounded $Y$. A reverse sum gives all the needed height integrals. Indeed on going from $k/256$ to $(k-1)/256$, each included cell contributes its mass times $2s/256+(2k-1)/256^2$.
4. The code uses binary64 arithmetic with outward error allowances. For a rounded value $x$ add or subtract $2^{-49}|x|+2^{-900}$. This covers the rounding of the operation and the allowance itself by the binary64 relative error bound $2^{-53}$ and absolute subnormal error bound $2^{-1075}$. For example $q r^2$ in the series uses an integer numerator of at most 37 bits. Grid products used directly are dyadic with at most 53 significant bits. Products in the beta expansion use at most six 8-bit factors and a binomial multiplier at most nine. The code checks the directions of square roots by squaring. The lower bound for $e^x$ uses $(1+x/2^{24})^{2^{24}}$ with a positive base and downward rounding. For $q=x^2\le256$ sum the positive series for $\sinh(x)/x$ and its $q$ derivative by backward recurrence. In the nested series after degree 40 each further factor is at most $q/(82\cdot83)$, so the residual factor lies in $[1,1.1]$ and its derivative in $[0,0.001]$ by the geometric series. Three times the logarithmic derivative gives $T_x$. The decimal bounds on $\pi$, $8/\pi$ and $1/\sqrt{2\pi}$ follow for example from the Machin bounds in [the arithmetic script](../sim/constc/bound.py).

The additional integral in (17) exceeds $0.00477691$. Together with sections 3b and 3d this gives
$
 C<\tfrac{169}{64}(0.062293)+\tfrac{8}{13}(0.219174)-0.049602-0.00477691<0.24499 .
$

## 3f. Conditioning on a smooth test function

**Computer-assisted.** $C>0.16386$. Two AI agents [reviewed this section](../reviews/histogram-constants.md#review-of-section-3f). The [certificate](../sim/constc/chord.py)
uses the mean height of one parabolic chord from section 3c and a
one-dimensional Gaussian integral. No human has read this.

The noise $Q$ is the integrated squared slope of the polygon. Test that slope against
a smoothed version of white noise. At each time only the derivative of
the test function multiplies the chord error. Conditioning on that one
normal variable fixes the sign of the error that matters. The remaining
random part costs at most the mean height of a Brownian chord with a
parabolic penalty.

### Testing the slope

Extend the path to two-sided Brownian motion. Fix $b,k>0$ and put
$$
 H(x)=\frac{kb}{2}(1+b|x|)e^{-b|x|},\qquad
 p(t)=\int_{\mathbb R}H(t-s)\,dW_s,\qquad
 \sigma^2=\int H'^2=k^2 b^3/8 .
$$
We have $\mathbb E p(t)^2=\int H^2=5k^2b/8$ and $p'$ is the
convolution with $H'$. For a pathwise $C^1$ version, integrate by parts
against $W$ and differentiate under the integral using exponential decay
of the first two derivatives. For any pinned polygon $v$ from section 3a,
$$
 Q\ge 2\int_0^T p v'-\int_0^T p^2
 =2[pW]_0^T-2\int_0^T p'W-\int_0^T p^2
   -2\int_0^T p'(v-W).
$$
The first two terms on the right have combined expectation $2TH(0)$.
Indeed $\mathbb E[p(T)W(T)]=\int_0^T H(s)\,ds$ and
$\mathbb E[p'(t)W(t)]=H(t)-H(0)$. This avoids any adaptedness assumption.

At an interior time $t$ use the left and right increments $X,Y$ and
chord error $\Delta(u,w)$ of section 3c. Since $\int uw/2=B$, subtract
from $kb-5k^2b/8$ at most the expected charge
$$
 \mathbb E\sup_{u,w>0}\{2p'(t)\Delta(u,w)-uw/2\}
$$
to get a lower bound on $A(T)/T$. This holds before taking infima:
the supremum bounds every bin containing $t$, and includes zero by
a limit. Rational distances suffice, so it is jointly measurable.
Stationarity makes its expectation independent of $t$.

### Conditional charge

Both $\operatorname{Cov}(p'(t),X(s))$ and
$\operatorname{Cov}(p'(t),Y(s))$ equal $H(0)-H(s)$ for $s>0$ by
integration of $H'$. Given $p'(t)/\sigma=r$, the two paths therefore
have the same mean function $r(H(0)-H(s))/\sigma$.
Their centered parts are independent of the conditioning variable,
but can depend on each other. Add to **both** centered paths the
same function $Z(H(0)-H(s))/\sigma$ for a single fresh standard normal
$Z$. They now have the original joint law of two independent Brownian
motions. By conditional Jensen this addition can only increase the
expected supremum, which is convex in the path values. Apply this
first to finitely many rational pairs and include the zero option.

Write $\delta(u,w)$ for the chord of this restored pair after multiplying
both paths by the sign of $r$. Put
$$
 L(y)=1-(1+b\sqrt y)e^{-b\sqrt y},\qquad
 L'(y)=b^2 e^{-b\sqrt y}/2 .
$$
The function is increasing and concave. The weighted mean of $u^2,w^2$
with the chord weights $w/(u+w),u/(u+w)$ is $uw$. Thus the conditional
mean part of the charge is at most $kb r^2 L(uw)$ for every pair.

For a finite list the conditional mean charge is therefore bounded by
the expectation of the maximum of
$$
 2\sigma |r|\delta(u,w)+kb r^2 L(uw)-uw/2.
$$
Choose a maximizing pair from that list, with $u=w=\delta=0$ for the zero option. Put $y=\mathbb E[uw]$ at
fixed $r$, and write $A=\mathbb E F_1$ for the height in section 3c.
Every curvature $c>0$ gives
$$
 \mathbb E\delta(u,w)\le A c^{-1/3}+cy,\qquad
 \mathbb E\delta(u,w)\le4(A/3)^{3/4}y^{1/4}
$$
by scaling and minimization, including the limit for $y=0$.
Jensen gives $\mathbb E L(uw)\le L(y)$. Passing to all pairs by
monotone convergence proves, for a standard normal $Z$,
$$
 C\ge b(k-5k^2/8)-\mathbb E G(|Z|),\qquad
 G(r)=\max_{y\ge0}\left\{D r y^{1/4}+kb r^2 L(y)-y/2\right\},
 \quad D=8\sigma(A/3)^{3/4}.
$$

### Computing the bound

For $A$ use (11) with lower integration endpoint zero and the height
$x$ in place of $(x+uw)^3-h$. Its numerator becomes
$-2\int_0^\infty x f\,\partial_z f\,dx=-U_1'(z)$. With
$m=d'/d$, the recurrences in section 3c give
$$
 U_0=m^2-z/2=-m',\quad U_1=-(m+2zU_0)/6,\quad
 -U_1'=(U_0+2zU_0')/6,\quad U_0'=-2mU_0-1/2 .
$$
The absolute numerator on the imaginary axis is bounded by its value
at zero, by the positive measure in (9). The same tail estimate as in
section 3c and complex ball integration through frequency 32 give
$A<0.52712$.

Use $b=0.794$, $k=0.469$ and the certified upper endpoint for $A$.
For $0\le r\le10$ the expression in braces is concave in $y$ with
negative derivative at 256 even at $r=10$. Its value at any $0<y\le256$
plus 256 times the absolute derivative therefore bounds $G(r)$ above.
Floating-point bisection only chooses the tangency point. The program
evaluates the bound with balls. At zero take $G(0)=0$.

As a supremum of convex quadratics, $G$ is convex in $r$. Integrate
the chords of the upper estimates on 2048 equal subintervals of
$[0,10]$ using the half-normal probability and first moment on each.
Beyond 10 use $G(r)\le r^2$. Indeed $D<1$, $kb<0.38$, and $y^{1/4}\le1+\sqrt y$ gives
$G(r)\le Dr+(D^2/2+kb)r^2$. The result is
$\mathbb E G(|Z|)<0.0993691$, giving the claimed lower bound.

## 3g. Choosing curvature after seeing the path

**Computer-assisted.** $C>0.16844$. The [certificate](../sim/constc/curvature.py)
also gives a ceiling of $0.166084$ for the formula in section 3f even if we
vary the kernel. The ceiling concerns that formula alone. AI agents
[reviewed this section](../reviews/histogram-constants.md#review-of-section-3g).
No human has read this.

Two steps give the improvement. First, a constant slope on a bin cannot
track all the variation in the smooth test function $p$. We keep part of
the squared error discarded in section 3f. Second, we let the parabola
depend on the restored Brownian paths. This uses the distribution of
the product of the two contact distances in place of its mean.

### Variation within a bin

Use the even kernel given on $s\ge0$ by
$$
 \begin{aligned}
 P(s)&=\begin{cases}
 m+\alpha(d^2-s^2),&s\le d,\\
 m(1+z(s-d))e^{-b(s-d)},&s>d,
 \end{cases}\qquad \alpha=\frac{m(b-z)}{2d},\\
 f(s)&=a(1-e^{-s/a}),\qquad
 H(s)=P(s)+j\left[a^2-f(s)^2(1-ke^{-s/a})\right],\\
 (m,d,b,z)&=(.163,.7106,.6953,.334),\qquad
 (a,k,j)=(1.0774,.4999,.007439).
 \end{aligned}
$$
Write $V,\sigma^2,\tau^2$ for the squared norms of $H,H',H''$.
The test function $p$ of section 3f has a $C^2$ version. Indeed $H$ is
$C^1$ and $H''$ is piecewise smooth of bounded variation. Integrating
against $W$ by parts gives continuous versions of $p,p',p''$ by convolving
$W$ with the first three distributional derivatives of $H$, the last a
signed measure. Exponential decay controls the tails. Their variances
are the three squared norms.

On each bin with endpoint distances $u,w$ put $q=k f(u)f(w)$. It vanishes
at both ends and $q''=-k(e^{-u/a}+e^{-w/a})$. Test $v'-p$ against
$(qp')'$ on that bin. Since $v'$ is constant, integration by parts gives
$$
 \int(v'-p)^2\ge 2\int q(p')^2-\int ((qp')')^2
 =\int (2q+q q'')(p')^2-\int q^2(p'')^2 .
$$
For the last equality integrate the cross term $q q'((p')^2)'$.

We claim the first integral pays for the contribution of $H-P$ to the
conditional mean of $2p'\Delta$. Indeed, put $U_0=f(u)/a$, $V_0=f(w)/a$
and $\lambda=1-k$. Then
$$
 \frac{2q+q q''}{2ka^2}
 =U_0V_0\left(\lambda+\frac k2(U_0+V_0)\right)
 \ge \frac{wU_0^2(\lambda+kU_0)+uV_0^2(\lambda+kV_0)}{u+w}.
$$
To see this take $U_0\le V_0$. The difference times $u+w$ factors as
$$
 (V_0-U_0)\left[wU_0(\lambda+kU_0+kV_0/2)
                 -uV_0(\lambda+kV_0+kU_0/2)\right].
$$
For $g(x)=-\log(1-x)/x$, comparison of power series gives $g'\ge g/2$.
Hence $wU_0/(uV_0)=g(V_0)/g(U_0)\ge1+(V_0-U_0)/2$.
This suffices since $\lambda\ge k$. Now $j<k\sigma^2$ by the certificate.
For $p'/\sigma=r$ the conditional mean from $H-P$ is exactly the
right side of the inequality times $2ja^2r^2$, proving the claim
pointwise in the candidate distances.

### Cost of the second derivative

Set $x=\sqrt{uw}/a$, $D=.173(2.0604)^2$, $Z=p''/\tau$ and
$g(x)=(1-e^{-x})^4$. We have $q^2\le k^2a^4g(x)$ by concavity of
$t\mapsto\log(1-\exp(-e^t))$, whose derivative is $e^t/(\exp(e^t)-1)$.
It follows that
$$
 q^2(p'')^2 \le (1-\eta)uw/2+
 k^2a^4\tau^2\sup_{x\ge0}\{g(x)Z^2-Dx^2\},
 \qquad \eta=1-2Dk^2a^2\tau^2 .
$$
Take the expectation of the last term **before** conditioning. This
works for bins selected from the entire path. We use the following upper
bound $E_0$ on this expectation.

For $x_0=1.256$ we have $g(x)\le .16592x^2$ everywhere. Indeed
$g(x)/x^2$ is maximized at the positive root of $e^x=1+2x$, which
exceeds $x_0$, and there the ratio is $(4x/(1+2x)^2)^2$, decreasing
as a function of the root above $x_0$. Put $T(v)=\mathbb E(Z^2-v^2)_+$
for a standard normal $Z$. Up to $x_0$ use the ratio bound and
$g(x)\le g(x_0)$. Beyond $x_0$ add the integral of the positive
part of the derivative of $g(x)Z^2-Dx^2$. Thus an upper bound divided
by $k^2a^4\tau^2$ is
$$
 g(x_0)T\left(\sqrt{D/.16592}\right)+
 \int_{x_0}^\infty g'(x)T\left(\sqrt{2Dx/g'(x)}\right)\,dx .
$$
The ratio $x/g'(x)$ increases there since $(1+x)(e^x-1)>3x$
at $x_0$ and the difference increases thereafter. For $E_0$ round
the integral up by taking $T$ at each left endpoint $x_0+i/200$ for
$0\le i<500$ and using increments of $g$ as weights, with final right
endpoint infinity. The certificate gives $\eta>.99474$, $E_0<.000108$.

### Curvature chosen for each realization

Apply section 3f with the correction above. The remaining mean uses
$L(y)=P(0)-P(\sqrt y)$, increasing and concave since $-P'(s)/(2s)$
is constant up to $d$ and decreases thereafter by $b>2z$.
Use the same Gaussian restoration and chord weights as there.
For $r=|p'|/\sigma>0$ the remaining charge is bounded in expectation by
$$
 \mathbb E\sup_{u,w>0}\{2\sigma r\delta(u,w)+j_r(uw)\},
 \qquad j_r(y)=2r^2L(y)-\eta y/2,
$$
where $\delta$ uses two independent Brownian motions. Thus we subtract
the average of this bound from $2H(0)-V-E_0$.

Let $F_c$ be the penalized height from section 3c on these paths.
For $c_*= \eta/(4\sigma r)$ and $0<c\le c_*$ put
$$
 J(c)=\sup_{y\ge0}\{2\sigma r c y+j_r(y)\},
 \qquad B(c)=2\sigma r F_c+J(c).
$$
Every $B(c)$ bounds the pathwise supremum. We can take its infimum
**inside** the expectation. This introduces only one random variable
in the calculation, $Y=UV$ from section 3c.

Indeed $B$ is nonnegative and convex, finite and continuous up to $c_*$
since $J(c)\uparrow J(c_*)$ by taking the supremum over finite $y$.
For $0<e<c_*$,
$$
 \min_{[e,c_*]}B=B(c_*)-\int_e^{c_*}(B'(c))_+\,dc .
$$
This integrates the rise after a minimum. By Tonelli the expected minimum
uses only the endpoint mean and the marginal derivative laws almost
everywhere. We can therefore replace $F_c$ in this calculation by
$3Y c^{-1/3}$. Indeed $\mathbb E Y=\mathbb E F_1/3$ by (6), and at
each fixed $c$, $F'_c=-U_cV_c$ has law $-Y c^{-4/3}$ by Brownian
scaling. Both functions are convex. Let $e\downarrow0$, using the
integrable right endpoint values for domination.

After replacement the infimum equals
$$
 G(r,Y)=\max_{y\ge0}\{8\sigma r Y^{3/4} y^{1/4}+j_r(y)\}.
$$
For each $y$, minimizing $6\sigma r Yc^{-1/3}+2\sigma r c y$ over
all $c>0$ gives the first term. Conversely the maximizing $y$ is positive
for $Y>0$ and its stationarity gives $2\sigma r (Y/y)^{3/4}=-j_r'(y)$.
Thus $c=(Y/y)^{3/4}$ lies in $(0,c_*]$ and the same $y$ attains $J(c)$.
With $G(0,Y)=0$ this proves, for $Z$ standard normal independent of $Y$,
$$
 C\ge 2H(0)-V-E_0-\mathbb E G(|Z|,Y).
$$

### A polynomial bound and its expectation

Let $R(Y)$ be the degree nine polynomial in the certificate. We check
$\mathbb E_Z G(|Z|,Y)\le R(Y)$ for every $Y\ge0$. As in section 3f,
interpolate in $r$ by convexity on 1024 equal intervals of $[0,8]$.
At any positive node use a tangent $L(y)\le B_0+Jy$ with
$c=(\eta-4r^2J)/(4\sigma r)>0$. The previous infimum gives the line
$$
 G(r,Y)\le 2r^2 B_0+6\sigma r Y c^{-1/3}.
$$
On the tail $r\ge8$ take $B_0=P(0)$ and $J=0$. Since $4\sigma<\eta$,
$c^{-1/3}\le r$ and the half-normal second moment suffices.
Integrating the lines gives an affine upper bound in $Y$. The program
chooses tangents by floating-point bisection targeting the middle of
each proposed interval in $Y$, then verifies the lines with balls.
Subtract the line from $R$ and check positivity of all Bernstein
coefficients on the interval, bisecting if needed. This covers $[0,4]$
in 53 intervals. Above 4 use a line targeted at 4 and positive power
coefficients in $Y-4$.

For the expectation of $R$ return to the Airy notation $f,d,m=d'/d$
of sections 3c and 3f. Integrating the Wronskian in $x$ gives
$$
 \int_0^\infty f(z,x) f(w,x)\,dx
 =\frac{m(w)-m(z)}{z-w}
 =-\int_0^1 m'(tz+(1-t)w)\,dt .
$$
Indeed $f_{xx}=(4x+2z)f$, $f(z,0)=1$ and $f_x(z,0)=2m(z)$.
Differentiate $i$ times in each argument, then apply the negative
derivative along the diagonal for the factor $u+w$ in (9).
The moment bounds of section 3c justify these steps. For $\mathbb E Y^i$
use (11) with numerator
$$
 \frac{(i!)^2}{(2i+1)!}\,m^{(2i+2)}(z).
$$
Compute the Taylor coefficients from $m'=z/2-m^2$. Combine the numerators
linearly for $R$ on $[0,32]$. On the tail bound each moment numerator
by its value at zero before multiplying by the absolute polynomial
coefficient, and iterate the bound on $|d(it)|^2$ of section 3c six times.

The program integrates the squared kernel and derivative norms by
expanding in polynomials times exponentials on the two pieces.
Running [curvature.py](../sim/constc/curvature.py) with python-flint 0.9.0 gives
$2H(0)-V-E_0>.27103606$ and $\mathbb E R(Y)<.10259294$, as required.

### What changing the kernel alone can achieve

Here is the ceiling for the argument of section 3f. Consider its formula
with any even $H\in H^1(\mathbb R)$, $r=|Z|$ and $D=8(\mathbb E Y)^{3/4}$,
$$
 2H(0)-\|H\|_2^2-\mathbb E\sup_{y\ge0}
 \{D\|H'\|_2 r y^{1/4}+2r^2(H(0)-H(\sqrt y))-y/2\}.
$$
Even allowing kernels for which the concavity argument would fail,
this expression is below $0.166084$.

Choose a positive step function $s=s(r)$ and put
$\nu=\mathbb E[r^2(\delta_s+\delta_{-s})/2]$. Testing $y=s^2$ bounds
the expression above by
$$
 \mathbb E[s^2]/2+2\int H\,d\nu-\|H\|_2^2-D\|H'\|_2\mathbb E[r\sqrt s].
$$
Let $q=2.115$, $f=\nu*e^{-|\cdot|/q}/(2q)$, $g=q^2f'$.
Then $g'=f-\nu$ distributionally, so
$\int H\,d\nu=\int Hf+\int H'g$. If $2\|g\|_2\le D\mathbb E[r\sqrt s]$,
Cauchy–Schwarz and completion of the square give the upper bound
$\mathbb E[s^2]/2+\|f\|_2^2$.

Use the twenty heights in the certificate divided by 1000 on nineteen
equal intervals of $[0,4)$ and on $[4,\infty)$. For two atoms of $\nu$
at distance $qx$, the kernels in the double sums for the squared norms
of $f,g$ are $(1+x)e^{-x}/(4q)$ and $q(1-x)e^{-x}/4$ respectively,
by integrating the two translated exponentials and their derivatives.
The certificate checks the norm condition and gives
$\mathbb E[s^2]/2+\|f\|_2^2<0.166084$.

## 3h. Conditioning and shifting the chord

**Computer-assisted.** $C>0.170245$. An AI agent [reviewed this argument](../reviews/histogram-constants.md#review-of-section-3h-and-proposition-11).
No human has read this. The
[certificate](../sim/constc/conditional_shift.py) uses the two contact
distances in section 3c, choosing one with its weight in the chord.

Restoring the missing Gaussian component by Jensen loses information
about the sign of the chord. Instead we restore it at a shifted value
and bound the expense of this shift using the two contact distances.

Use section 3g through the second derivative bound with
$(m,d,b,z,a,k,j)=(.1667,.6807,.6713,.2837,1.017,.4999,.007923)$
and the same allowance $.173(2.0604)^2$.
Write $L(s)=P(0)-P(s)$ and $D(s)=H(0)-H(s)$ here, with argument
**distance**. For a function $A$ put
$[A]=(wA(u)+uA(w))/(u+w)$. Both $D$ and $L$ are bounded, with
$0\le L\le D$. At a fixed observation time, regress the two
Brownian motions on $p'/\sigma$ as in section 3f. Let $\Delta_0$ denote
the chord of the centered pair. Given $r=|p'|/\sigma$, flip both
centered paths by the sign of $p'$, which preserves their joint law.
Then the expected charge still to be deducted from $2H(0)-V-E_0$
is bounded by the half-normal average of
$$
 R(r)=\mathbb E\sup_{u,w>0}
 \{2\sigma r\Delta_0(u,w)+2r^2[L]-\eta uw/2\}.
$$
Indeed, the variation within a bin pays for $2r^2[D-L]$ as in section 3g.
The supremum retains the two chord weights.

### A normal shift inequality

Let $N$ be standard normal with density $\phi$ and distribution
function $\Phi$. For any real $x$ put
$$
 \lambda=\Phi(x)/\phi(x),\qquad
 t=\phi(x)+x\Phi(x)+\lambda(1-\Phi(x)).
$$
For every convex increasing Lipschitz function $M$,
$$
 M(t)\le\mathbb E M(N)+\lambda\mathbb E M'(N).
$$
To see this, test $(s-y)_+$ as a function of $s$. For $y<t$ the right
side minus the left is
$\phi(y)+y\Phi(y)+\lambda(1-\Phi(y))-t$, minimized at $y=x$ with
value zero. Its derivative is $\Phi(y)-\lambda\phi(y)$ and the ratio
$\Phi(y)/\phi(y)=\int_0^\infty e^{yv-v^2/2}\,dv$ increases.
For $y\ge t$ the claim is immediate. Letting $y\to-\infty$ gives
$t\le\lambda$, so the inequality also holds for affine functions
of nonnegative slope. Approximate by convex linear interpolation on
expanding intervals with mesh tending to zero, extending the first and
last segments linearly. Each interpolant is an increasing affine
function plus a nonnegative combination of these positive parts. Pass
to the limit by the common Lipschitz bound and convergence of slopes
at differentiability points. We may also use $\lambda=t=0$ by Jensen.

### Paying for the derivative

For fixed $r>0$ choose $t,\lambda$ as above and $B,J$ with
$$
 rL(s)-tD(s)\le B+Js^2\quad(s\ge0),\qquad
 c=(\eta-4rJ)/(4\sigma r)>0.
$$
Since $[s^2]=uw$, we get $R(r)\le2r(B+\sigma\mathbb E M(t))$ with
$$
 M(v)=\sup_{u,w>0}\{\Delta_0(u,w)+v[D]/\sigma-cuw\}.
$$
At an independent normal $N$ the two paths after adding $ND/\sigma$
are independent Brownian motions, so $M(N)$ has the law of $F_c$.
Consequently $M$ is finite almost surely for all arguments, since
its defining slopes lie between zero and $H(0)/\sigma$. It is convex
and increasing. At $N$ the supremum is attained almost surely by section 3c. Conditional on
the centered pair, $N$ avoids the nondifferentiability points of $M$
almost surely. Thus $M'(N)$ is
$[D]/\sigma$ at the maximizing pair.

Let $S$ equal $U$ with probability $V/(U+V)$ and $V$ otherwise, given
the two contact distances $U,V$ at curvature one in section 3c.
By Brownian scaling the distances for $c$ have law $c^{-2/3}(U,V)$.
Applying the shift inequality conditionally gives
$$
 R(r)\le2r\{B+\sigma c^{-1/3}\mathbb E F_1+
                 \lambda\mathbb E D(c^{-2/3}S)\}.
$$
The parameters may depend on $r$. Increasing the shift reduces the
deterministic chord charge at the expense of the last term.

For $\mathbb E S^i$, the factor $u+w$ in (9) cancels the denominator
of the chord weight. By symmetry the numerator in (11), with lower
endpoint zero, becomes
$$
 2(-1)^{i+1}\int_0^\infty f_i(z,x) f_1(z,x)\,dx
 =\frac{2(-1)^i}{(i+1)(i+2)}m^{(i+2)}(z).
$$
Here $m=d'/d$ in the Airy notation. Differentiate the Wronskian of
section 3g $i$ times in one argument and once in the other, using
$\int_0^1 u^i(1-u)\,du=1/((i+1)(i+2))$. Use the same moment and
tail justifications as there.

### Numerical bounds

Each candidate in the supremum defining $R$ is convex in $r$ since
$L$ is nonnegative. Thus $R$ is convex. Interpolate with 384 equal steps
from 0 to 6. At zero take zero. Above 6 take $t=\lambda=J=0$ and
$B=rP(0)$, giving $R(r)\le r^2$ since $P(0)<.19$,
$4\sigma<\eta$ and $\mathbb E F_1<.52712$. The certificate takes $t=\lambda=0$ and
$J=\alpha r$ below $r=1/2$. Starting at $1/2$, it interpolates $x,J$
from tables at steps of $1/8$, raises $J$ to at least $.003(r-t)$
and checks $0\le t\le r$. The table entries are trial values. Only
the inequalities verified with balls enter the bound.
To bound $B$ on $[0,8]$, interpolate $rL-tD-Js^2$ at steps of
$1/128$, adding the second derivative bound times the squared step
divided by eight. The function is continuously differentiable and
piecewise twice differentiable. Indeed $|L''|\le.1$ by bounding
the pieces by $2\alpha$ and $mb(b-z)$, and $|D''|\le.22$ since the
correction contributes at most $j(6+18k)$ on expanding the exponentials.
Above 8 use $(r-t)P(0)-64J\le0$.

This gives a constant plus the expectation of a positive weighted
sum of $D(c^{-2/3}S)$ at different curvatures. Upper bound that sum
by the degree twelve polynomial in the certificate. On $0\le S\le4$
interpolate at steps of $1/256$, again adding the second derivative
correction, and check the polynomial minus each line by its Bernstein
coefficients. Above 4 bound $D$ by $H(0)$ and check positive power
coefficients in $S-4$. Use the Airy formula above to integrate the
polynomial. The results are
$$
 2H(0)-V-E_0>.27844314,\qquad
 \mathbb E R(|N|)<.09716620+.01103189,
$$
which give the bound.

## 3i. A second derivative from moving contacts

**Computer-assisted.** $C>0.172263$. An independent AI agent
[reviewed this section](../reviews/histogram-constants.md#moving-contacts-and-the-bin-test).
No human has read this. The
[certificate](../sim/constc/second_order.py) also applies to the
[grid correction](constant-c.md#using-the-second-derivative).

Section 3h pays for a shift of size $t$ at a rate $\lambda\ge t$
times the mean derivative of the maximum. Here we pay $t$ times that
derivative and a separate cost for changes in slope. Moving a contact
changes both the slope and the product of the contact distances.
This lets us bound the second derivative in the normal variable by
a first derivative in the curvature. The latter needs only the law
of the single contact sampled in section 3h.

### A shift with a second derivative

Write $m_0(x)=\Phi(x)/\phi(x)$, where $\Phi,\phi$ are the standard
normal distribution function and density. For any real $x$ set
$$
 t=x+\frac{m_0(x)}{1+xm_0(x)},\qquad
 \mu=\frac{m_0(x)^2}{1+xm_0(x)}-1.
$$
For a convex Lipschitz function $M$ and standard normal $N$,
$$
 M(t)\le \mathbb E M(N)+t\mathbb E M'(N)+\mu\mathbb E[N M'(N)].
 \tag{20}
$$
The last expectation is the integral of the normal density against
the second derivative measure. To prove (20), test $M(v)=(v-y)_+$.
For $y<t$ the required inequality is $(t-y)m_0(y)\le 1+\mu$.
The derivative of the left side is $t m_0'(y)-m_0''(y)$ since
$m_0'=1+ym_0$. The ratio $m_0''/m_0'$ is strictly increasing by
Cauchy–Schwarz applied to
$m_0(y)=\int_0^\infty e^{yz-z^2/2}\,dz$. At $x$ the ratio is $t>0$.
The maximum therefore occurs at $x$, with value $1+\mu$.
This maximum exceeds one since $(t-y)m_0(y)>1$ for sufficiently
negative $y$ by $m_0(-v)=1/v+O(v^{-3})$ as $v\to\infty$
(use $1-z^2/2\le e^{-z^2/2}\le1$). For $y\ge t$ the claim follows
from positivity. Affine functions give equality. Linear interpolation
and dominated convergence as in section 3h prove (20).

### How a contact changes the slope

Use $D$ and the chord weights $[\,\cdot\,]$ of section 3h. We need
$D(0)=D'(0)=0$, bounded $D$ and Lipschitz $D'$. Put
$$
 a_0(s)=(D(s)/s)',\quad I(s)=\int_0^s a_0(v)^2\,dv,\quad G(s)=s I(s).
$$
For the kernels here $a_0$ extends continuously to zero. It is bounded
by $\|D''\|_\infty/2$ since $a_0(s)=\int_0^1 vD''(sv)\,dv$.
At a pair $(u,w)$ denote $[D],[G],uw$ by $d_1,g_1,y$. If neither
distance decreases, then
$$
 (\Delta d_1)^2\le \Delta y\,\Delta g_1. \tag{21}
$$
Indeed, associate to the pair the measure
$$
 d\nu_{u,w}(s)=\frac{uw}{u+w}
       \big(\mathbf 1_{(0,u)}(s)+\mathbf 1_{(0,w)}(s)\big)\,ds .
$$
Since $D(s)/s=\int_0^s a_0(t)\,dt$, the integrals of $1,a_0,a_0^2$
against this measure are exactly $y,d_1,g_1$. Both the prefactor
and the sum of indicators are nondecreasing in each distance.
Thus the difference of the measures is positive, and Cauchy–Schwarz
on that difference gives (21). The zero chord has the zero measure.
There is no sign condition on $a_0$ or $\Delta d_1$.

Fix the centered paths of section 3h. First restrict the choices to
the Cartesian product of two finite sets of positive distances and
the zero chord. As a function of normal coordinate $v$ and curvature
$c>0$ consider
$$
 \sigma M_c(v)=\max\{\sigma\Delta_0(u,w)+v d_1-\sigma c y\}.
$$
At a fixed $(v,c)$ write $h=\sigma M_c(v)$. For the two centered paths
$X_0,Y_0$ put $Z_-(u)=\sigma X_0(u)+vD(u)-\sigma cu^2$ and
$Z_+(w)=\sigma Y_0(w)+vD(w)-\sigma cw^2$. Subtract $h$ from each
chord and multiply by $(u+w)/(uw)$ to get
$$
 \frac{Z_-(u)-h}{u}+\frac{Z_+(w)-h}{w}\le0 .
$$
If a positive pair gives equality, each summand must be maximal on
its own grid. Conversely every combination of maximizers then gives
equality. The Cartesian product restriction is essential here.

Among tied pairs the smallest product $y$ therefore comes from the two
nearest contacts (or the zero chord if tied), and the largest from the
two farthest. These extreme pairs are ordered even if some other tied
pairs are incomparable. Both extremes are unique. At a multiple tie the extreme
products differ, so increasing $c$ slightly at fixed $v$ selects
the smallest, and decreasing it selects the largest. Indeed the slopes
in $c$ are $-\sigma y$ and all nonwinning candidates have a strict gap on
this finite grid. This also excludes ties throughout an open cell
or along a segment of constant $v$.

Record the winning $d_1,g_1,y$ on each open cell. Each edge is a graph
$c=b(v)$. Take jumps from above the graph to below it, so $\Delta y>0$.
Equating the two winning planes along the edge gives
$b'=\Delta d_1/(\sigma\Delta y)$. Locally the jump term of $d_1$ is
$\Delta d_1\mathbf 1_{\{c<b(v)\}}$. Hence with respect to the measure
$\delta_{b(v)}(dc)\,dv$ the edge contributions to $\partial_v d_1$
and $-\sigma^{-1}\partial_c g_1$ have respective densities
$$
 \Delta d_1\, b'=\frac{(\Delta d_1)^2}{\sigma\Delta y}
 \ \le\ \frac{\Delta g_1}{\sigma}
$$
by (21) for the two extreme pairs. This includes horizontal edges.
Integrating by parts on each polygonal cell gives no mass at vertices.
Test $\partial_v d_1\le-\sigma^{-1}\partial_c g_1$ against
$\phi(v)\psi(c)$ for nonnegative smooth
$\psi$ compactly supported in $(0,\infty)$. The grid values are bounded,
so we can first cut off the normal density and then remove the cutoff.
Using $-\phi'(v)=v\phi(v)$ and averaging over the centered paths gives,
in distributions on $c>0$,
$$
 \mathbb E[N d_1(N,c)]\le -\sigma^{-1}
                   \frac{d}{dc}\mathbb E g_1(N,c). \tag{22}
$$

At $v=N$ we restore both paths with the **same** independent normal.
The restored pair has the Brownian law of section 3c, though it need
not be independent of $N$. Increase the two grids to dense sets, keeping
distance one in each. At a positive winning pair the two maxima in the
display for $Z_-,Z_+$ are opposite, giving the supporting slope after
division by $\sigma$. Testing distance one on either side thus gives
the bounds of section 3c uniformly over the grids and over compact
curvature intervals. The distances are dominated by a random variable
with all moments. At each fixed $c$ the increasing maxima tend to
$\sigma F_c>0$, so no subsequential limit has a zero endpoint.
Uniqueness at that $c$ gives almost sure convergence of the contacts.

Now $|Nd_1|\le |N|\|D\|_\infty$ and
$0\le g_1\le uw\|a_0\|_\infty^2$. Dominated convergence passes (22)
to the full supremum against the same tests. The left side is continuous
by the same compactness argument for any sequence of curvatures converging
to a fixed $c$, using uniqueness only at the limit.
On the right, Brownian scaling gives $\mathbb E g_1=\mathbb E G(s)$
for $s=c^{-2/3}S$ with $S$ from section 3h. Since $G'(s)=O(s)$ and
$\mathbb E S^2<\infty$, we may differentiate under the expectation
using $ds/dc=-2s/(3c)$. Both sides of (22) are now continuous, so
we obtain at every fixed curvature
$$
 \mathbb E[N d_1(N,c)]\le\frac{2}{3\sigma c}\mathbb E[sG'(s)].
$$

### The charge and its certificate

Take $B,J,c$ as in section 3h with the new $t$. For the full supremum,
$\sigma M_c'(N)=d_1(N,c)$ almost surely as in that section. Applying
(20) conditionally to $\sigma M_c$ and then using (22) gives
$$
 R(r)\le 2r\left(B+\sigma c^{-1/3}\mathbb E F_1+
      t\mathbb E D(s)+\frac{2\mu}{3\sigma c}\mathbb E[sG'(s)]\right).
$$
Here $c$ denotes curvature throughout, unrelated to the grid correction.
Use the kernel in section 3g with
$(m,d,b,z,a,k,j)=(.173,.5856,.6834,.3106,1.01,.4999,.008243)$
and the same allowance for the second derivative of the slope test.
The program checks $j<k\sigma^2$. The corrected base
$2H(0)-V-E_0$ exceeds $.28384618$.

Use the interpolation and tail argument of section 3h with 768 equal
steps in $r$ through 6 and steps of $1/512$ in the intercept calculation
through distance 8. In the intercept calculation use the looser bound
$.30$ on $|D''|$.
On $7/8\le r<27/8$ use (20). Elsewhere retain the
rule of section 3h. The two transitions have separate table values
on their two sides. The tail check for the intercept uses
$(r-t)_+P(0)\le64J$, valid also when the shift exceeds $r$.
The weights now multiply both $D(s)$ and $sG'(s)$.

Here are details of the interpolation checks for these terms. Use
$|L''|\le.12$ and $|D''|\le M=.26$, with third and fourth derivatives
of $D$ bounded in absolute value by 1 and 2 on each piece. For $L$ use
$2\alpha$ for the second derivative and zero for higher orders on the
first piece, and
$mb^{n-1}(|b-nz|+z/e)$ on the second for orders $n=2,3,4$.
The remaining contribution is bounded by
$j a^{2-n}(2+k+2^n(1+2k)+3^n k)$.

On $0\le S\le4$ take steps of $1/1024$. Write $h$ for the corresponding
step in $s$ and $A(s)=s a_0(s)$. Use the following absolute interpolation
errors for the lines joining endpoint values.

| Cell in $s$ | $a_0$ | $A$ |
|---|---:|---:|
| Before $d$, or a smooth kernel on the whole half-line | $h^2/16$ | $h^2/6$ |
| After $d$ | $14h^2/8$ | $2.1h^2/8$ |
| Crossing $d$ | $1.1h/2$ | $.45h/2$ |

Indeed, before $d$ the integral for $a_0$ gives $|a_0'|\le1/3$
and $|a_0''|\le1/2$. After $d$ differentiate $s a_0'=D''-2a_0$
to get $|a_0'|\le2M/d$ and $|a_0''|\le1/d+6M/d^2$.
Also $A'=D''-a_0$. Use the second derivative bound times $h^2/8$
on smooth cells and the Lipschitz bound times $h/2$ on crossing cells.

For either square use the line joining the squared absolute endpoint
values after adding the corresponding error to each absolute value.
If the resulting line for $a_0^2$ has heights $b_0,b_1$, integrate
it and bound the primitive by its chord plus $h|b_1-b_0|/8$.
Multiplying this increasing affine upper bound by $s$ gives a convex
quadratic, bounded by its chord. Add the line for $A^2$ to bound
$sG'(s)=sI(s)+A(s)^2$. Interpolate $D$ with error $Mh^2/8$.

Finally compare the weighted sum of all these lines with a degree
fourteen polynomial. Add the largest deficit among the Bernstein
coefficients on all cells to its constant term, if positive.
For $S\ge4$ check the power coefficients in $S-4$ using $D\le H(0)$
and $sG'(s)\le M^2s^2/2$. Take the polynomial expectation as in
section 3h. The constant and polynomial costs are below
$.09392880$ and $.01765371$, respectively, giving the result.

## 3j. A test using both ends of the bin

**Computer-assisted.** $C>0.172567$. An independent AI agent
[reviewed this section](../reviews/histogram-constants.md#moving-contacts-and-the-bin-test).
No human has read this. The
[certificate](../sim/constc/bin_test.py) uses exact integer polynomials
for the two endpoint distances and interval arithmetic for the cost.

The chord slope is constant over a whole bin. In section 3g this paid
for part of the conditional mean through a test $q$ vanishing at the
ends. Here we choose $q$ by solving $q''=k^2q-1$ on the bin. This keeps
$q$ bounded on long bins and gives a simple expression for the gain
$2q+qq''$. We can now choose the smoothing kernel separately.

### From a bin to one distance

Set $k=1.627$, $x=ku$, $y=kw$ and
$$
 Q_0=k^2q=1-\frac{\cosh((x-y)/2)}{\cosh((x+y)/2)}
         =\frac{2}{1+\coth(x/2)\coth(y/2)} .
$$
Along the bin $u$ increases and $w$ decreases at unit speed.
With the chord weights of section 3h we have
$$
 2q+qq''=\frac{Q_0+Q_0^2}{k^2}\ge 2[R_0],\qquad
 R_0(s)=\frac{s^2(6+(ks)^2)}{24+6(ks)^2+(ks)^4}. \tag{23}
$$
Here is the polynomial check, including arbitrarily unequal distances.
Write $A(x)=24+4x^2$, $B(x)=24+6x^2+x^4$ and
$E(x)=720\sum_{i=0}^5 x^i/(i+1)!$.
Then $x\coth(x/2)=x+2x/(e^x-1)\le x+1440/E(x)$. Hence
$Q_0\ge2xyV_0/W_0$ where
$$
 V_0=E(x)E(y),\qquad W_0=xyV_0+(xE(x)+1440)(yE(y)+1440).
$$
Substitute this lower bound into (23), clear denominators and
cancel $xy$. It suffices to check
$$
 4V_0(W_0+2xyV_0)(x+y)B(x)B(y)
 \ge W_0^2(xA(x)B(y)+yA(y)B(x)).
$$
In each variable separately substitute $i+t/(1+t)$ for $i=0,1,2,3$
or $4+t$, with $t\ge0$. Multiply by $(1+t)$ to the degree in the
corresponding variable for each fractional substitution. All power
coefficients of the difference are nonnegative on all fifteen pairs
up to symmetry. The zero endpoints also follow by continuity.

### Controlling the derivative cost

For fixed $uw$ the largest $q$ occurs at $u=w$. Indeed
$\log\coth(e^t/2)$ is convex since its derivative $-e^t/\sinh(e^t)$
is increasing. Put $v=k\sqrt{uw}$, $G_0(v)=(1-\operatorname{sech}v)^2$,
$Z=p''/\tau$ and $D_0=.45$. The cost in section 3g satisfies
$$
 q^2(p'')^2\le (1-\eta)uw/2+
 \frac{\tau^2}{k^4}\sup_{v\ge0}\{G_0(v)Z^2-D_0v^2\},
 \qquad \eta=1-2D_0\tau^2/k^2 .
$$
Take the expectation of the last term before conditioning, as there.

The maximum of $G_0(v)/v^2$ occurs at the positive root of
$\sinh v-\tanh(v/2)=v$ by differentiation. The left side is strictly
convex for $v>0$, with initial slope $1/2$. The root exceeds
$v_0=1.50553$. At the root the ratio is $z^2(1-z^2)$ with
$z=\operatorname{sech}v$, decreasing in $v$ beyond $v_0$.
This gives the uniform cap $.14690$. Also
$G_0''(v)=2z(1-z)(3z^2+z-1)<0$ beyond $v_0$.
Apply the positive derivative integral of section 3g with this cap,
$G_0$ and $D_0$, using left endpoints $v_0+i/256$ for $0\le i<1000$
and infinity as the final right endpoint. This works because
$v/G_0'(v)$ increases there.

### Kernel and cost

Use the even kernel given for $s\ge0$ by
$$
 \begin{aligned}
 H(s)&=\begin{cases}
 h-a s^2-g s^3-f s^4,&s\le d,\\
 m(1+z(s-d))e^{-b(s-d)},&s>d,
 \end{cases}\\
 a&=\frac{m(b-z)-3gd^2-4fd^3}{2d},\qquad h=m+d^2(a+gd+fd^2),\\
 (m,d,b,z,g,f)&=(.17774,.6531,.7329,.35365,-.00752,-.01032).
 \end{aligned}
$$
The value and derivative match at $d$, so the regularity argument
of section 3g applies. The kernel decreases to zero. On the first
piece $-H'(s)/s=2a+3gs+4fs^2$ decreases to $m(b-z)/d>0$ and
on the second use $0<z<b$. Integrating the squares on each piece gives
$V,\sigma^2,\tau^2$. We obtain $\eta>.99444$, expected excess
$E_0<.00016166$ and $2h-V-E_0>.28706558$.

Use $D(s)=h-H(s)$ and $L(s)=D(s)-\sigma^2R_0(s)$ in sections 3h and 3i.
In the integrated slope test, (23) gives
$(2q+qq'')(p')^2\ge 2r^2[D-L]$ at $r=|p'|/\sigma$. For convexity in $r$ we need $L\ge0$. Up to $d$ use
$R_0(s)\le s^2/4$ and $a+gd+fd^2>\sigma^2/4$. Beyond $d$ use
$R_0(s)\le 1/k^2$ and $D(s)\ge h-m>\sigma^2/k^2$.

The second through fourth derivatives of $D$ on each piece are
bounded in absolute value by $.26,1,2$ respectively. On the first
piece bound the terms separately at $d$ and on the second use
$mb^{n-1}(|b-nz|+z/e)$ as in section 3i. Also $|R_0''|\le2$ since
$8\pm (x^2 A(x)/B(x))''$ have nonnegative coefficients after
multiplication by $B(x)^3$. Thus $|L''|<.30$.

Use the meshes and degree fourteen polynomial check of section 3i,
with the second derivative rule on $3/4\le r<27/8$. Below $1/2$ take
$J=r(a-\sigma^2/4)$ and no shift. At the remaining nodes use the
tables in the certificate and the floor $.0032(r-t)$ for $J$, since
$h<64\cdot .0032$. The constant cost is below $.09612055$ and the
polynomial cost below $.01837734$. Subtraction proves the bound.

## 3k. Comparing two times

**Computer-assisted.** $C>0.172709$. An independent AI agent
[reviewed this section](../reviews/histogram-constants.md#moving-contacts-and-the-bin-test).
No human has read this. The
[certificate](../sim/constc/bin_test.py) uses the same kernel and bin
test as section 3j.

The previous supremum chooses a chord at each time separately. Suppose
$p'$ is positive at one time and negative at another. A high polygon at
the first time and a low one at the second can make both charges large.
But moving between those heights costs energy. We keep the square left
over in the bin test to pay for the change. The comparison works across
any number of knots.

### What the bin test leaves over

Write $A=p'$, $y=uw$ and $e=v-W$ for the chosen polygon. Let
$$
 M(t)=\sup_{u,w>0}\{2A(t)\Delta(u,w)-2A(t)^2[R_0]-\eta uw/2\}.
$$
This is the pointwise supremum whose expectation section 3j bounds.
In particular $M\ge0$ by taking both distances to zero. For the actual
bin put
$$
 \delta(t)=M(t)-2A(t)e(t)+(q+k^2q^2)A(t)^2+\eta y/2,
 \qquad \rho=v'-p-(qA)' .
$$
By (23), $\delta\ge0$. In the first inequality of section 3g, completing
the square gives equality on adding $\int\rho^2$ to the right side.
The argument of section 3j therefore leaves the additional term
$$
 \frac1T\int_0^T(\delta+\rho^2)\,dt .
$$
We bound this from below pathwise by a functional independent of the
partition. This lets us take the infimum before taking expectations.
The function $qA$ is continuous across knots since $q$
vanishes there.

Set $Y=W-v+qA$ and $\epsilon(t)=k^{-2}(A(t)^2-\eta)_+$. Since
$q\le k^{-2}$ and $q\le y/2$ (compare second derivatives using
$q''\ge-1$ and the common zero boundary values),
$$
 \delta+\epsilon=2A Y+M+\eta y/2-q(1-k^2q)A^2+\epsilon\ge 2A Y .
$$
We also have $\delta+\epsilon\ge0$.

### Pairing without double counting

Fix $l=3.5$ and $0\le t\le T-l$. Put
$$
 D=\frac{A(t)-A(t+l)}2,\qquad S=\frac{A(t)+A(t+l)}2,\qquad
 X=W(t)-W(t+l)+\int_t^{t+l}p(s)\,ds .
$$
These symbols are local to this section. Choose a signed weight $j(t)$
with sign $D$ or zero and $|j(t)|\le (|D|-|S|)_+$. A nonzero weight
requires opposite signs at the two times, and its magnitude is at most
both absolute derivatives. Multiply the bounds for $2A Y$ at the
two times by $j(t)/A(t)$ and $-j(t)/A(t+l)$ respectively, taking
both multipliers zero if $j(t)=0$. Both lie in $[0,1]$, giving
$$
 \frac{(\delta+\epsilon)(t)+(\delta+\epsilon)(t+l)}2
 \ge j(t)(Y(t)-Y(t+l))
 = j(t)\left(X+\int_t^{t+l}\rho(s)\,ds\right).
$$
Extend $j$ by zero outside $[0,T-l]$. Integrating the left side costs
at most $\int_0^T(\delta+\epsilon)$. By Fubini the term involving $\rho$ is
$\int_0^T\rho(s)J(s)\,ds$ with $J(s)=\int_{s-l}^s j(t)\,dt$.
Completing the square costs at most $\|J\|_2^2/4$.

In fact $\|J\|_2^2\le B\|j\|_2^2$ with $B=8l^2/\pi^2$. To see the
gain over Cauchy–Schwarz, note that $j(t)j(t+l)\le0$ since the
common time plays opposite roles. For $j\ne0$, normalize its squared
Fourier transform to a probability density in angular frequency $\xi$.
By Parseval the mean of $\cos(l\xi)$ is nonpositive, and
$\|J\|_2^2/(l^2\|j\|_2^2)$ is the mean of
$2(1-\cos(l\xi))/(l\xi)^2$, extended continuously at zero.
The latter integrand is at most $F(\cos(l\xi))$ where
$$
 F(x)=2\int_0^1(1-u)\cos(u\arccos x)\,du .
$$
Indeed the integral gives the same quotient at the principal angle,
which has smaller or equal absolute value. The integrand is increasing
and concave in $x$. For $0<u<1$ its cosine factor has derivative
$u\sin(u\theta)/\sin\theta$ with $\theta=\arccos x$. This derivative
increases in $\theta$ because $v\cot v$ decreases on $(0,\pi)$.
Jensen gives the bound $F(0)=8/\pi^2$.

Consequently
$$
 \int_0^T(\delta+\rho^2)\,dt\ge
 \int_0^{T-l}(jX-Bj^2/4)\,dt-\int_0^T \epsilon\,dt . \tag{24}
$$
Choose $j$ by maximizing the integrand at each time under the stated
constraints. This just clips $2X/B$ to the allowed interval. The
resulting right side depends only on the Brownian path.

### A three-variable normal integral

By stationarity the limiting expected gain is the expectation of
the maximized integrand minus $\mathbb E\epsilon$. The centered Gaussian
triple $(D,S,X)$ has $S$ independent of $(D,X)$ by reflection about
the midpoint. In the region $D>S>0$ put $U=D-S$. There the maximum
is $(X_+^2-(X-BU/2)_+^2)/B$. Reflection of $S$ and simultaneous
negation of $D,X$ give four equal contributions, with zero elsewhere.
Thus for $V=S$, $Z=X-\lambda U$ and
$N(\lambda)=\mathbb E[Z^2\mathbf 1_{\{U,V,Z>0\}}]$ the gain is
$$
 \frac4B\{N(0)-N(B/2)\}-\mathbb E\epsilon .
$$

For clarity, if $\Sigma$ is the covariance of $(U,V,Z)$, let $P(s)$
be the positive orthant probability with covariance
$\Sigma+s\Sigma_{\cdot 3}\Sigma_{3\cdot}$. Differentiating the Gaussian
density at zero gives $N(\lambda)=\Sigma_{33}P(0)+2P'(0)$, since its
logarithmic derivative is $(Z^2-\Sigma_{33})/2$. For small $|s|$ a quadratic
times a fixed Gaussian with slower decay dominates the derivative. The
orthant probability is $1/8+\sum_{i<j}\arcsin(r_{ij})/(4\pi)$ in
terms of the three correlations. Expand the indicator in signs and
use symmetry. Each pair of signs disagrees with probability
$\arccos(r_{ij})/\pi$ by rotation in the plane.

To compute the covariances take $t=0$ as observation time and write
$L(x)=\int_0^x H(s)\,ds$. The white noise kernels of $A(0),A(l),X$
are $H'(-x),H'(l-x),L(x)+L(l-x)-\mathbf 1_{(0,l)}(x)$.
The kernels of $D,X$ are even about $l/2$, that of $S$ odd.
Integrate the four even products up to $l/2$ and double.
On $[-d,0],[0,d],[d,l/2]$, with $d$ the kernel join of section 3j,
integrate the analytic pieces by interval quadrature. On $x=-d-v$
for $v\ge0$ each kernel is affine in $v$ times $e^{-bv}$, with $b$
the kernel decay rate. Integrate the products exactly. The certificate
checks positive definiteness. The first term of the gain exceeds
$.0001416802$, and $\mathbb E\epsilon<10^{-12}$ by bounding it by
$k^{-2}\mathbb E[A^2\mathbf 1_{\{|A|>\sqrt\eta\}}]$.
Adding this gain to the unrounded section 3j bound, which exceeds
$.17256770$, proves the claim.

### How much can the separation buy?

**Computer-assisted.** With the kernel and bin test fixed as above, the
expected maximum of $jX-Bj^2/4$ in (24) is **below $.000142$ for every
fixed $l>0$**. Hence varying $l$ alone can improve the guarantee by
less than $.00000032$. This ceiling concerns the additional term in
(24) only. It places no upper bound on $C$.

Write $a_l=\operatorname{Var}D$, $x_l=\operatorname{Var}X$ and
$z_l=\operatorname{Cov}(D,X)$. Let $R(l)=\int H(t)H(t+l)\,dt$,
with $V=R(0)$ as in section 3j. The kernels above give
$$
 \begin{aligned}
 a_l&=(\sigma^2+R''(l))/2,\\
 x_l&=l+\int_0^l(l-u)(2R(u)-4H(u))\,du,\\
 z_l&=H(l)-H(0)+V-R(l).
 \end{aligned}
$$
For the last identity use reflection to replace $D$ by $A(0)$
in the covariance, then integrate $-R'(u)$ from zero to $l$.
The second derivatives of these three functions are bounded almost everywhere in
absolute value by $\tau^2/2$, $4H(0)+2V$ and $.26+\sigma^2$,
respectively. Indeed $R^{(4)}$ is the autocorrelation of $H''$
by integration by parts in distributions, and is continuous by
translation continuity in $L^2$. Similarly $-R''$ is the autocorrelation
of $H'$. At the kernel join $H'$ is continuous and piecewise has
derivative bounded by $.26$ in absolute value. Thus $z_l$ has a
Lipschitz first derivative and the interpolation bound also holds
on intervals crossing the join.

For $l\le1/64$, bound the reward by $|DX|$ and apply Cauchy–Schwarz.
The standard deviations are at most $l\tau/2$ and $\sqrt l+l\sqrt V$
by the triangle inequality for the integrated processes.
For $l\ge256$ bound the reward by $X^2/B$. With
$I=\int_0^\infty H$ and $I_1=\int_0^\infty uH(u)\,du$,
$$
 x_l\le l(1-2I)^2+4I_1.
$$
Indeed $R\ge0$ and $\int_0^\infty R=2I^2$ by evenness,
and $\int_0^l(l-u)H(u)\,du\ge lI-I_1$. These two estimates give
the claimed cap at the ends of the range.

For the middle range the program bisects $[1/64,256]$. At each endpoint
evaluate the covariances as above, splitting $[-d,l/2]$ at whichever
of $0,d,l-d$ lie in its interior. For each covariance take the larger
endpoint value plus the second derivative bound times the squared
interval width divided by eight. Write $a,x,z$ for the resulting upper
bounds. On each accepted interval the program checks
$0<a<\sigma^2$, $z<0$, $ax>z^2$. It evaluates the same normal integral
at these three bounds with $B$ taken at the left endpoint.

To see that this gives an upper bound, represent the three variables
using independent standard normals $N_1,N_2,N_3$ as
$$
 D=\sqrt{a_l}N_1,\qquad
 S=\sqrt{\sigma^2-a_l}N_2,\qquad
 X=\frac{z_l}{\sqrt{a_l}}N_1+
       \sqrt{x_l-z_l^2/a_l}\,N_3 .
$$
By symmetry restrict to $N_1>0$. Increasing $a_l$ to $a$ enlarges the
allowed nonnegative weight interval. Increasing $a_l,z_l,x_l$ to the
three bounds increases both the conditional mean of $X$ and its
conditional standard deviation since $z_l\le z<0$. The optimized
reward is increasing and convex in $X$, so its conditional expectation
can only increase. Decreasing $B$ helps as well. The certificate checks
the cap on all 761 final intervals.

## 3l. Integrating the supporting slopes

**Simulation.** At one-sided error probability $10^{-12}$ under the
independent uniform seed model, the [test below](#a-statistical-test-with-integer-credits)
gives $C<0.237763$ with the sharper noise estimate of section 3b
and the cubic estimate of [section 3n](#3n-an-upper-estimate-for-the-long-gaps).
For the deterministic bound see [section 3m](#3m-following-one-chain-of-hull-contacts).

**Paper.** The inequality below is deterministic. It reduces the upper
bound to one finite expectation. The numerical test of that expectation
is statistical. No independent referee has checked this section. No human
has read this.

### One slope at a time

Use the contact gaps of [section 3b](#3b-the-cost-between-successive-contacts).
At scale $h$, a gap of physical length $L=ht$ has normalized chord height
$r=e+t^2Ge$ on $[0,1]$, after orienting the sign and dividing by $\sqrt L$
as in (12). Put $q(x)=L^{3/2}x(1-x)/2$. On a finite grid including the
ends take the greatest convex minorant $U$ of the values $r-q$. Use
its vertices as knots. With $x_m$ any minimizer of $r(x)-q(x)-mx$
over the grid, the saving on the whole gap is
$$
 S=\sum_{x\text{ interior vertex}} (q(x)+r(x))\,\Delta U'(x)
   =\int_{-L^{3/2}/2}^{L^{3/2}/2}(q+r)(x_m)\,dm . \tag{25}
$$
A long gap can make many contributions. Every contribution is nonnegative.

Indeed, let $P$ interpolate linearly at the chosen knots. The bias
saving is $\|(Pq)'\|_2^2$ since on an interval of width $d$ the squared
deviation of $q'$ from its mean integrates to $L^3d^3/12$. The noise
increase is $\|(Pr)'\|_2^2$ since the full chord contributes no cross
term. Factor the difference of the squares and integrate by parts using
$U=P(r-q)$. This proves the sum identity even for an arbitrary subset,
with signed jumps. For hull vertices the interval of slopes selecting a
vertex has length $\Delta U'$. Also $U\ge-q$ by convexity of $-q$
and $U=0$ at both ends, giving the displayed slope limits. Ties occur
at finitely many slopes. Equivalently the cost apart from the full
chord noise is $\|(U+q)'\|_2^2$, by orthogonality on each segment.

This also gives a continuum formula. Take grids of mesh tending to
zero. For almost every slope the minimizer over $[0,1]$ is unique,
since the concave minimum as a function of slope then has a derivative
equal to minus the minimizing position. Compactness and continuity
give convergence of the grid minimizers at those slopes. At a selected
point $r\le q$ by comparison with the two ends. Thus the integrand is
bounded by $L^{3/2}/4$. Dominated convergence gives (25) with the
continuum minimizer in the slope integral. The finite savings divided
by $L$ are bounded by $L^2/12$, integrable under (1), so this limit too
can be credited in the construction. The computation below works on
finite grids directly.

### A finite lower bound for the saving

Use the *untilted* unit excursion as reference, with the weight in
(1) included in the integrand. Fix a grid of $n$ equal cells and
reveal the excursion heights. In every cell with positive endpoints
also reveal its minimum and the time of that minimum. Use all these
sites as the grid for (25). Conditional on this information, write
$\mu$ for the mean path. The pieces between sites are independent.
Each is a constant plus a three-dimensional Bessel bridge from zero
to a known height, possibly reversed.

Here are details of the sampling law. On the original grid take the
norm of three independent standard Brownian bridges. Each interior
cell of width $d$ and endpoint heights $x,y$ has the Brownian bridge
law conditioned to stay positive, by cancellation of the radial
transition factors. By reflection its minimum $a$ has survival
$(1-\exp(-2(x-a)(y-a)/d))/(1-\exp(-2xy/d))$ on $[0,\min(x,y)]$.
Put $b=x-a,c=y-a$. Given $a$, the density of the elapsed time $v$
to the minimum is proportional to $f_v(b) f_{d-v}(c)$ with the
first passage densities from section 3b. This follows by differentiating
the killed bridge kernel in the barrier height. For a single transition
the negative derivative is $2f_d(b+c)=2\int f_v(b)f_{d-v}(c)\,dv$ by
reflection and first passage convolution. Applying the product rule with
intermediate observations inserts the minimum in the differentiated
transition, with no boundary terms because the killed kernels vanish
there. This gives the stated independent first passage bridges on its
sides, or Bessel bridges by reversal. The outer cells already have
the required form by the radial bridge representation.

For a standard normal $Z$ set $p=dZ^2/(4bc)$ and
$s=(\sqrt{1+p}+\sqrt p)^2$. Use
$$
 \frac v{d-v}=\frac b{cs}\quad\text{with probability}\quad
 \frac{cs+b}{(b+c)(s+1)},\qquad
 \frac v{d-v}=\frac{bs}c\quad\text{otherwise}.
$$
Indeed, for $z=cv/(b(d-v))$ the target density is proportional to
$(c+bz)z^{-3/2}\exp[-bc(z+1/z-2)/(2d)]$.
Folding at one by $z\mapsto1/z$ gives the stated weights and
$\sqrt{bc/d}(\sqrt s-1/\sqrt s)$ has the half-normal law.

For a piece of width $D$, minimum $a$ and rise $b$ write
$M(x)=\Phi(-x)/\phi(x)$ for the normal Mills ratio. The mean area
in excess of the straight segment is
$$
 F=\tfrac12 D^{3/2} M(b/\sqrt D).
$$
To verify this, scale to length one with rise $x$ and minimum zero.
At time $s$ the mean is $s H((1-s)/s,x)$ where
$H(u,x)=\mathbb E|x\mathbf e_1+\sqrt u\,N|$ for a standard Gaussian
triple $N$. Thus the area is $f(x)=\int_0^\infty H(u,x)(1+u)^{-3}\,du$.
The heat equation and $2uH_u=H-xH_x$ give
$f''+2f'/x=3f+xf'-2x$ by integration by parts. For instance,
$\int H_u/(1+u)^3=-x+3\int H/(1+u)^4$ and
$2\int uH_u/(1+u)^3=f-xf'$. Differentiation is justified by
$|H_x|\le1$ and a Gaussian convolution bound $|H_{xx}|=O(u^{-1/2})$.
The solution $(x+M(x))/2$ satisfies this equation by $M'=xM-1$.
Both solutions equal $\sqrt{\pi/8}$ at zero by the bridge mean and
both differ from $x/2$ by a quantity tending to zero by dominated
convergence and the triangle inequality. Their difference has no
positive maximum or negative minimum in the interior by the equation.
The excess mean height is pointwise nonnegative by convexity of the norm.
The piece contributes
$D(a^2+ab+b^2/3+D/2)+2aF$ to the conditional mean of $V$ by the
second moment of the Gaussian triple.

For the first moment in the direction from the minimum to the other
endpoint we also need $f_1(x)=\int H(u,x)/(1+u)^4\,du$.
The same identities give
$$
 f_1=(3f+xf')/6=x/4+(3+x^2)M(x)/12 .
$$
Thus the mean integral against distance from the minimum is
$D^2(a/2+\sqrt D f_1(b/\sqrt D))$.

Use the three integrals of $\mu$ over each piece
against $1,s,1-s$, respectively, where $s$ is now the coordinate on the
whole gap. Call these $A_i,X_i,Y_i$. Put
$$
 \begin{aligned}
 B_i&=2A_i+tX_i,\quad D_i^*=2A_i+tY_i,\quad
 \delta=\sum_i D_i^3/6,\\
 Q_*&=\frac{\sum_i D_i^*(B_i+2\sum_{j<i} B_j)}{4+t}
              +\frac{4+t}{4}\delta,\\
 r_*(s)&=e(s)+t^2\left((1-s)\sum_{i\text{ left of }s}X_i+
                     s\sum_{i\text{ right of }s}Y_i\right)
 \end{aligned}
$$
at revealed sites, where $D_i$ denotes piece width. Define $V_*$
by summing the piece estimates for the second moment. Choose any
subset including both ends using only the revealed data, and let $S_*$
be the signed sum in (25) with $r_*$ replacing $r$. Then
$$
 C\le h^2 b+q_{\rm noise}/h-\int_0^4\mathbb E\,Y(t)\,dt,\quad
 Y(t)=\frac{e^{t-t^2 V_*-t^3 Q_*/2}}
            {\pi\sqrt t\,L\sqrt{1+t/4}}\,
       [S_*-t^4\delta/4]_+. \tag{26}
$$
Here $b,q_{\rm noise}$ are the two costs called $b,q$ in section 3b.

**Proof.** Within piece $i$ the variance at fractional position $v$
is at most $D_i v(1-v)$ by Gaussian Poincaré for the norm. Thus the
integral of absolute covariance over all pairs of points is at most
$\delta$ by independence and Cauchy–Schwarz. The quadratic form with
kernel $M_t$ of section 3d has conditional mean bounded by $Q_*$.
For the mean product, the kernel separates on ordered pieces. On one
piece use $(2+ts)(2+t(1-u))/(4+t)$ as an upper bound for $M_t(s,u)$
even when $s>u$. The covariance costs at most $(4+t)\delta/4$ by
the maximum of the kernel. Hence Jensen bounds the conditional mean
of the exponential in (1) from below by the exponential in (26).

For the noise, expand $\|(P(e+t^2Ge))'\|_2^2$. Its three terms are
$$
 \|(Pe)'\|_2^2,\quad 2t^2\int (Pe)e,\quad
 t^4\iint e(s)\,(P_sP_uG)(s,u)\,e(u)\,ds\,du .
$$
This follows by the energy projection property of linear interpolation
and the Green identity. The nodal values of $Pe$ are fixed. The other
weights and the interpolated kernel are nonnegative, the latter at
most $1/4$. Replacing the random path inside
the integrals by $\mu$ gives exactly the noise for the nodal heights
$r_*$, because each Green function with pole at a selected knot is
affine on each revealed piece. The leftover covariance in the last
term costs at most $t^4\delta/4$.

Conditional on the revealed data both the exponential weight and the
positive part of the actual saving decrease in the unrevealed path.
The latter follows from the same expansion since $Pe$ is fixed and
nonnegative. Their conditional covariance is therefore nonnegative.
Indeed each piece is a limit of Brownian bridges conditioned above
a constant floor, with endpoints first strictly above the floor.
On finite grids the Gaussian transition kernels have positive mixed
derivative of their logarithms. The product density restricted above
the floor is log-supermodular, giving association by FKG. Pass to
dense grids and then to first passage bridges as in section 3b.
The two functionals are bounded and continuous for fixed revealed
data and fixed choice of knots. Independent pieces preserve association.
Thus we may multiply the two lower estimates, taking the positive
part after the conditional expectation of the saving. Retaining the
old chord whenever the actual saving is negative implements this rule.
Divide by $L$ and use (1) and the finite approximation in (12), dropping
the nonnegative savings above $t=4$, to obtain (26). $\square$

### A statistical test with integer credits

**Simulation.** Take $h=9/5$ and $n=64$. The test uses the rounded
inputs of section 3b. It fixes 2048 batches and a one-sided error
probability of $10^{-12}$ before drawing the seed. The statistical
hypothesis is that the seed consists of independent uniform 32-bit
words. A replay of the same seed repeats one test.

In each batch, divide $[0,4]$ into sixteen equal strata and use
$1,3,6,10,15,21,25,28,29,28,26,22,17,12,8,5$ paths respectively.
Each path takes $t$ uniform in its stratum. Every path needs 376
independent uniforms including this first one. For each batch use
a fresh vector of 376 words. Each path in that batch takes the
bitwise exclusive OR of the vector with its own fixed vector of
offsets. This preserves the uniform product law for each path.
Dependence between paths in a batch can be arbitrary.

Interpret each word $j$ as the full interval
$[j2^{-32},(j+1)2^{-32}]$. The implementation credits only a lower
bound valid for every completion of those uniforms. To see why a
single hull proposal suffices, take the maximum of the right-hand
credit in (26) over all subsets as the reference variable. It has
the same deterministic guarantee by measurable finite maximization.
Any proposed subset gives a lower bound for this maximum, even if
the slope comparisons use approximate arithmetic. The program uses
the midpoint hull, evaluates the signed sum in (25), and checks
interval overlap with the direct difference of costs. It assigns
zero credit to unresolved sampling decisions or tiny denominators.

Let $Y_j$ be the sum of the sixteen stratum means of these credits
divided by four in batch $j$. Let $I_*$ denote the integral in (26)
using the maximizing subset and put $B=h^2 b_{\rm upper}+q_{\rm upper}/h$.
Then $\mathbb E Y_j\le I_*\le B-C$. For $m=2048$ independent batches
and $\alpha=10^{-12}$, Markov's inequality gives
$$
 \Pr\left\{\left(\alpha\prod_{j=1}^m Y_j\right)^{1/m}>I_*\right\}\le\alpha .
$$
Indeed the expected product is at most $I_*^m$, and for $I_*=0$
all credits vanish almost surely. Whenever the product test gives a
lower bound on $I_*$, subtracting it from any such $B$ gives an upper
bound on $C$.
The nonnegative product is essential here. No normal approximation,
sample variance estimate or independence within a batch is used.

**Arithmetic.** [The driver](../sim/constc/hull.py) builds tables with
Arb and computes the product and final rounding with integers.
[The path calculation](../sim/constc/hull.cpp) assumes IEEE binary64
round-to-nearest with contraction disabled and correctly rounded square
root. As in section 3e, enlarge each computed endpoint $y$ by
$2^{-50}|y|+2^{-900}$ outwards, covering rounding of both operation
and allowance. Power-of-two changes of scale on the table grids are exact.

* For a normal draw use the smaller tail probability $p$ and reflect.
  On each dyadic band $[a,2a]$ down to $a=2^{-30}$ interpolate
  $z(p)=\Phi^{-1}(1-p)$ on 8192 equal cells. The secant is above
  $z$ and the excess is at most $1/(4\cdot8192^2)$ since
  $z''=z M(z)^2/p^2\le2/a^2$ by $zM(z)\le1$ and $M(0)<2$.
  Drop smaller tails. The table error is below $2^{-45}$, and
  $2^{-40}$ covers this and the subtraction, multiplication and
  addition interpolating entries in $[0,7]$.
* Interpolate $M$ up to 16 on steps of $1/512$. Its integral
  representation in section 3i with reversed sign gives
  $0\le M''\le\sqrt{\pi/2}$. Subtract $2^{-20}$ from the secant
  for a lower bound. Table values exceed the exact values by less
  than $2^{-45}$ and interpolation uses entries in $[0,2]$, so
  adding $2^{-44}$ suffices for the upper bound. For larger
  arguments use monotonicity and bound the first moment of excess
  height by its area on the unit interval.
* For $-4\le x\le64$ evaluate $\exp(-x/256)$ through degree twelve
  with remainder at most $2^{-56}$ and square eight times. For
  $x>64$ use $[0,2^{-90}]$. For the negative logarithm reduce the
  argument to $f\in[1/2,1)$ and sum the series for twice the inverse
  hyperbolic tangent of $(1-f)/(1+f)$ through degree 33. The tail
  is at most $2\cdot3^{-35}/(35(1-1/9))<2^{-55}$.
* Each path credit is rounded down in units of $2^{-40}$. Dropping
  credits above 100 keeps every sum in unsigned 64-bit range.
  The driver rounds the final lower confidence bound for the saving
  down to six decimal places.

**Recorded result.** The design and arithmetic were committed at
`6a7f66ca` before the single draw of 3,080,192 bytes from
`os.urandom`. [The saved words](../sim/constc/hull-seed.bin) replay
524,288 paths, with 249 assigned zero for unresolved sampling decisions.
The arithmetic mean of credited savings was $0.0872615906$. The
product test gives a lower confidence bound of $0.085556$ for the
saving. With the original inputs of section 3b the one-sided upper
confidence endpoint is
$$
 (9/5)^2\cdot0.062293+(5/9)\cdot0.219174-0.085556
 =17852749/75000000<0.238037 .
$$
The [sharper estimate of $b$](#3n-an-upper-estimate-for-the-long-gaps)
and the [sharper noise estimate](#a-sharper-bound-for-the-noise)
apply at the same scale $h=9/5$. Substituting both gives
$$
 (9/5)^2\cdot0.06221025+(5/9)\cdot0.219164-0.085556
 =213986689/900000000<0.237763 .
$$
Both endpoints hold on the same event that the lower confidence
bound is at most the true saving. Only the deterministic baseline
$B$ changes. The credits, product and error probability stay fixed.
The probability statement is over the original draw under the model.
It does not cover mistakes in the derivation or implementation.
The [cross-check](../sim/constc/test_hull.py) uses midpoint uniforms,
a direct double sum and the bin costs on the first four batches.
Their direct estimates exceeded the interval credits by between
$1.2\cdot10^{-6}$ and $2.6\cdot10^{-6}$. This is a diagnostic only.

A direct enclosure of (26) remains open. Section 3m gives a different
integral by following the contacts as the curvature changes.

## 3m. Following one chain of hull contacts

**Computer-assisted.** $C<0.238192$. With $h=7/4$ the five depth
contributions in the [calculation below](#mesh-and-rounding) sum to
more than $0.07756361$. Use the noise estimate of section 3b and
the [cubic bound of section 3n](#3n-an-upper-estimate-for-the-long-gaps) to get
$$
 C<(7/4)^2(0.06221025)+(4/7)(0.219164)-0.07756361
   =2667748743/11200000000<0.238192 .
$$
The comparison in section 3d and the gap law of section 3b are needed.
No random inputs enter this bound. An independent AI agent
[reviewed the cell inequalities and compared them to the code](../reviews/histogram-constants.md#partial-review-of-the-upper-bound).
A [second AI review](../reviews/upper-constant-referee.md) audited rounding and accumulation, replayed the five
production meshes and found no error. No human has read this.

**Paper.** The saving from a finite tree of candidate splits admits a
deterministic lower bound. At depth $j$ it needs only $2j+1$ integration
variables, even though there are $2^{j-1}$ possible splits there.
An independent AI agent [reviewed this argument](../reviews/histogram-constants.md#partial-review-of-the-upper-bound).
No human has read this.

### Finding the contacts

Use (1) and work on $[0,t]$ with $E(s)=\sqrt t\,e(s/t)$. Heights of
the Brownian path above its chord in these units (divide by $\sqrt h$)
are $E+G_t E$, where here $G_t$ is the Dirichlet inverse of the negative
second derivative on $[0,t]$. For $I=[l,r]$ let
$Q_I(s)=(s-l)(r-s)/2$ on $I$ and zero elsewhere.

Start with $I_1=[0,t]$, $z_0=0$ and $P=0$. On the current interval
$I_i$ of length $d_i$, take
$$
 z_i=z_{i-1}+\min_{s\in I_i^\circ}(E-P)(s)/Q_{I_i}(s).
$$
Split at the minimizer and add $(z_i-z_{i-1})Q_{I_i}$ to $P$.
Continue in both children up to any fixed depth. Along a chain we reveal
only the splits leading to the node in question. The other branches
remain unrevealed. The minimum law (13) justifies the construction at
each step. It applies with $\phi(s)=s(1-s)/2$ by the same proof.

These are the contacts made as the curvature $z$ increases in the lower
hull of $E-zQ_{I_1}$. The first contact occurs when the original
horizontal chord first touches the interior. A supporting line there
remains supporting after adding any positive multiple of $-Q_{I_1}$,
by adding the tangent to that convex function. Subtract the new chord
on either side. The same argument then works inside the child since
subtracting the endpoint chord of $Q_{I_1}$ gives $Q_{I_i}$ on $I_i$.
This uses the residual for choosing contacts. We charge the **full**
height $E+G_t E$ in the cost.

### The contribution of a chain

After $j$ splits write $D_0,\ldots,D_j$ for the remaining lengths from
left to right, including the two children of the last split, of lengths
$a,b$. Each chain has a specified choice of child at each of the first
$j-1$ splits. On every remaining piece $P$ interpolates the two endpoint
heights with constant negative second derivative $Z$, the curvature at
which the piece was born. Put $E=P+F$ and use independent ordinary
excursions of these lengths for $F$. Define
$$
 \begin{split}
 M(s,v)&=(2+\min(s,v))(2+t-\max(s,v))/(4+t),\\
 W&=\tfrac12\int (P')^2+\int ZF+\int E^2+\tfrac12\langle E,M E\rangle .
 \end{split}
$$
The density from (1), including division of the saving by $ht$, becomes
$$
 \frac{e^t}{\pi h\sqrt{1+t/4}}\,
 \frac{\prod_{i=2}^j d_i}{(2\sqrt{2\pi})^j\prod_{k=0}^j\sqrt{D_k}}\,
 e^{-W}\,dD_0\cdots dD_j\,dz_1\cdots dz_j . \tag{27}
$$
Here $t=\sum D_k$ and $0<z_1<\cdots<z_j$. The excursion product measure
is implicit. Indeed a split in length $d$ with left fraction $u$ adds
$d^{3/2}\,du\,dz/(2\sqrt{2\pi u(1-u)})$ by scaling (13).
Replacing $d,u$ by the two child lengths cancels the first $t^{-3/2}$
and leaves the displayed factors thereafter. Under the translations the
linear tilt $-\int ZF$ updates from the old curvature to the new one.
The cross term in the energy is the old curvature times the integral of
the added parabola, by parts on the interval. Thus the energy also equals
$\sum_i(z_i^2-z_{i-1}^2)d_i^3/24$. The last two terms of $W$ are (1)
in duration-$t$ coordinates.

On $I_j$ write $T$ for the triangular probability density, zero at the
ends with mode at the split. The signed saving is
$$
 \frac{ab d_j}{4}\left[h^3-\left(z_j+\int T E\right)^2\right].
$$
Indeed $E$ rises above its local chord by $z_j ab/2$ at the split and
the contribution of $G_t E$ above its chord is $(ab/2)\int T E$.
The two-chord identity gives the claim.

Write $B_j$ for the second moment of $z_j+\int T(P+F)$ under the
normalized density $e^{-W}$ conditional on the splits in this chain.
Compute each ancestor's $B_i$ at its own stage, before
revealing the later splits. Credit
$$
 \mathbf1_{\{B_i\le h^3,\ i<j\}}\frac{ab d_j}{4}[h^3-B_j]_+ . \tag{28}
$$
This can be integrated against (27) and summed over chains and depths.
Indeed the rule that stops a branch at the first failed test has expected
signed saving at least this sum by conditioning at each split. We can
always compare its final cost with the original chord and keep the
cheaper. The argument for complete gaps in (12) now applies. In particular
no independence of realized savings on opposite sides is required.

For the mass in (27) choose arbitrary unit frequencies $x_k$ on the
remaining pieces. With expectation under these independent harmonic
excursions, Jensen as in (15) permits replacing the integral of $e^{-W}$ by
$$
 \exp\left(-\mathbb E_* W+
 \sum_k[\log N_{x_k}+x_k^2 T_{x_k}/2]\right).
$$
Only one- and two-point moments enter.

### Retaining the linear tilt

The conditional density discourages large excursions. We use part of
this tilt to lower the estimate of the noise. Here are two facts needed
for the calculation. Let $X$ be a unit harmonic excursion and $U,V$
nonnegative linear functionals given by integration against continuous
nonnegative weights. We may already have tilted the law by the
exponential of a linear functional.

1. Multiplication by $e^{-sU}$ and renormalization can only **decrease**
   $\operatorname{Var} V$ for $s\ge0$.
2. If $\operatorname{sd}_0 U\ge v$, then
$$
 \operatorname{sd}_s U\ge\frac{v}{1+sv},\qquad
 \mathbb E_s U\le\mathbb E_0 U-\frac{s v^2}{1+sv}. \tag{29}
$$

For the first claim use two independent copies of the positively
conditioned scalar bridges on a grid as in section 3b, including all
linear tilts. Take half their sum and half their difference. Before
the positivity restriction these are independent Gaussian vectors, the
second centered. The restriction says that the first vector dominates
the absolute value of the second, coordinate by coordinate. They are
associated after taking that absolute value and imposing the restriction,
by precisely the sign summation for the even tilt in section 3b. Given
the magnitudes, the conditional second moment of $V$ applied to the
difference increases with them. Indeed the sign correlation along
each subchain is the product of hyperbolic tangents of the nonnegative
couplings times adjacent magnitudes. Since the additional tilt
decreases with the sum, the variance identity with two copies proves
the claim. The same limits as in (13) apply, using uniform exponential
moments to pass the first two moments to the limit.

For (29) the scalar variable $U$ has a log-concave law by the
Prékopa theorem applied to the constrained Gaussian densities, followed
by weak convergence. The third centered moment is at most twice the
cube of the standard deviation. To see this, standardize to mean zero
and variance one and subtract the density of an exponential of mean
one translated to mean zero. The difference has signs $+,-,+,-$
in order, allowing empty intervals. Indeed above $-1$ the log density
ratio is concave. Unless the densities agree, all three changes of sign
are necessary by equality of the first three moments of orders $0,1,2$
(multiply by a polynomial vanishing at the sign changes). Multiplying
by the monic cubic with these three roots gives the bound. A point
mass needs no argument. Now the derivative of the variance is minus
the third centered moment. Thus the reciprocal standard deviation
increases at rate at most one. Integrate once, then integrate the
identity $(\mathbb E_s U)'=-\operatorname{Var}_s U$.

Take $U=\int X$ and $V=\int 2s X(s)\,ds$ with the coordinate directed
toward the split. Under the tilt $\exp(-aU)$ the means coincide by
reflection and $\operatorname{Var} V\ge\operatorname{Var} U$ by the
same symmetry. Apply (29) to $U$, then to $V$ under an additional
tilt $\exp(-bV)$. The two reductions telescope. Thus for $a,b\ge0$
the mean of $V$ drops by at least
$(a+b)v^2/(1+(a+b)v)$ using the initial standard deviation bound
for $U$. Its variance cannot increase.

### Applying the tilt to the final pair

On the two legs directed toward the last split let $H$ denote the
outside height of $P$ on the leg, $K$ its height at the split and
$H_0=\min(H,K)$. Write $D$ for a leg length and
$S=\sum D^{3/2} V_D$ for the sum using the unit excursions on these
two legs. Then $\int TF=S/d_j$. Take
$$
 c=\frac{3}{64}\sum D^{3/2},\qquad
 a=D^{3/2}\left(z_j+2H_0+\frac{4\int P}{4+t}\right),\qquad
 b=D^{3/2}(K-H_0+c).
$$
Use these tilts on the two independent harmonic excursions. They
preserve association. We justify the extra $c$ in $b$ below.

In the linear part of $W$ the coefficient on a leg is at least
$z_j+2H_0+2s(K-H_0)+4\int P/(4+t)$ in its unit coordinate $s$ by
concavity and positivity of the kernel. In the quadratic part retain
$S^2/8$ from $\langle F,M F\rangle/2$. Indeed for points on these
legs at unit coordinates $s,u$ one has $M\ge su$. Each linear factor
of the kernel is at least its value at the split times the local
coordinate, and the diagonal kernel at the split is at least one.
Thus after removing this rank-one kernel the remaining kernel is
pointwise nonnegative. The actual likelihood relative to the chosen
product law is a constant times a decreasing factor times
$\exp(cS-S^2/8)$. We may decrease the harmonic frequencies, or the
coefficients $a$ and $b$ apart from $c$, since this just adds to the
decreasing factor.

Let $L$ be an upper bound on the mean of
$(z_j+\int TP+S/d_j)^2$ under the product law, obtained from upper
means of $V_D$ floored at $3/8$ and upper variances. Write $Y(S)=(z_j+\int TP+S/d_j)^2$.
The floor ensures $Y(8c)\le L$. Let $S_*\ge8c$ solve $Y(S_*)=L$.
The factor $g(S)=\exp(cS-S^2/8)$ is at least one on $[0,8c]$
and decreases thereafter, so on $S\ge0$
$$
 (Y(S)-L)g(S)\le (Y(S)-L)g(S_*).
$$
Integrate both sides against the product law times the remaining
decreasing factor. The right side is nonpositive by association.
Thus $L$ also bounds the true conditional mean.

### Integrating a cell

We explain the [cell bounds](../sim/constc/chain.cpp). Include $ab$ from
(28) in the product of length powers in (27). On a rectangle give each
length $D$ density proportional to $D^{1/2}$ for the two final children
and $D^{-1/2}$ for all other pieces. Partition the ordered curvatures into
bins. If $r$ successive curvatures share a bin of width $\delta$, use
$r$ ordered independent uniforms there and multiply the cell volume by
$\delta^r/r!$. Different bins and lengths are independent. Write $\mathcal E$
for this base average, $A=\mathbb E_*W$ and
$$
 R=\frac{e^{t-A}}{\sqrt{1+t/4}}\,d_j\prod_{i=2}^j d_i .
$$
The frequencies for $\mathbb E_*$ are fixed on each cell, in unit
coordinates. We need a lower bound on $\mathcal E R$ and an upper
bound on the mean of $B_j$ under the normalized density $R$.
Keep only cells on which all ancestor tests hold everywhere.

**Mass.** Take the exponential of $\mathcal E\log R$. Use
$\log(1+\mathcal E t/4)$ for the subtracted log, and for each $d_i$
use $\exp(\mathcal E\log d_i)\ge\sum_{D\subset I_i}\exp(\mathcal E\log D)$
by convexity of log-sum-exp. To bound $\mathcal E A$ above, expand in
lengths and **cumulative** curvatures. All coefficients are nonnegative
after removing the denominator $4+t$ in the kernel term. Indeed on each
piece, at a fixed fractional position, $P$ has coefficients
$Q_{I_i}-Q_{I_{i+1}}$ in $z_i$, with the last subtracted parabola zero.
These differences have nonnegative length coefficients by nesting.
The same holds for $d_i^3-d_{i+1}^3$ in the energy. The unit excursion
is multiplied by $\sqrt D$. The numerator of the kernel uses sums of
lengths with nonnegative coefficients in each ordering.

**Averaging the curvatures.** For rank $k$ in a group of size $r$
the first two moments of its fraction across the bin are $k/(r+1)$
and $k(k+1)/((r+1)(r+2))$ by the beta integral. The variance of each
curvature is at most $v_z=\delta^2/12$. In the energy
$\sum_i(z_i^2-z_{i-1}^2)d_i^3/24$ replace $z_i$ by its root mean square
and use the exact third moment of each length sum by independence.

Use ordinary mean curvatures in the rest of $A$. The only quadratic
terms left are $\int P^2$ and $\langle P,M P\rangle/2$. At fixed
lengths each pair of point values of $P$ has covariance at most
$v_z Q_{I_1}(s)Q_{I_1}(u)$, since its nonnegative coefficients in the
curvatures sum to $Q_{I_1}$. Integrating this bound and using
$M\le(4+t)/4$ pointwise, add at most
$$
 v_z\left(\frac{t^5}{120}+\frac{(4+t)t^6}{1152}\right).
$$
For the first term replace every length by its fifth power mean,
for the second by its eighth power mean. The power mean inequality
applies to every monomial after expansion since the lengths are
independent.

**Averaging the lengths.** Write $m_k=\mathcal E D^k$ for a single
length. For $\int Z F$ use $m_{3/2}\le\sqrt{m_1m_2}$ and for
$\int F^2$ use $m_2$. The following rule handles the other terms
without paying for high powers of $D$ where only low powers occur.

* In $\int E^2$, pair two copies of $D^{1/2} E$ at the same unit position
  on the piece, and set $r=1$.
* In the kernel numerator, pair $D E$ times the left kernel factor
  with the analogous right factor, and set $r=2$. Each path uses
  its own piece length, including when the two pieces coincide.

Expand each side in monomials and apply Cauchy–Schwarz in the
lengths to each pair of monomials. Keep the excursion moments on
the two sides **joint**, since only the lengths are being averaged.
Thus on either side a power $D^a$ of the piece's own length, apart
from $D^{r/2}$, uses the factor
$$
 \sqrt{m_r}\,R_r(a),\qquad R_r(a)=\sqrt{m_{r+2a}/m_r}.
$$
For a length other than the piece's own, the exponent on one side
is at most $r$ (one from the height and possibly one from the kernel).
So we may replace these other lengths by their $2r$-th power means.

To implement the rule, take out $\sqrt{m_r}$ on each side.
Use $R_r(1)$ in the two endpoint heights for the piece's own length,
$R_r(2)$ for the squared length in the arc and $R_r(1/2)$ for the
excursion multiplier. In the endpoint formulas the driver passes
the excess of $R_r(1)$ over the $2r$-th power mean. It is nonnegative
by log-convexity of the moments and is added only to the sum containing
the piece itself. For $r=2$ one more power of this length can come
from the kernel coordinate. Use $\sqrt{m_8/m_6}$ for this extra
power, since $R_2(a+1)/R_2(a)$ is increasing for $0\le a\le2$.

Before this replacement the increasing kernel numerator
has nonpositive covariance with $1/(4+t)$ by product association.
Bound the latter's mean by
$$
 \frac1{4+\mathcal E t}+
 \frac{\operatorname{Var}(t)}{4(4+\mathcal E t)^2}
$$
by expanding once with exact quadratic remainder.

**Noise.** On an interval split into lengths $a,b$ the deterministic
part $z_i+\int T P$ has coefficient
$$
 1+(a^2+3ab+b^2)/12+
 [AB+A(a+2b)/3+B(2a+b)/3]/2
$$
in the increment $z_k-z_{k-1}$, $k\le i$. Here $A,B$ are the lengths
outside that interval on the left and right within $I_k$. This follows
by averaging the parabola under the triangular density. These coefficients
decrease with $k$, so in cumulative coordinates they give nonnegative
polynomials too.

For the random part decrease the unit frequencies to multiples of $1/64$
below $\sqrt2$ times the minimum lengths. Start with harmonic excursions
without the linear tilt. Use upper bounds $m_a$ on the mean unit area
and $v_a$ on the variance against weight $2s$, and likewise for $b$.
Add to the deterministic part the mean
$$
 \frac{a^{3/2}m_a+b^{3/2}m_b}{a+b}
$$
and after squaring add the variance
$$
 \frac{a^3 v_a+b^3 v_b}{(a+b)^2}.
$$
Maximize each fraction separately at the four corners, omitting $(0,0)$
where the limit is zero. In either variable the derivative has the sign
of an increasing function, by the quotient rule. For the ancestor tests
take all lengths and curvatures at their upper endpoints and stop here.
This suffices since after retaining only the harmonic potential,
the remaining density decreases with the excursions, as in section 3d.

For the current test subtract the following lower bound on the decrease
of the first fraction. On a leg $D$, the sum of the two tilt parameters
in the preceding calculation is
$$
 w=D^{3/2}\left(z_j+K+\min(H,K)+\frac{4\int P}{4+t}+c\right).
$$
Use lower length and curvature endpoints throughout, except for an
upper bound on $4+t$. This includes $c$: the law keeps its true value, but the
bound $wv^2/(1+wv)$ on the reduction increases with $w$, so a smaller $w$ may be used there. This is valid by the same positive expansions
as for the mass. In the minimum one can even take the smaller of the
two endpoint contributions of **each** incremental parabola before
summing. For this last operation first evaluate $H,K$ at the lower
cumulative curvatures, then take the sum of the separate minima
there. Use $\int P=\sum (z_i-z_{i-1})d_i^3/12$.

For a lower bound $v$ on the initial standard deviation of the unit
area, integrate the degree-two, four and six terms of the covariance
in section 3b. For $s<u$ they have the factors $H_i(s)H_i(1-u)$
of (4a), with coefficients $\beta,\gamma,\delta$ respectively.
On distinct cells use the midpoint for each convex factor. On a
triangle $a<s<u<b$ use $H_i(a)H_i(1-b)$ by monotonicity.
Double for the other order and take the square root. For each leg
subtract from the first fraction
$$
 \frac{D_{\min}^{3/2}}{a_{\max}+b_{\max}}
 \min\left((m_D-3/8)_+,\frac{w v^2}{1+w v}\right).
$$
The table checks $m_D\ge3/8$ at all comparison frequencies for the final pair. This is
(29) with the floor required in the comparison. The variance estimate
is unchanged. Both the reduction and the upper random mean are constant
on the cell, and their difference is nonnegative.

For the current test use the following comparison to average the
deterministic part under $R$. Increasing any curvature decreases $R$.
For one length $D$ let $l,r$ be the sums of upper lengths strictly to its
left and right, $d$ its own upper endpoint and $y=(l+d+r)^2/4$.
Throughout a cell with $z_j\le2$,
$$
 D\,\partial_D\log R\le j+d\left(1+
 \frac{lr}4(y+0.63\sqrt l)(y+0.63\sqrt r)\right).
$$
Indeed the length factors cost at most $j$ and $e^t$ costs $D$.
In $A$ the only terms that could decrease are kernel interactions
between opposite sides of this piece. Same-side kernels increase,
and interactions involving the piece itself contain $D/(4+t)$ times
a nondecreasing factor. For opposite sides differentiation of the
denominator costs at most $D/4$ times the product of the two mean
areas, since $M/(4+t)\le1/4$. The pieces are independent under the
trial law. Use $P\le 2Q_{I_1}\le y$ and the ordinary excursion mean
area $\sqrt{\pi/8}<0.63$.

Choose $p_D$ from $4,8,16,32$ above this bound. Tilting each independent
length by $D^{p_D}$ gives a law dominating the normalized $R$ law for
increasing functions. The likelihood ratio $R/\prod D^{p_D}$ is
decreasing, and the tilted law is associated since sorting within
each group is coordinatewise increasing. One may first truncate the
ratio and then take limits. If no listed power suffices use the upper
endpoint in the test and integrate that length out of $R$ before the
comparison. For the squared charge use ordinary mean curvatures
and add $v_z$ times the square of the first increment coefficient.
This coefficient is the sum of all coefficients in cumulative
curvatures. It bounds the variance contribution by Cauchy–Schwarz.
Use fourth power means of the tilted lengths throughout, since both
the squared charge and that variance bound have degree at most four.
Apply the positive part after averaging.

### Evaluating the moments

On a piece of length $D$ put $p(s)=s(1-s)$ and
$P=H(1-s)+K s+B p(s)$ in unit coordinates, $B=ZD^2/2$.
Use the [Arb tables](../sim/constc/chain.py) from (4a) on the
quadratic mesh of section 3d with $m=80$. Write $m_i$ for upper means
against $p^i$, $i=0,1,2$, obtained by weighted Jensen for $\sigma$.
Put $P_0=(H+K)/2$, $I=P_0+B/6$, $L=(H+2K)/6+B/12$,
$R_0=(K+2H)/6+B/12$, $v=\sqrt D\,m_0$. For the kernel numerator
within this piece use
$$
 F_0=\frac{16(H^2+K^2)+28HK}{720}+\frac{P_0B}{30}+
 \frac{17B^2}{5040}+\sqrt D(P_0m_1+B(m_1+m_2)/6).
$$
This bounds the terms of $\langle E,G E\rangle$ involving $P$
in unit coordinates, by $G1=p/2$ and $Gp=p(1+p)/12$.
The remaining term is bounded by $D D_x$ from (4a).
For the two factors $\min(s,u)$ and $1-\max(s,u)$ use
$G(s,u)+su$ and $G(s,u)+(1-s)(1-u)$. Thus upper bounds for the four
unit pair integrals against $1,\min,1-\max,G$ are respectively
$$
 I^2+2Iv+D A_x,\quad
 L^2+Lv+F_0+D B_x/2,\quad
 R_0^2+R_0v+F_0+D B_x/2,\quad F_0+D D_x .
$$
Between pieces use independence and the two linear factors of $M$.
These formulas are at fixed lengths. In the averaged kernel calculation
apply the $r=2$ rule above to the endpoint heights, the squared length
in $B$, each $\sqrt D$ (including both factors in $D$ multiplying
an excursion pair moment) and the kernel coordinates. Use $r=1$
for the corresponding factors in $\int E^2$.

### Mesh and rounding

Run `uv run oracle/sim/constc/chain.py` with a C++17 compiler and OpenMP.
Choose $h=7/4$ and sum the first five depths. Reflection allows us to
fix the first direction when $j>1$ and double the answer. For the
two terminal lengths use $u=i/n$ and endpoints
$20u/(11-6u)$ at depths one and two, $3u/(2-u)$ at depth three
and $5u/(4-2u)$ thereafter. For the other lengths use $u=i/m$
and endpoints $(12u/(15-7u))^2$ through depth three,
$(11u/(12-4u))^2$ thereafter. Round down to multiples of $2^{-20}$.
Use $q$ equal curvature bins on $[0,2]$. We may discard cells arbitrarily
since every credit is nonnegative. In particular we skip cells with
lower total length at least $4.5$ and skip some unprofitable or very
small terms.

| Depth | $n$ | $m$ | $q$ | Saving below the computed lower sum |
|---:|---:|---:|---:|---:|
| 1 | 800 | — | 180 | 0.05576109 |
| 2 | 168 | 48 | 42 | 0.01679974 |
| 3 | 54 | 20 | 18 | 0.00411658 |
| 4 | 28 | 11 | 11 | 0.00078579 |
| 5 | 18 | 7 | 7 | 0.00010041 |

The [driver](../sim/constc/chain.py) uses Arb at 120 bits. Integrate
powers and log powers against the base length densities exactly up to
ball rounding. Pass lower mass, lower geometric mean, both arithmetic
mean endpoints, upper variance, upper power means and upper factors
for the two length rules. Pass upper moments and upper entropy cost $-\log N_x-x^2T_x/2$ at $x=i/64$,
$0\le i\le1024$. For the noise variance subtract the square of a lower
mean (integrate secants of the concave standard deviation) from the
upper second moment. Round the area standard deviation bound down. All transmitted numbers are integers below $2^{53}$
in units of $2^{-46}$. Frequency choices for Jensen need no accuracy.
The comparison frequencies are checked by squaring with dyadic lengths.

The [integrator](../sim/constc/chain.cpp) uses binary64 round to nearest,
including square root, without reassociation. Here are error details.
Use $g=2^{-22}$.

* The lengths and their endpoint sums are exact. In generating ordered
  curvatures, each mean, root mean square or upper bin endpoint
  has absolute error below $2^{-46}$ by fewer than 30 positive operations
  on values with final result at most two. Add $2^{-42}$ after taking
  each difference for the upper estimates. For the reduction use
  differences between consecutive lower bin endpoints, subtracting
  $2^{-42}$ and clipping at zero. This covers also computing a lower
  endpoint by subtracting one bin width from an upper endpoint.
  The deterministic quantities increase with the increments.
* With a fixed choice of indices, the expressions for the costs, the
  slope bound, the squared noise and the positive volume factors use
  positive sums, products, quotients, maxima and square roots. Each has
  relative error below $2^{-32}$. For detail, count one unit for rounding,
  take the larger input count for addition or maximum, add the counts
  for products or quotients, and retain the input count for square roots.
  This bounds the absolute log error in units $2^{-52}$. Sums of up
  to six lengths cost at most six units. Each piece height or curvature
  costs below 48 units, including the five increments. Each local term
  for the kernel costs below 512 units (at most two height factors),
  including the prefix sum. The kernel sum, inverse factor, energy,
  trace and linear terms together cost below 4096 units by the same
  rules. The volume and test calculations also fit this budget.
  For the mean reduction use the same counts, including minima,
  applied to positive factors. The floor difference is exact by
  Sterbenz's lemma. Both the uncorrected mean and the subtracted
  amount are below two. Add $g$ to their difference before squaring
  to cover those two errors and the subtraction.
  Nonzero factors are far from underflow. For instance the length and
  moment inputs are at least $2^{-46}$ when positive, nonzero curvature
  increments exceed $2^{-44}$, and at most six length masses, five
  length sums and five bin widths occur in a volume. All quantities
  before exponentiation are bounded using $D\le4$, $t\le24$ and
  $z_j\le2$ up to the increment allowances.
* Compare the slope plus $g$ with the next tilt power, inflate squared
  noise by $1+g$ and subtract another $g$ from any retained profit.
  For computed cost $c\le48$ and lower mean duration $s$ use
  $(1+(s-c-g)/2^{26})^{2^{26}}$. The shift covers the input errors
  ($72\cdot 2^{-32}$), subtractions, rounding of the base and repeated
  squaring (combined log error below $2^{27}2^{-52}$ for the last two).
  Apply $1+x\le e^x$. The sum uses at most 100,000 heights per cell
  and fewer than 12,000 further additions along any summand's path.
  Multiply by $1-g$ before truncation to units of $2^{-38}$.
  Finally apply reflection and the factors $1/(4\pi h(2\sqrt{2\pi})^j)$
  in Arb.

## 3n. An upper estimate for the long gaps

**Computer-assisted.** The cubic cost in section 3b satisfies
$b<0.06221025$. The [calculation](../sim/constc/longgap.py) uses the
harmonic excursion from (4) for an upper estimate as well.
An independent AI agent [reviewed the proof and kernel expansion](../reviews/histogram-constants.md#partial-review-of-the-upper-bound).
A [second AI review](../reviews/upper-constant-referee.md) replayed the numbers. No human has read this.

### Comparing the two quadratic weights

Work on the unit interval. Write $b_1(s)=1/2-s$ and use (1) with
$$
 T=t^3,\qquad r=\frac{t}{1+t/4},\qquad
 M=1\otimes1+tG+r b_1\otimes b_1 .
$$
Thus $M$ is positive semidefinite. Fix $t>0$, take $\eta>0$,
$y=\sqrt2t$, $x^2=y^2+T\eta$ and $A=\eta I-M$. Put
$P(e)=T\langle e,Ae\rangle/2$. With the notation of (4),
$$
 \begin{split}
 \log(f(t)\sqrt{1+t/4})-t
   &=\tfrac32\log(x/\sinh x)+\log\mathbb E_x e^{P(e)},\\
 \log\mathbb E_x e^{P(e)}
   &\le \tfrac T2\mathbb E_x\langle e,(A+T A K_y A)e\rangle .
 \end{split}\tag{30}
$$

To prove the inequality, start with the scalar harmonic bridge of
frequency $x$ between endpoints $\varepsilon>0$. On a finite grid
condition on positivity, with resulting density $\rho$ and precision
matrix $B$ of the unrestricted Gaussian. Interpolate values $u$ by the
function $f_u$ solving $-f_u''+x^2 f_u=0$ on each open mesh interval.
For $d=f_v-f_u$,
$$
 \|v-u\|_B^2=\int (d'^2+x^2d^2).
$$
Indeed on an interval of length $a$ with endpoint differences $p,q$,
both the Gaussian transition precision (up to telescoping boundary
terms) and the integral by parts give
$x((p^2+q^2)\cosh(xa)-2pq)/\sinh(xa)$.

Put $p(u)=P(f_u)$ and for small $\lambda>0$ set
$$
 Q_\lambda(u)=\sup_v\left[p(v)-(1-\lambda)\|v-u\|_B^2/2\right].
$$
At $\lambda=0$ the expression inside the supremum equals
$$
 p(u)+T\langle d,A f_u\rangle
 -\tfrac12\int(d'^2+y^2d^2)-\tfrac T2\langle d,Md\rangle .
$$
The negative quadratic term remains definite for
$\lambda<y^2/x^2$. Thus the suprema are finite quadratic polynomials
continuous in $\lambda$ at zero. Completing the square over all
zero-boundary differences gives
$Q_0(u)\le p(u)+T^2\langle A f_u,K_y A f_u\rangle/2$.

By convexity of the support and the exact Gaussian exponent,
$$
 \rho((1-\lambda)u+\lambda v)\ge
 [\rho(u)e^{-\lambda Q_\lambda(u)/(1-\lambda)}]^{1-\lambda}
 [\rho(v)e^{p(v)}]^\lambda .
$$
Apply Prékopa–Leindler and then Jensen to the first integral on the
right. This gives $\log\mathbb E_\rho e^p\le\mathbb E_\rho Q_\lambda$.
One may truncate both right-hand factors first and increase the
truncations to infinity. Send $\lambda$ to zero using Gaussian moments.

Now increase nested grids to a dense set. At fixed $\varepsilon$ the
positivity event has positive limiting probability. Interpolants
converge uniformly for continuous paths and are bounded by the supremum
of the path in absolute value. Use Fatou on the exponential and
dominated convergence for the quadratic upper estimate. Finally send
$\varepsilon$ to zero. As in section 3b the positive bridges converge
to excursion with bounded moments of the supremum of every fixed
order, and the bounded harmonic weight preserves these limits.
Lower semicontinuity for the exponential proves (30).

### Computing the expectation

Let $C_x(s,u)=\mathbb E_x e(s)e(u)$ and $L=-M+T A K_y A$. The
expectation on the right of (30) is
$3\eta\operatorname{tr}K_x+\iint L(s,u)C_x(s,u)\,ds\,du$.
Keep the terms of degrees zero through six of the Hermite expansion
in (4a). The remainder is a positive semidefinite kernel, being the
second moment of the residual after orthogonal projection. Its trace
is $(3-8/\pi-\beta-\gamma-\delta)\operatorname{tr}K_x$. At every
knot we check $\|M\|\le1+t/\pi^2+r/12<2\eta$. Thus $\|A\|\le\eta$
and $L\le T\eta^2 I/(\pi^2+y^2)$. Multiply the residual trace by
this last scalar for an upper bound on its contribution.

Here are details for the retained terms. Set $k=y^2$, $d=\eta+t/k$
and $D=\eta I-tG$. The resolvent identity gives
$$
 DK_yD=d^2 K_y+(t^2/k)G^2-(2\eta t/k+t^2/k^2)G.
$$
On $s\le u$ write $v=1-u$. Then $G^2(s,u)=sv(1-s^2-v^2)/6$ by
integrating the two Green kernels. Start $L$ with $-tG+T DK_yD$.
For each $(f,\rho)=(1,1),(b_1,r)$ add
$$
 (T\rho^2\langle f,K_y f\rangle-\rho) f\otimes f
 -T\rho(q_f\otimes f+f\otimes q_f),\qquad
 q_f=dK_y f-(t/k)Gf .
$$
The mixed rank terms vanish by reflection. Writing $p=s(1-s)$,
we have $G1=p/2$, $Gb_1=p b_1/6$ and
$$
 \begin{array}{ll}
 kK_y1=1-\cosh(yb_1)/\cosh(y/2),&
 k\langle1,K_y1\rangle=1-2\tanh(y/2)/y,\\
 kK_y b_1=b_1-\sinh(yb_1)/(2\sinh(y/2)),&
 k\langle b_1,K_y b_1\rangle=1/12-\coth(y/2)/(2y)+1/k .
 \end{array}
$$
These follow by solving the two Dirichlet equations. This makes $L$
a bilinear form in $1,b_1,\sinh(ys),s,s^3,q_1,q_{b_1}$ evaluated
at $s$ and $v$, with signs reversed at $v$ for the odd functions.

Use the reflected quadratic mesh of (4a) with $m=512$. On distinct
cells integrate these factors against $\sigma,H_2,H_4,H_6$ and use
prefix sums. For a cell of width $w$ enclose the mean of a basis
function by its midpoint value with error $w^2\sup |f''|/24$.
The mean of each weight lies between its midpoint value and the
average at the endpoints by convexity or concavity. For the mean of
the product allow a further error of one quarter the product of
oscillations by Cauchy–Schwarz. All weights are monotone on each
cell, and the singular endpoint at one is never needed. On a single
cell multiply the positive part of the upper bound on $L$ by
$3\max\sigma^2$ and the cell area. This is valid since the retained
kernel has nonnegative entries bounded by $3\sigma(s)\sigma(u)$.

### Integrating over durations

Use the subtraction of section 3b with $b_0=4(27/32)^2$, keeping its
lower estimate below this cutoff. Here include the first two cells
of the $2^{20}$-cell subtraction as well. Formula (4) extends
continuously to $t=0$ and the two decreasing factors are evaluated
at the positive right endpoints. Bound (30) at $b_0$ and $i/32$,
$92\le i\le160$, with $\eta=0.950+0.096t$. Between knots use the
secant in $t^4$ for the first line of (30). Indeed $t^2,t^3,t^4$
and $t^4/(1+t/4)$ are concave in $t^4$ (differentiate twice).
The log of the integrand after removing $e^t/\sqrt{1+t/4}$ in (1)
is therefore convex in $t^4$. Hölder preserves this log-convexity
after integration. Use 1024 equal cells in $t$ between each pair of
knots. On $[5,14]$ use (5) on 16384 equal cells, and above 14 use
the same tail estimate as in section 3b. The [driver](../sim/constc/excursion.py)
checks both cubic bounds at 100 bits with Arb.

## 4. How to approximate the continuum without a guessed error exponent

Consider finitely many optional sites (time, height), with fixed endpoints
and strictly increasing times. Minimize V over subsequences containing
the endpoints. The following estimates apply also to free costs.
Write h,k for adjacent selected lengths, p,q for their slopes with a
free slope set to zero. **At a minimum**

    |p-q| ≤ (h+k)/2.

Otherwise merging reduces the cost. The increase in B is hk(h+k)/4
and the saving in Q is hk(p-q)²/(h+k) or more if a free end is involved.

Move all interior site heights at speed at most ε. On an active partition
the absolute rate of change of V is bounded by
2ε sum |p-q| ≤ 2ε T. This applies to the minimum since there are finitely
many smooth competitors. Thus the minimum per time changes by at most
2ε under such a displacement over one unit of parameter time.

Next move interior times by at most η, preserving order, interpolating
linearly. At an active knot the time derivative has magnitude

    |(h²-k²)/4 - (p²-q²)| ≤ h|p|+k|q|+|h²-k²|/2.

Indeed express p+q as 2(hp+kq)/(h+k)+(k-h)(p-q)/(h+k) and use the
slope bound. The sum of the derivative magnitudes is at most

    2 sqrt(TQ) + sqrt(12 TB) ≤ 4 sqrt(TV).

Thus sqrt(min V/T) changes by at most 2η. The estimate extends by
limits to collapsing times inside groups, away from the endpoints:
along a fixed selected subsequence, unequal heights at coincident times
give infinite cost, equal heights can be combined with zero loss.
There are finitely many subsequences, and all collapsed internal pieces
are charged. The same proof works when several options share a time and
only one can be used.

**Range scheme.** Divide the time axis into cells of length h. At each
midpoint offer all heights between the minimum and maximum of the path
over its cell. Keep the two true endpoints. Denote the minimum per time
by R, and the true optimum per time by U. Then

    |sqrt(U)-sqrt(R)| ≤ h.

To prove it, take increasing finite site sets dense in every open cell,
including endpoints 0,T separately. Collapse their internal times to
cell midpoints. Before collapse, the optima tend to the full infimum by
continuity. Afterwards, the available heights become dense in each
cell range by continuity and the intermediate value theorem. The time
displacement is h/2. Finally replace each range by a finite net including
both extremes, with successive distances at most d. For its cost G,

    R ≤ G ≤ R+d.

For the second inequality include the finitely many optimizing heights
for R among the options, then move them to nearest net levels by at most
d/2. The height estimate applies. In particular the continuum cost is
between (sqrt((G-d)_+)-h)_+² and (sqrt(G)+h)², deterministically.
These bounds apply to any continuous path, regardless of roughness.
They are conservative for the tested grids.

An alternative deterministic approximation proof uses ordinary point
grids. Move heights in dense finite sets within each cell to the path
value at its midpoint, then collapse times. This costs at most twice
the maximum cell oscillation in cost per time and h in root cost.
The expected maximum oscillation tends to zero for fixed T by Brownian
continuity and integrable domination. Explicit tail bounds follow by
reflection and a union bound. Thus finite Gaussian integration suffices
in principle, without assuming any convergence law from the experiments.

## 5. Numerical experiment and its uncertainty

The [range optimizer](../sim/brownian_range.cpp) uses independent Brownian
increments and conditional bridge extrema. For unit duration, condition
on displacement x≥0 by reflecting if necessary. The upper maximum m
satisfies P(max>m|x)=exp(-2m(m-x)), m≥x. To simulate the lower extreme
given m use the absorbing heat kernel on (l,m) divided by the unrestricted
kernel. With D=m-l this is

    sum_{k integer} exp(-2 kD(kD+x)) - exp(-2(kD-l)(kD-l+x)).

This follows by reflecting the Gaussian kernel in each barrier (the image
sum has zero boundary values and the correct initial mass). Its m
derivative divided by 2(2m-x) exp(-2m(m-x)) gives P(min>l|max=m,x).
The implementation truncates the image sum and uses bisection. It uses
floating point and pseudo-random draws, not interval-certified sampling.

**Paper.** On N independent paths put S=sqrt(mean U), using either pinned or free
costs. As a functional of all Brownian motions, S is 1/sqrt(NT)-Lipschitz
under Cameron-Martin shifts. For fixed partitions this is the reverse
triangle inequality for the combined Euclidean vector of square-root
approximation costs and standardized increments, with shift norm bounded
by the integrated squared derivatives via Cauchy-Schwarz. Taking infima
preserves the bound. Equivalently first prove this on finite nested grids
of Gaussian increments and pass to the limit by one-piece domination.

Gaussian concentration gives either one-sided tail about E S at radius
s=sqrt(2 log(40)/(NT)) probability at most 1/40. Gaussian Poincare gives
Var(S)≤1/(NT). Applying a union bound to the needed two tails, using the
range inequalities and the triangle inequality in RMS, gives this 95%
interval under ideal sampling (bars mean averages over paths):

    [ (sqrt((Gbar_free-d)_+)-h-s)_+²,
      (sqrt(Gbar_pinned)+h+s)² + 1/(NT) ].

Indeed D(T)/T=E S_free² ≥ (E S_free)², and A(T)/T=E S_pinned²
≤ (E S_pinned)²+1/(NT). No correction extrapolating T is required.

**Simulation.** On 768 fresh paths with T=128, h=1/128, d=0.01 the two average grid
costs are 0.215080 and 0.224996. The resulting interval rounds outward
to [0.1904, 0.2410]. It includes discretization and horizon effects
under the stated probabilistic assumptions. The midpoint 0.22004 is
a descriptive estimate, with no unbiasedness claim. Neither a closed
form nor three-decimal precision follows.

### Reproduction from the oracle project root

    g++ -Ofast -march=native -fopenmp -static sim/brownian_range.cpp -o range.exe
    ./range.exe 0
    ./range.exe 128 > sim/brownian_range.csv
    ./range.exe 768 long > sim/brownian_long.csv
    Rscript sim/brownian_bounds.R
    python sim/brownian_lower.py

The sampler check uses 200,000 draws. Observed mean minimum, maximum,
squared range and probability of staying within [-1,1] were -0.79884,
0.79782, 2.77642, 0.37092, respectively. Reference values are
-sqrt(2/π), sqrt(2/π), 4 log 2, and about 0.37078. The short experiment
uses separate seeds and compares grids on identical paths.

## 6. Longer independent run

The [paired calculation](#paired-confidence-limits-without-extrapolation)
below gives the tighter interval. Both calculations use section 1
to cover both boundary conditions.

### Fixed height spacing

**Simulation.** The [1024 paired costs](../sim/brownian_precision.csv) give means of
0.218573 (free) and 0.219910 (pinned). Their midpoint is 0.219242
with Monte Carlo SE 0.000497. The mean gap is 0.001337 (SE 0.000044).
The conservative 95% interval for C under ideal sampling is
**[0.2075, 0.2262]**, rounded outwards. The midpoint is descriptive.
Its standard error measures sampling variation alone. See the
[full summary](../sim/brownian_precision_summary.csv). The 12-worker run
took 1186.4 seconds on a local Intel Core i7-12700.

This experiment fixes N = 1024 paths of duration T = 1024, time step
1/256 and maximum height spacing 0.005. Each path uses both boundary
conventions. The Monte Carlo standard error of the midpoint is the
sample standard deviation of the paired midpoints divided by 32.
[The analysis](../sim/brownian_precision.R) applies the same conservative
interval as in Section 5. It checks completeness and sorts by path ID.

**Simulation.** For the specific threshold $0.24$, the pinned side of
section 5 gives a stronger test under ideal independent sampling.
With $N=T=1024$, use the one-sided concentration radius
$s=\sqrt{128\log(10)/(NT)}$. If $C\ge0.24$, the probability of
a pinned mean at most $0.219911$ is at most $10^{-64}$, since
$
 (\sqrt{0.219911}+1/256+s)^2+1/(NT)<0.239728.
$
The recorded mean is below that cutoff. This is a tail bound under
the sampling model. It does not bound errors in the sampler, the
pseudo-random generator or the floating-point optimizer, and it
plays no role in the deterministic bounds.

The [parallel solver](../sim/brownian_precision.cpp) reuses the Brownian
range sampler. It discards a predecessor time when the minimum previous
cost plus the cubic charge and squared distance between the two height
ranges divided by elapsed time already exceeds a feasible cost for
every destination height, for both boundary conventions. The greatest
distance between the two ranges' endpoints gives such an upper bound
when used with the cheapest predecessor. A block can also be skipped
using just its minimum previous cost and the smallest cubic charge.
The first and last free edges receive their cubic charges only.

From the oracle project root with Rtools45 and R on PATH, run in PowerShell

    g++ -Ofast -march=native -fopenmp -static sim/brownian_precision.cpp -o ../.lake/bm_prec.exe
    ../.lake/bm_prec.exe 1 1024 1024 256 .005 12 9400000 > sim/brownian_precision.csv
    Rscript sim/brownian_precision.R

Arguments are the first path ID, path count, duration, reciprocal time
step, maximum height spacing, worker count and seed offset. The seed is
the offset plus the path ID. Workers can run disjoint ranges on different
machines. Keep one CSV header when combining them and use the same
compiler and standard library for identical pseudo-random draws.
The numerical check against the original optimizer used 36 paths at
the earlier resolution and eight at the new resolution, with offset
721000. The costs agreed to the 12 significant digits saved for each.

### Paired confidence limits without extrapolation

**Simulation.** The [5,104 rows](../sim/constc/bracket.csv.gz) give
**$0.21743\le C\le0.22216$ at 95% confidence** under the ideal model
below. The unrounded width is $0.004712$, about a quarter of the
width with fixed height spacing. The calculation uses neither a
convergence exponent nor an estimate of the eventual boundary bias.

| Stage | Free | Pinned |
|---|---:|---:|
| Estimated mean at 1024 cells per unit | 0.21914773 | 0.22042935 |
| Limits for the clipped means | 0.21835054 | 0.22123039 |
| Continuum limits, before outward rounding | 0.21743884 | 0.22215080 |

No observed cost was clipped. The clip is still needed in the proof.
On the upper side $b=0.471328$ to six decimals, $m-q>0.489999$
and the tail allowance $2Hq$ is below $0.000000802$.
A [separate calculation](../sim/constc/test_precision.py) multiplies
the factors directly with 50 decimal digits. The endpoints agree
within $10^{-14}$. This checks the arithmetic on saved rows only.

**Paper.** An independent AI agent [reviewed the coverage proof](../reviews/histogram-constants.md#paired-confidence-limits-and-slope-sweep).
No human has read this. Suppose paths are independent standard Brownian motions,
the ranges are exact and the optimizations and arithmetic exact. Use
one horizon $T$, with separate free and pinned costs per unit time
$R_r$ at resolution $r$ and $U$ in the continuum. By section 1,
$E U_{\rm free}\le C\le E U_{\rm pinned}$.

On the same path $|\sqrt{R_r}-\sqrt{R_{r/2}}|\le 1/r$. Move each pair
of neighboring midpoints to its common center, a distance $1/(2r)$,
and use section 4. Their ranges intersect at the value of the path at
the shared boundary, so their union is exactly the coarser range.
For $g(x)=\min(x,H^2)$ this gives $|g(R_r)-g(R_{r/2})|\le 2H/r$.

Use independent batches at successive doublings. Each observation
$X_{ij}$ at level $i$ is $g(R_r)-g(R_{r/2})$ on one path, except at
the base where it is $g(R_{r_0})$. Thus $\sum_i E X_{i1}=E g(R_{r_*})$
at the final resolution $r_*$. Take $s=1$ for free, $s=-1$ for pinned.
Fix centers $a_i$ and a positive $\lambda$ in advance.
With $n_i$ paths at each level require every factor below to be positive
throughout its support. By independence and $1+x\le e^x$,
$$
 P_s=\prod_{i,j}\left(1+\frac{s\lambda(X_{ij}-a_i)}{n_i}\right),
 \qquad
 E P_s\le\exp\left(s\lambda\left[E g(R_{r_*})-\sum_i a_i\right]\right).
$$
Markov's inequality gives a lower limit $L$ for free and an upper
limit $A$ for pinned, each of the form
$\sum_i a_i+s(\log P_s+\log\alpha)/\lambda$ with error probability
at most $\alpha$. A union bound covers both tails, even using the same
paths for both boundary conditions.

The clipped root is a contraction of the root. Section 4 and the
triangle inequality in $L^2$ therefore give a lower limit
$(\sqrt{L_+}-1/r_*)_+^2$ for $C$, and an upper limit
$b=\sqrt{A_+}+1/r_*$ for $\sqrt{E g(U_{\rm pinned})}$. To remove
the upper clip write $Z=\sqrt{U_{\rm pinned}}$, $\mu=EZ$ and fix
$0<m<H$. Put
$$
 q=\frac{\exp[-T(H-m)^2/2]}{T(H-m)}.
$$
If $b<m-q$, then $\mu<m$ on the coverage event. Indeed, if $\mu\ge m$,
$E\min(Z,H)\ge E\min(Z-\mu+m,H)\ge m-q$ by integrating the
Gaussian upper tail in section 5 from $H-m$ to infinity. This
contradicts $E\min(Z,H)\le b$. Integrating once more gives
$$
 E(Z^2-H^2)_+\le 2\int_H^\infty z e^{-T(z-m)^2/2}\,dz
 \le 2Hq.
$$
Thus use $b^2+2Hq$ as the upper limit for $C$ when the check passes,
and $+\infty$ otherwise.

**Simulation.** The [fixed design](../sim/constc/bracket.py) uses
$T=1024$, $H=0.625$, $m=0.49$, $\lambda=6450$ and $\alpha=0.025$.
Use 4096 independent paths at $r=16$ with centers 0.217 (free) and
0.219 (pinned), then $8192/r$ independent pairs at each doubling
through $r=1024$, with centers zero. The largest possible adverse
change times $\lambda$ is strictly below the sample count at each
level. Use the [continuous-height optimizer](constant-c.md#finer-grids-and-longer-windows)
with both boundary prices in one sweep, keeping any slope interval
needed by either. The floating-point sampler and solver are numerical
approximations to the ideal experiment.

## 7. A multilevel estimate

Write $C=\varphi(2)-\sum_{k\ge1}(\varphi(2^k)-\varphi(2^{k+1}))$, where $\varphi(r)$ is the least cost per unit length with knots in $\frac1r\mathbb Z$. Each difference is estimated on common paths, so its variance is small, and coarse meshes are cheap. The boundary term at the start is removed by a difference of two costs on the same path.

**Simulation.** In about two minutes on four cores ([multilevel.cpp](../sim/placement/multilevel.cpp)) this gives $\varphi(4096)=0.2225$ with standard error $0.0001$, summed over all levels.

The rest $\varphi(4096)-C$ is extrapolated from $cr^{-1/2}+c'r^{-e}$, fitted to $r\ge64$. It gives $C=0.2200$ for $e=\frac34$ and $0.2194$ for $e=1$, with statistical errors $0.0001$. The value $e=\frac32$ does not fit ($\chi^2=55$ with 5 degrees of freedom). So $C\approx0.2197\pm0.0005$, where the error is the choice of $e$ and is a judgment. The estimate agrees with the independent calculation in section 6.

**Lean.** The leading exponent $\frac12$ follows from the grid limit ([`phi_limit`](../lean/PhiFinite/LawFinal.lean)).

**Lean** in the local model on a mesh, [`cost_shares`](../lean/SharpRisk/Shares.lean). The exact shares of bias and noise follow from the [scaling argument in section 1](#1-existence-bounded-boundary-error-and-a-scaling-identity).

**Paper.** With deterministic knots of the best variable spacing the limit of the scaled risk is $\frac32 6^{-1/3}\int(f|f'|)^{2/3}$, with $\frac32 6^{-1/3}\approx0.8255$ (classical). The oracle that sees the sample has $C\int(f|f'|)^{2/3}$. So the ratio of the risks does not depend on $f$. Equal bins are worse by the factor $(\int f'^2)^{1/3}/\int(f|f'|)^{2/3}\ge1$, by Hölder's inequality.

**Simulation.** The estimated ratio is $C/0.8255\approx0.266$. As the risks are of order $n^{-2/3}$, the oracle does as well as deterministic knots with $(0.8255/C)^{3/2}\approx7.3$ times the sample. The [paired 95% interval](#paired-confidence-limits-without-extrapolation)
gives $[0.2633,0.2692]$ for the ratio and $[7.16,7.40]$ for the
sample-size factor, using the exact deterministic constant. For the normal density the corresponding estimate for equal bins is 8.6 in place of 7.3.
