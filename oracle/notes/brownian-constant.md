# The universal Brownian histogram constant

This supplements [the oracle limit](sharp-honest-oracle.md). All infima use
arbitrary **finite** partitions. There need not be a finite minimizer.

For a continuous path W on [0,T] let

    B(P) = sum h_i³/12,       Q(P) = sum (Δ_i W)²/h_i,
    V(P) = B(P)+Q(P).

Write A(T) for the expectation of the infimum for standard Brownian motion
and D(T) for the free version omitting the first and last Q charges (once
if there is only one piece). The constant C in the histogram theorem satisfies

    0.125781 < C < 0.274892 .

Both endpoints are **Computer-assisted**. Section 3c bounds every possible
chord at a fixed time to obtain the lower bound. Section 3b constructs
a partition for the upper bound. Section 3a gives analytic bounds (**Paper**).
AI agents [reviewed the proofs](../reviews/histogram-constants.md).
No human has read this.
Sections 2 and 3 give simpler bounds. A construction with one extra
split is in [parabolic-excursions.md](parabolic-excursions.md).

The simulations suggest about 0.220. See also [the continuous-height
range calculation](constant-c.md#route-3-optimize-over-the-entire-range-of-each-cell),
which estimates both $C$ and the grid correction $c$. The interval in
section 6 is probabilistic.
Neither endpoint above uses simulation.

## 1. Existence, bounded boundary error and a scaling identity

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

**Cost shares.** For any b>0 the limiting expected minimum per time of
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

With r=0.78, t=7.6 the right side exceeds 0.030004. The integrand is
convex as a decreasing convex function of a concave function. Thus
midpoint quadrature underestimates it. [Rational arithmetic](../sim/brownian_lower.py)
checks 128 midpoints with upward-rounded square roots and an integrated
even Taylor polynomial majorizing exp(-x²/2). It uses π>3.14159265.

## 3a. Two bounds from smoothing the path

**Paper.** The revised lower bound had one independent AI referee and the upper bound had two. [Reports](../reviews/histogram-constants.md). No human has read this. The bounds are analytic.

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

## 3b. The cost between successive contacts

**Computer-assisted.** $C<0.274892$. Two AI agents [refereed this section independently](../reviews/histogram-constants.md). No human has read this. The [interval calculation](../sim/constc/excursion.py) checks the Gaussian moment bound and the final one-dimensional integrals.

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

For $0<t\le4$ put $\eta(t)=0.840+0.096t$ and $x=x(t)=t\sqrt{2+t\eta(t)}$. We will show
$$
 f(t)\ge \frac{e^t}{\sqrt{1+t/4}}\left(\frac{x}{\sinh x}\right)^{3/2}.\tag{4}
$$
Tilt the excursion law by $\exp(-x^2 V/2)$. By the three-dimensional bridge representation this gives the norm of three independent centered Gaussian bridges of covariance $K_x=(-d^2/ds^2+x^2)^{-1}$ with Dirichlet endpoints. The normalizing integral is $(x/\sinh x)^{3/2}$ by the sine eigenvalues and Euler's product. By Jensen applied to the remaining exponential in (1), it suffices to show under this tilted law that
$$
 \mathbb E_x\left[A^2+t\int Z^2\right]\le\eta(t)\mathbb E_x V ,
$$
since $J+D^2=\int Z^2$. The linear function $\eta$ is chosen to majorize this ratio on the required interval.

Write $\sigma_s^2=K_x(s,s)$, $r=\int\sigma_s^2\,ds$, $z=1-8/(3\pi)$. Then $\mathbb E_x V=3r$. The mean and variance of the norm of a standard Gaussian triple are $\sqrt{8/\pi}$ and $3z$. At two interior times $s,u$ with coordinate correlation $\rho=K_x(s,u)/(\sigma_s\sigma_u)$,
$$
 0\le\operatorname{Cov}_x(e(s),e(u))\le3z\sigma_s\sigma_u\rho^2 .
$$
Indeed the centered norm is even. Its Hermite expansion has only degrees $j\ge2$, all even, and the covariance multiplies the squared coefficients by $\rho^j$. By the arithmetic-geometric mean inequality on $1/\sigma_s^2,1/\sigma_u^2$, the integral of the covariance over both times is at most $3zH$, where
$$
 H=\int_0^1\frac{\int_0^1 K_x(s,u)^2\,du}{K_x(s,s)}\,ds.
$$

For the mean function, the map $e\mapsto Z$ satisfies $\int Z^2\le V/\pi^2$ by extending $Z$ antiperiodically to a mean-zero function of period two. For the centered part, use the kernel $1/4-|s-u|/2$ of the quadratic form $\int Z^2$ (integrate the two factors $\mathbf{1}_{s\le v}-1/2$ and $\mathbf{1}_{u\le v}-1/2$ over $v$). The covariance is nonnegative, so this kernel can be bounded above by $1/4$. Thus the sufficient inequality after division by 3 is
$$
 (1-z)\left[(\int\sigma_s\,ds)^2+tr/\pi^2\right]+z(1+t/4)H\le\eta(t)r .\tag{4a}
$$

Here are details of the interval check for (4a). The diagonal of the Dirichlet Green kernel and its integral are
$$
 \sigma_s^2=\frac{\cosh x-\cosh(x(2s-1))}{2x\sinh x},\qquad
 r=\frac{x\coth x-1}{2x^2}.
$$
The integrand in $H$ equals $-\partial_{x^2}\log K_x(s,s)$ by differentiating the resolvent. Hence
$$
 H=\frac{\coth x+1/x-2\int_0^1 s\coth(xs)\,ds}{2x}.
$$
The quantities $\sigma_s^2,r,H$ all decrease in $x$. For the last, the diagonal is log-convex in $x^2$ as a positive mixture of exponentials by the sine expansion and $1/y=\int_0^\infty e^{-vy}\,dv$. At $x=0$ the diagonal is $s(1-s)$, $r=1/6$ and $H=1/18$.

On each of $8192$ equal intervals $[a,b]$ in $[0,4]$ use $x(a)$ and the multiplier $t=b$ on the left of (4a), and $\eta(a)r(x(b))$ on the right. Bound $\int\sigma_s\,ds$ above by summing $\sqrt{|I|\int_I\sigma_s^2\,ds}$ over intervals with endpoints $j^2/(2m^2)$ for $0\le j\le m$ and their reflections around $1/2$, with $m=16$. Integrate the diagonal exactly on each. In $H$, use the lower midpoint sum on $m$ equal intervals for $s\coth(xs)$, convex since $y\coth y\ge1$ for $y>0$. All interval checks pass.

### Long gaps

Set $u=t/\sqrt8$, $d=t^2(u\coth u+t/2)$, $p=t^{3/2}(1+t)$ and $v=(p^2/2)^{1/3}$. For $2\le t\le14$,
$$
 f(t)\le \frac{\sqrt{2\pi}\,p}{\sqrt{1+t/4}}
 \exp(t+p^2/(4d)-2.338v)(1+3e^{-1.562v}).\tag{5}
$$
Indeed $V+(t^2/2)J\ge u\coth(u)A^2$. For a function with endpoint difference $A$ the minimum of $\int (Y'^2+4u^2Y^2)$ is attained at $Y(s)=A\sinh(2u(s-1/2))/(2\sinh u)$ by integration by parts. Apply it to $Z-D$. Thus (1) contains suppression at least $d A^2$. Use $-d A^2\le p^2/(4d)-pA$ and the [excursion area transform](parabolic-excursions.md), $\mathbb E e^{-pA}=\sqrt{2\pi}p\sum_j e^{-a_j v}$, where $\operatorname{Ai}(-a_j)=0$ and the roots are in increasing positive order. Arb checks $a_1>2.338$, $a_2>3.9$. Up to $y\ge3.9$ consecutive roots are at least $\pi/\sqrt y$ apart by the Airy equation and the Dirichlet Poincaré inequality. The count starting from the second root is therefore at most $1+(y-3.9)\sqrt y/\pi$. Integrating against $v e^{-vy}$ gives at most $3e^{-3.9v}$ for $v\ge3$ (use $\sqrt{3.9+r}\le2+r$).

For the remaining tail let $P(s)=\mathbb E(1-s/L)_+$, the probability of no contact on an interval of length $s$ by the uniform observation time in (1). Section 3a gives $P(s)\le e^{-2s}$. When $L>14$, $\int_{10}^L s(1-s/L)\,ds\ge L^2/36$. Hence the contribution of those lengths to $b$ is at most $3\int_{10}^\infty s e^{-2s}\,ds=63e^{-20}/4$.

### Certificate

Take $l=5/2$ and subtract $l^2/12$ using the unit mass in (1). Thus
$$
 b\le\frac{l^2}{12}+\int_0^{14}(t^2-l^2)\frac{f(t)}{12\pi\sqrt t}\,dt+\frac{63}4e^{-20}.
$$
Use (4) for the subtractions here and in (3), and (5) for the addition. The script substitutes $t=ls^2$ and $4s^2$ in the two subtractions and $t=l+(14-l)s$ in the addition. It encloses each integrand over $2^{18}$ equal subintervals of $[0,1]$ with Arb balls, omitting the first two cells only in the subtractions. Run `python3 oracle/sim/constc/excursion.py` with `python-flint==0.9.0`. The separate checks give $b<0.063637$ and $q<0.219908$. Substituting the **unrounded** interval enclosures in $3(bq^2/4)^{1/3}$ gives $C<0.274892$.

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

On N independent paths put S=sqrt(mean U), using either pinned or free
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

On 768 fresh paths with T=128, h=1/128, d=0.01 the two average grid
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

The [1024 paired costs](../sim/brownian_precision.csv) give means of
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

## 7. A multilevel estimate

Write $C=\varphi(2)-\sum_{k\ge1}(\varphi(2^k)-\varphi(2^{k+1}))$, where $\varphi(r)$ is the least cost per unit length with knots in $\frac1r\mathbb Z$. Each difference is estimated on common paths, so its variance is small, and coarse meshes are cheap. The boundary term at the start is removed by a difference of two costs on the same path. In about two minutes on four cores ([multilevel.cpp](../sim/placement/multilevel.cpp)) this gives $\varphi(4096)=0.2225$ with standard error $0.0001$, summed over all levels.

The rest $\varphi(4096)-C$ is extrapolated from $cr^{-1/2}+c'r^{-e}$, fitted to $r\ge64$. It gives $C=0.2200$ for $e=\frac34$ and $0.2194$ for $e=1$, with statistical errors $0.0001$. The value $e=\frac32$ does not fit ($\chi^2=55$ with 5 degrees of freedom). So $C\approx0.2197\pm0.0005$, where the error is the choice of $e$ and is a judgment. This agrees with section 6, which uses other code and another method. The leading exponent $\frac12$ is now proved ([`phi_limit`](../lean/PhiFinite/LawFinal.lean)). The second exponent remains a modeling choice.

*Exact shares.* Replace $L^3/12$ by $aL^3/12$. By scaling the least cost is $a^{1/3}C$. The derivative at $a=1$ shows that in the optimum the bias is exactly one third of the cost and the noise two thirds.

*Before and after the data.* With deterministic knots of the best variable spacing the limit of the scaled risk is $\frac32 6^{-1/3}\int(f|f'|)^{2/3}$, with $\frac32 6^{-1/3}=0.8255$ (classical, not in Lean). The oracle that sees the sample has $C\int(f|f'|)^{2/3}$. So the ratio of the risks does not depend on $f$. It is $C/0.8255\approx0.266$. As the risks are of order $n^{-2/3}$, the oracle does as well as deterministic knots with $(0.8255/C)^{3/2}\approx7.3$ times the sample. The conservative 95% interval of section 6 for $C$ gives $[0.251,0.274]$ for the ratio and $[6.97,7.94]$ for the factor. Equal bins are worse by the factor $(\int f'^2)^{1/3}/\int(f|f'|)^{2/3}\ge1$, by Hölder's inequality. For the normal density this gives 8.6 in place of 7.3.
