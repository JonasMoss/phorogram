# Noise response, merges and free splits

See [bin-adapted response](bin-response.md) and the
[convex minorant comparison](homogeneous-gap.md#7-a-convex-minorant-bound-and-feasible-cuts)
for stronger width and price exclusions.

Paper proof draft for the [homogeneous experiment](homogeneous-gap.md).
The [numerical inequalities](../sim/homogeneous/check-response.py) use
rational bounds. The argument has not been formalised in Lean.

## Result

For a fixed floor $\delta>0$ and price $\lambda\ge0$ at unit slope, the
limiting lower expected risk $R$ is at least **0.83** in any of these cases:

* $\delta\ge2.937$,
* $\lambda\ge14.63$,
* $\delta\le 2.7\cdot10^{-6}$,
* $\lambda=0$ and $\delta\le0.54$.

Expected score gaps $o(L)$ on horizons $L$ are allowed. The remaining
interior includes the difficult region near $(\delta,\lambda)=(1.58,0.24)$.
This is a partial exclusion for the strict comparison with $3/(2\sqrt[3]6)$.

Write $g$ for the fitted histogram from $dY=x\,dx+dW$, $P$ for orthogonal
projection onto the selected bin space, and $m$ for its dimension. Thus
$g=PY'$ means taking increments divided by lengths. Use $B=\sum l^3/12$,
$N=\sum (\Delta W)^2/l$, $e$ for the nonnegative score gap, and
$r_L=E\|g-x\|^2/L=E(B+N)/L$. On any sequence with $r_L\le0.83+o(1)$
pass to a subsequence with $Em/L\to\mu$ and $EB/L\to v$. The floor
bounds $m/L$ and Jensen gives $v\ge1/(12\mu^2)$.

## 1. Resample low frequencies without moving the truth

The key conclusion is $\mu>0.3405$. On $[0,L]$ take normalised real
sine and cosine pairs at frequencies $\omega=2\pi j/L$, $j\ge1$, up
to a fixed cutoff. Let $A$ multiply each pair by a common continuous
weight $a(\omega)\in[0,1]$, vanishing on omitted modes. Write
$h=AW'$ for the random smooth function obtained by multiplying the
corresponding white noise coefficients.

Replace every selected standard normal coefficient $Z$ of the **noise**
by $(1-\epsilon a)Z+\sqrt{2\epsilon a-\epsilon^2 a^2}\,Z'$ using fresh
independent normals, for $0<\epsilon<1$. The new data have the same law.
The old partition is feasible on the new data. Its expected score increase
is at most $Ee$, since the two optimal scores have the same expectation.
All finite-horizon optima are integrable by the positive floor and the
Brownian supremum bound. Conditional expansion of the new squared heights
gives

$$
 2\epsilon E\langle g,h\rangle
 \ge E\operatorname{tr}(P(2\epsilon A-\epsilon^2 A^2))
     +\epsilon^2 E\|Ph\|^2-Ee .
$$

This uses a fit selected from the original data, with any auxiliary randomness
independent of the fresh noise. Since $E\langle x,h\rangle=0$, on dividing
by $\epsilon L$ we can let $L$ grow first and $\epsilon$ decrease afterwards.
The term $\operatorname{tr}(PA^2)/L$ is bounded by the number of modes per
length. This proves a lower response bound even for near-maximisers.

A frequency pair contributes to $\operatorname{tr}(PA)$ exactly

$$
 2a(\omega)\sum_I \frac{l_I}{L}\,
 \operatorname{sinc}^2(\omega l_I/2),\qquad
 \operatorname{sinc}(z)=\sin(z)/z .
$$

Put $r=0.83$ and $p(y)=1-y/12+y^2/360-y^3/20160$.
For $0\le z\le16$ the tangent of $p$ at $z$ minorises
$\operatorname{sinc}^2(\sqrt y/2)$ on all $y\ge0$.
Indeed $2(1-\cos\sqrt y)/y\ge p(y)$ by the degree-eight cosine upper
bound (successive integration starting from $\cos u\le1$).
The polynomial minus its tangent is $(y-z)^2(56-2z-y)/20160$,
nonnegative up to 24. After 24 the tangent is negative, as it is
decreasing and its value at 24 increases with $z$ up to 16, where it
is still negative.

For $\omega\le5/4$ use $z=12r\omega^2\le16$. The length-weighted
expected average of $y=\omega^2 l^2$ is $12\omega^2 EB/L\le z+o(1)$,
uniformly. The slope of the tangent is negative. Riemann summation gives

$$
 \liminf L^{-1}E\langle g-x,h\rangle
 \ge \frac1\pi\int_0^{5/4}a(\omega)p(12r\omega^2)\,d\omega .
$$

Also $E\|h\|^2/L$ and $E\|h'\|^2/L$ converge to the same integrals
with integrands $a^2$ and $\omega^2a^2$, respectively, including $1/\pi$.

## 2. Keep an approximation cost while using the response

Fix $d=2.85$. On each bin of length $l$, at distance $s$ from the
nearer endpoint, set $\phi=-(d/2-s)_+$ on the left half and
$\phi=(d/2-s)_+$ on the right. This is orthogonal to every bin constant.
Let $K$ be the primitive of $-\phi$ vanishing at both ends, so
$K=d^2/8-(d/2-s)_+^2/2$. Direct integration gives, with $u=(d-l)_+$,

$$
 2\int_I x\phi-\int_I\phi^2=d^2l/4-d^3/6+u^3/6,
$$
$$
 \int_I(K-d^2/12)^2=
 d^4l/576-d^5/2880+d^2u^3/288-u^5/320 .
$$

Expand the square after subtracting $h$ from $g-x$. Bound the remaining
square $\|x+h-g\|^2$ below by $2\langle x+h-g,\phi\rangle-\|\phi\|^2$.
Integration by parts gives $\langle h,\phi\rangle=\langle h',K-d^2/12\rangle$
since $h$ is periodic. Young's inequality costs
$3\|h'\|^2+\|K-d^2/12\|^2/3$. The short-bin remainder is nonnegative
since $1/6\ge d^2/864$. Consequently

$$
 r_L\ge \frac{E[2\langle g-x,h\rangle-\|h\|^2-3\|h'\|^2]}L
 +\frac{d^2}4-\frac{d^4}{1728}
 -\frac{Em}L\left(\frac{d^3}6-\frac{d^5}{8640}\right).
$$

Choose $a=p(12r\omega^2)/(1+3\omega^2)$ on the retained band.
It belongs to $[0,1]$. The first term has liminf at least

$$
 \frac1\pi\int_0^{5/4}\frac{p(12r\omega^2)^2}{1+3\omega^2}\,d\omega .
$$

The integrand is decreasing. A 1,000-panel right sum with $\pi<22/7$
shows the full lower bound exceeds $0.83036$ at $\mu=0.3405$ and hence
at all smaller counts. This proves the claim. Now $\delta\mu\le1$
and the [merge bound](gap-analytic.md) gives
$\lambda\mu\le 6v+2(R-v)\le6r$ along a subsequence realising $R\le r$.
These prove the first two exclusions.

## 3. Small floors at every price

Let $m_0=0.3405$. In the [Brownian drift score bound](homogeneous-gap.md)
we can now use $\mu\ge\max(m_0,1/\sqrt{12v})$. The centred optimal
expected score per length is bounded above, up to $o(1)$, by

$$
 r+1/s+s\sqrt{12v}-2v-\lambda\max(m_0,1/\sqrt{12v}).
$$

For $\lambda\le5$ take $s=0.7$ and bound this by $2.994-\lambda m_0$.
For $5\le\lambda\le14.63$ take $s=0.58$. The maximum occurs at
$v_0=1/(12m_0^2)$ because the derivative is positive below and negative
above that point. This gives $2.82-\lambda m_0$.

In windows of length $D=2.7$ use $M=999999$ candidate bins of length
$D/(M+1)=2.7\cdot10^{-6}$, starting at the left endpoint. Leave one
bin-width of clearance. Select the largest absolute standardised increment
in each window and fill the gaps between successive selected bins as in
[the tiny-floor argument](gap-analytic.md). Ignore bounded end strips by
omitting the first and last windows and joining the outer gaps to the ends.
The squared maximum has mean $H>25$ by a right Mills sum with spacing
$1/16$ up to 55, checked by rational arithmetic. The cross term vanishes
by sign symmetry. The gap and tiny bin have total expected bias at most
$D^3/8$ per window by the same cube expansion, using variance at most
$D^2/12$ for each selected position.

We can keep almost all the gap noise. Conditional on the winning index,
each losing standardised increment has second moment $(M-H)/(M-1)$ by
exchangeability. Mixed moments vanish by separate sign flips, even
conditional on the winning indices. Clearance increments have variance one
in standardised units. Since $H\le4\log(M\sqrt 2)$ by the exponential
moment at $1/4$, each gap has conditional expected squared standardised
increment at least $0.999$. The lower score bound is therefore

$$
 (25+0.999-2\lambda)/D-D^2/8.
$$

It beats the corresponding upper bound at both right endpoints 5 and
14.63, hence throughout both price ranges by linearity.

## 4. Free splits at zero price

### Which bins can attain the floor?

**Theorem (Paper).** Fix $0<\delta\le L$ and observe
$Y(t)=W(t)+t^2/2$ on $[0,L]$. Allow all real cuts. Almost surely,
simultaneously for every feasible count $m$, every maximiser of
$\sum_I(\Delta Y_I)^2/|I|$ at that count has **all widths strictly
above** $\delta$ if $m\delta<L$. When $m\delta=L$ the regular
partition is forced. This covers every exact penalised optimum at
every price $\lambda\ge0$ on a single event. An independent AI agent
checked the argument. No human has read this.

**Proof.** Call a bin tight if its width equals $\delta$. At an
internal cut $c$ let $u,v$ be the empirical heights on the left and
right. Moving the cut to $x$ and keeping both heights fixed gains
$$
  2(u-v)\left[Y(x)-Y(c)-\tfrac12(u+v)(x-c)\right]
$$
in the criterion $\sum_I(2h_I\Delta Y_I-|I|h_I^2)$, whose maximum over
heights is the fitted energy. The gain must be nonpositive for each
feasible move. If the cut can move over a one-sided interval then
$u\ne v$. Indeed, if $u=v$, keeping the heights gives equality on
that whole interval. Refitting gains $\sum_I |I|(\Delta Y_I/|I|-u)^2$
over the two changed bins. This would have to vanish for every $x$,
forcing $Y$ to be affine there, almost surely impossible by checking
rational subintervals. Consequently for $\sigma=\operatorname{sign}(u-v)$
and sufficiently large positive integer $M$ we have
$$
  \sigma W(x)\le\sigma W(c)+M|x-c|
$$
throughout the interval of feasible moves.

Take a maximal run $[s,s+k\delta]$ of $k\ge1$ tight bins. Unless the
run fills the horizon, its left endpoint can move left when internal,
and its right endpoint can move right when internal, by the slack in
the neighbouring bins. If just one endpoint is internal, it is a
fixed time $k\delta$ or $L-k\delta$. One-sided support there has
probability zero by Brownian reflection and equivalence under constant
drift, taking a countable union over signs, integer slopes and rational
radii.

Suppose both endpoints are internal. Choose rational $a<s<b$ with
$b-a<\delta$ so close that the supports hold on $[a,s]$ and
$[s+k\delta,b+k\delta]$. The first support makes $s$ a running
maximum time of $\sigma W(x)+Mx$ from $a$. The other makes
$s+k\delta$ a running maximum time of $\sigma'W(x)-M'x$ going
backwards from $b+k\delta$. The two windows are disjoint. After
subtracting the respective starting values and reversing the second
window, the paths are independent Brownian motions with constant
drifts on $[0,T]$, $T=b-a$. We can discard these drifts for a null
event, since the change of law for drift $d$ has positive density
$\exp(d W(T)-d^2T/2)$.

For Brownian motion the gap below the running maximum has the law of
absolute Brownian motion. Indeed, from gap $z\ge0$ the next gap after
time $v$ has the law of $\max(z,\sup_{u\le v}B(u))-B(v)$ for a fresh
Brownian motion $B$. Reversing the increments, its probability of
being at most $y\ge0$ is
$$
  P\left(B(v)\le y-z,\ \sup_{u\le v}B(u)\le y\right)
  =\Phi((y-z)/\sqrt v)+\Phi((y+z)/\sqrt v)-1
$$
by reflection. This is the transition law of $|z+B(v)|$.

The two records therefore require $B_1(t)=B_2(T-t)=0$ somewhere in
$0<t<T$ for independent standard Brownian motions. On any compact
$[p,q]\subset(0,T)$ the second process has a law equivalent to Brownian
motion started at time $p$ with distribution $N(0,T-p)$. Indeed, writing
$\varphi_v$ for the $N(0,v)$ density, the density ratio on a path $z$ is
$\varphi_{T-q}(z(q))/\varphi_{T-p}(z(p))$ by symmetry of the transition
densities. The pair would thus have to hit a point in the plane. From
radius $r\in(\epsilon,R)$ the probability of reaching $\epsilon$
before $R$ is $\log(R/r)/\log(R/\epsilon)$ by harmonicity of the log
radius. Sending $\epsilon$ to zero and then $R$ to infinity rules out
this hit. Countably many interior intervals, windows, signs, slopes
and run lengths suffice. This proves the theorem.

**Consequences (Paper).** The exception when $L/\delta=n$ is integral
is necessary even for a fixed finite price. For $Y(t)=At^2/2$ the best
penalised score at count $m\le n$ is
$A^2L^3(1/3-1/(12m^2))-\lambda m$ by Jensen's inequality. For $A$
large the forced partition wins strictly. This persists on a uniform
neighbourhood by compactness and continuity, and that neighbourhood
has positive probability by Brownian full support.

If $L/\delta$ is nonintegral, almost surely the entire collection of
optimal partitions is locally constant in the floor, uniformly over
prices. Indeed the feasible counts are the integers
from one to $\lfloor L/\delta\rfloor$, unchanged for nearby floors.
For each count the maximisers form a compact set with a positive
minimum slack, so a small increase has no effect. If a sequence of
smaller floors tending to $\delta$ admitted additional maximisers,
each such new partition would have some width below $\delta$.
A convergent subsequence would give a maximiser at $\delta$ with a
tight bin, a contradiction. There are only finitely many counts.

In fact fix $m\ge2$ and let $V_m(d)$ be the best fitted energy for
$m$ bins at floor $d$. On $[a,L/m]$ for $0<a<L/m$, almost surely
$-dV_m$ is a **nonzero singular continuous measure**. Indeed $V_m$ is
nonincreasing and continuous, by writing the widths as
$d+(L-md)p_i$ for $p$ on the fixed probability simplex. This also gives
joint measurability in the path and floor. Local constancy holds almost
everywhere by Fubini, since it can be tested on rational neighbourhoods.
Yet $V_m(a)>V_m(L/m)$ almost surely. Otherwise the regular grid would
also be optimal at $a$, forcing one-sided support at its deterministic
movable cuts. The random neighbourhood of constancy gives no zero
derivative claim for the expected optimal score.

Whenever $m\delta<L$ every optimal internal cut has support on both sides.
By the [sharp contact lemma](greedy-risk.md#3-continuity-on-a-fixed-brownian-interval)
it is a strict local extremum of $W$. In particular the internal cut
vector of any measurable optimiser at this count ($m\ge2$) has a joint density.
Each such vector consists of extremum times in disjoint rational
windows. For each fixed choice of windows and signs the times have
independent arcsine densities by independent increments, so a null
set of vectors is avoided over all countably many choices.

If $L/\delta$ is nonintegral, on this fixed horizon it suffices to
offer as cuts the times of the Brownian maximum and minimum in every
closed mesh cell. This recovers every maximiser for all sufficiently
fine meshes. Indeed there are only finitely many
optimal cut locations over all counts. Otherwise a sequence of distinct
locations $c_n$ would converge to $c$, passing to a convergent subsequence
of partitions optimal at the same count and the same cut index.
Their limit is optimal with slack on both sides of $c$. Hence the
supports have a common sign, radius and slope bound for all sufficiently
late terms, since the limiting jump is nonzero. This gives
$\sigma(W(c)-W(c_n))/|c-c_n|\le M$, whereas sharp contact at $c$
makes this ratio tend to infinity. Thus a single sufficiently small
mesh size works for all the strict extrema in question. At integral
$L/\delta$, also include the forced regular grid. This gives no rate
uniform in $L$.

Finally at $\lambda=0$ every exact optimum almost surely has widths
**strictly less than** $2\delta$. A longer bin admits a strictly
profitable split by nonaffinity. A bin of width exactly $2\delta$
could be bisected at no loss, producing another optimum with tight
bins. The theorem would force the whole new partition to be the regular
grid. This requires two adjacent empirical heights on that deterministic
grid to be equal, a null event.

### Near maximisers

Here is the extension needed for expected gaps $o(L)$. For any fixed
$H>2\delta$, the expected length fraction of bins longer than $H$
vanishes on a bounded-risk subsequence. First restrict lengths to $[H,M]$
for fixed $M>H$. For each location $x$, minimise over all such intervals
containing $x$ the maximum feasible split gain. This is a positive random
variable $J_x$ by compactness, continuity (parametrise the split by a
fraction of the available slack) and the same nonaffinity. Its law is
stationary upon extending the noise to the whole line, since an added
linear trend in the cumulative observation leaves the gain unchanged.
Splitting each selected bin once at its best location gains at most $e$
in total. Thus the expected covered fraction is bounded by
$P(J_0\le u)+M Ee/(uL)$ for any $u>0$. Send $L$ to infinity, then
$u$ to zero. Bins beyond $M$ cover expected fraction at most $12r_L/M^2$.

For the cross term $-2X$ integrate the two endpoint drops from $W(x)$.
The long-bin contribution to its upper bound vanishes per length.
Indeed use the two drifted suprema with drift one from the original note.
Their second moments are uniformly bounded by the exponential supremum
law. Cauchy–Schwarz handles their integral over the vanishing fraction,
and also the drift cost since $\sum l^3=12B$.

On bins of length at most $H$, each endpoint is within $H$ and at
least one is within $H/2$. Use both independent one-sided Brownian maxima
up to $H$ and subtract the smaller of their increases after $H/2$.
This upper bound is nonnegative and can be integrated over all $x$.
Each increase has law $\sqrt{H/2}(|Z|-|Z'|)_+$ by reflection and
independent increments, for independent standard normals. Its rescaled
tail at $u\ge0$ is $\operatorname{erfc}(u/2)^2/2$ by rotating the
two normals. The mean of the smaller rescaled increase is at least
$\int_0^{\sqrt\pi}(1-u/\sqrt\pi)^4du/4=\sqrt\pi/20$.
Send $H$ down to $2\delta$. The expected centred score per length
is at most

$$
 R-\delta^2/6+(4/\sqrt\pi-\sqrt\pi/20)\sqrt\delta+o(1)
$$

along the chosen subsequence, since the score equals loss minus twice
bias plus the cross term.

### A continuous split comparator

Use blocks of length $T\delta$ with $b=0.3$, $T=2+b$. In scaled
coordinates let $W$ be standard Brownian motion on $[0,T]$.
Choose the split $1+s$, $0\le s\le b$, to maximise the absolute
Brownian bridge $|Q_s|=|W(1+s)-(1+s)W(T)/T|$, breaking ties leftmost.
This rule is invariant under global sign change. Its expected cross term
is zero. The total noise on the two bins equals
$W(T)^2/T+T Q_s^2/((1+s)(T-1-s))$, hence has mean at least
$1+(4/T)E\max_s Q_s^2$.

For independent $H_0\sim N(0,1/2)$, Brownian motion $U$ on $[0,b]$
and standard Brownian bridge $V$ of duration $b$, one has

$$
 Q_s\ \stackrel{d}{=}\ H_0+\sqrt{2/T}(U_s-U_b/2)+\sqrt{b/T}\,V_s.
$$

Indeed the average of the two endpoint bridge values is half the
difference of the independent outer unit increments. Their bridge-value
difference has variance $2b/T$ and is independent of that average.
The residual after linear interpolation is an independent bridge,
as on the displayed right side. Conditional Jensen discards $V$.
Maximising in the direction of the sign of $H_0$ gives a squared
maximum at least $(|H_0|+\sqrt{2/T}(\max U-U_b/2))^2$ in distributional
lower bound by symmetry. The latter Brownian term before scaling has
mean $\sqrt{2b/\pi}$ and second moment $3b/4$.
For the second moment use $E(\max U)^2=E(\max U-U_b)^2=b$.

Putting $v_b=2b/T$ gives a noise coefficient
$[1+4(1/2+2\sqrt{2v_b}/\pi+3v_b/4)/T]/T>1.308$.
The worst bias occurs at an endpoint split. Concatenate blocks, reserving
a bounded terminal bin, to lower bound the centred score per length by

$$
 1.308/\delta-\frac{1+(1+b)^3}{12T}\delta^2+o(1).
$$

At $\delta=0.54$ this contradicts the upper bound for $R\le0.83$.
The lower score decreases and the upper score at $R=0.83$ increases
throughout $(0,0.54]$, proving the fourth exclusion.
