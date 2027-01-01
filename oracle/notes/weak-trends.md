# The price of knowing a nearly uniform density

**Paper result.** For two opposite linear trends too small to distinguish
statistically, the empirical histogram oracle asymptotically has **one
fifth** of the optimal worst-case risk with free cuts or $b_nG\to\infty$. Over fixed smooth monotone directions the sharp
lower and upper limits of the attainable-to-oracle risk ratio are 3 and
$3\pi/(3\pi-8)\approx6.61491$. For $h(t)=t-1/2$ there is also an
exact threshold on aligned grids.

The [one-root greedy calculation](greedy-thirds-empirical.md) already
gives the linear coefficient $1/60$ as an upper bound on the optimal
risk coefficient. Here we derive the optimum directly, extend it to other
shapes and compare with attainable statistical risk. These sequences
approach the uniform density, excluded from the compact classes of
[Uniform](../lean/Uniform.lean). The obstruction in
[NoUniform](../lean/NoUniform.lean) works even away from uniformity.

## In Lean

The following is proved in Lean, by a proof without the Brownian bridge that counts the observations in $n$ cells of equal
probability exactly:

* the factor five for the line with free cuts ([`ratio_five`](../lean/WeakTrend/Main.lean));
* for free cuts and Lipschitz $h$, the limit of the mean and formula (1) in Theorem 1, with $D(h)$ given by the
  integral over the endpoint intensity in section 4 ([`shape_limit`](../lean/WeakTrend/ShapeLimit.lean),
  [`shape_ratio`](../lean/WeakTrend/ShapeRatio.lean)):
  $$D(h)=\int_{0<s<t<1}\operatorname{Var}_{(s,t)}(h)\,\frac{ds\,dt}{2\pi\sqrt{s(t-s)(1-t)}}>0,$$
  where $\operatorname{Var}_{(s,t)}(h)$ is the variance of $h$ at a uniform point of $(s,t)$. For the line $D=1/60$;
* cutting exactly where the two distribution functions agree costs only $o(b_n^2)$ in mean
  ([`cross_oracle`](../lean/WeakTrend/ShapeLimit.lean));
* for $n\mid G$ and $|b_n|KG\le4$, with $K$ the Lipschitz constant of $h$, no histogram on the grid beats one
  bin, for any sample ([`grid_one`](../lean/WeakTrend/Grid.lean)).

The connection with the Brownian bridge is also in Lean. The bridge has no zero in $[s,t]$ with the probability in
section 4 ([`free_prob`](../lean/WeakTrend/Bridge.lean)). The two zeros around a point have the endpoint intensity as
joint density ([`zeros_law`](../lean/WeakTrend/BridgeLaw.lean)). So $D(h)=\mathbb ED_B(h)$ for Lipschitz $h$
([`bridge_loss`](../lean/WeakTrend/BridgeMean.lean)), and the bin around a uniform point converges in law to the
excursion interval around it ([`gaps_bridge`](../lean/WeakTrend/BridgeMean.lean)).

The rest is on paper only: the law of $L_n/b_n^2$, continuous $h$ that are not Lipschitz, grids with $b_nG\to\infty$,
Theorem 2 apart from the factor five, and grids with $|b_n|KG>4$.
[Numerical and exact checks](../sim/weak_trends_check.py) cover the linear
projection, the onset coefficient and small instances of both grid problems.
Two independent AI reviews ([A](../reviews/weak-trends-a.md),
[B](../reviews/weak-trends-b.md)) identified the slope qualification
in Theorem 3. The exact two-endpoint formula in §6 comes from review A.

## 1. Experiment and results

Fix a nonzero continuous mean-zero function $h$ on $[0,1]$.
Let $b_n>0$, $\sqrt n b_n\to0$. Draw $n$ independent observations from
one of the two densities
$$
 f_{n,\pm}=1\pm b_n h,
$$
which are positive eventually. On a finite partition into intervals,
the histogram height on each bin is the empirical proportion divided
by length. The oracle knows the density and sees the sample. Let
$L_{n,\pm}$ be its infimal integrated squared error and
$R_{n,\pm}=\mathbb E_\pm L_{n,\pm}$ its risk. Specify either free
cuts or a deterministic uniform grid of $G=G_n$ cells.

Let $B$ be a standard Brownian bridge, $Z$ its zero set and
$\mathcal E$ the components of $[0,1]\setminus Z$. Put
$$
 D_B(h)=\sum_{I\in\mathcal E}\int_I(h-\bar h_I)^2,\qquad
 \bar h_I=|I|^{-1}\int_I h,\qquad D(h)=\mathbb E D_B(h).
$$

**Theorem 1.** For free cuts, or grids with $b_nG\to\infty$,
$$
 L_{n,\pm}/b_n^2\Rightarrow D_B(h),\qquad R_{n,\pm}/b_n^2\to D(h).
$$
The best worst-case risk ratio for this pair satisfies
$$
 \lim_{n\to\infty}\inf_{\widehat f}
 \max_{\sigma=\pm}\frac{\mathbb E_\sigma\|\widehat f-f_{n,\sigma}\|_2^2}
 {R_{n,\sigma}}
 =\frac{\|h\|_2^2}{D(h)}.                                      \tag{1}
$$
The infimum allows all measurable estimators, even if they know
$h,b_n$ and use independent randomization. One bin attains the limit.

**Theorem 2.** The ratio in (1) is 5 for $h(t)=t-1/2$. Its supremum
over fixed directions is $3\pi/(3\pi-8)$, already over smooth strictly
monotone directions. The infimum over monotone directions is 3.
These are extrema of limits, with no uniform claim over shapes varying
with $n$.

**Theorem 3.** For $n\mid G$ there is a family of limiting risk
coefficients $D_c(h)$ when $b_n G\to c\in[0,\infty]$. Equation (1)
holds with $D_c(h)$ in the denominator. For $h(t)=t-1/2$ the
ratio is 1 through $c=4$, strictly above 1 for $4<c<\infty$ and
5 at infinity. The improvement starts at order $(c-4)^{5/4}$.
Sections 5 and 6 give the law and the coefficient. For slope $m\ne0$
the threshold in $c$ is $4/|m|$. Indeed (4) gives
$D_{B,c}(mh)=m^2 D_{B,|m|c}(h)$ by reversing labels for negative $m$.
Thus doubling the slope already gives strict improvement at $c=3$.

## 2. Where cuts can go

Work first with the plus sign. Put $b=b_n$, $F_n$ for the empirical
CDF and $Y_n(t)=\sqrt n(F_n(t)-t)$. Use the right-continuous CDF and
bins open on the left except that the first bin includes 0.
Work on samples in $(0,1)$. The other endpoint convention gives the same
free infimum by approximation and agrees almost surely on fixed grids.
The free infimum is measurable by restriction to rational cuts and
one-sided approximation. The empirical process theorem, the CDF
transform and $\sqrt n b\to0$ give $Y_n\Rightarrow B$. Use an almost
sure representation in the Skorokhod space, with uniform convergence
since the limit is continuous.

Write the fitted histogram as $1+bw$. Its loss divided by $b^2$ is
$\|w-h\|_2^2$. We may restrict to partitions doing at least as well
as the one-bin fit, so $\|w\|_2\le2\|h\|_2$. At every knot $t$,
$$
 |Y_n(t)|=\sqrt n b\left|\int_0^t w\right|
 \le 2\sqrt n b\,\|h\|_2 .
$$
Thus every compact subinterval of an excursion eventually contains
no knot of any such partition. On each of finitely many disjoint
excursion cores the cost is at least the error of the mean there.
Exhausting the excursions proves the pathwise lower bound $D_B(h)$
on the limit inferior, even if a free optimum does not exist.

Almost surely, in every neighborhood of every interior bridge zero
there is a positive point followed by a negative point. Indeed no
closed rational subinterval of $(0,1)$ has minimum or maximum exactly
zero, by the continuous starting density and absolute continuity with
respect to Brownian motion there. There are no isolated zeros, by
immediate returns after the first hit following any rational time.
Choose disjoint smaller intervals around two zeros and use both signs
in each. The endpoints 0 and 1 need no approximation.

As a consequence, for any finite list of distinct interior zeros and
any prescribed bounded cumulative levels $a_{n,j}$, we can choose
ordered grid knots $t_{n,j}$ tending to these zeros with
$$
 |F_n(t_{n,j})-t_{n,j}-b a_{n,j}|\le 1/G                       \tag{2}
$$
whenever $G\to\infty$. Indeed the two signs persist at nearby grid
points relative to $\sqrt n b a_{n,j}$, and each downward step of
$F_n(t)-t$ has size at most $1/G$. After a value above target take the
first grid value at or below target in each neighborhood and shrink the neighborhoods by a diagonal choice.
For free cuts use an auxiliary grid with $bG\to\infty$. No rate in
the empirical process coupling is needed.

For a finite partition with endpoints in $Z$ take $a_{n,j}=\int_0^{t_j}h$
at its limiting endpoints. By (2) each fitted $w$ tends on its bin to
the corresponding average of $h$ when $bG\to\infty$. Take the endpoints
of finitely many excursions of largest length. The omitted length tends
to zero since the zero set has Lebesgue measure zero almost surely by
Fubini. The remaining approximation cost there is bounded by that length
times $\|h\|_\infty^2$. This proves the upper bound. Bounded convergence
gives the means, and changing $h$ to $-h$ leaves the limit unchanged.

## 3. What the data can tell us

Write $P_\pm$ for the two sample laws. Both converge in total variation
to the uniform product law in the sense that the distances tend to zero.
Indeed the chi-squared divergence from that law is
$(1+b^2\|h\|_2^2)^n-1=o(1)$. Integrate the identity
$$
 \tfrac12\sum_{\sigma=\pm}\|\widehat f-1-\sigma b h\|_2^2
 =\|\widehat f-1\|_2^2+b^2\|h\|_2^2
$$
against the common part of $P_+,P_-$, of mass $1-o(1)$, tensored
with the independent seed law for a randomized estimator. The maximum
risk is at least $(1-o(1))b^2\|h\|_2^2$, while the constant estimate
1 has risk exactly $b^2\|h\|_2^2$ on either alternative. Divide the lower bound by
the larger oracle risk and the upper bound by the smaller. Their common
positive limiting coefficient proved below gives (1).
The same argument works for any grid with a common positive limiting
risk coefficient. The absolute risk gap tends to zero.

## 4. Sharp factors from the bridge

Write $F(t)=\int_0^t h$, and let
$A(h)=\|h\|_2^2-D(h)$ be the expected squared norm of the projection
onto functions constant on each excursion. By [bridge reflection](brownian-constant.md),
for $0<s<t<1$,
$$
 \Pr(Z\cap[s,t]=\varnothing)
 =\frac2\pi\arcsin\sqrt{\frac{s(1-t)}{t(1-s)}} .
$$
This is the expected count of excursions covering $[s,t]$. Taking
the negative mixed derivative (or differencing on rectangles off
the diagonal) gives their endpoint intensity
$$
 \frac{ds\,dt}{2\pi\sqrt{s(1-t)}(t-s)^{3/2}}.
$$
There is no excursion starting at 0 or ending at 1 by immediate
returns and time reversal. For a straight line $h(t)=t-1/2$, the error
on an excursion of length $l$ is $l^3/12$. The intensity integrated
at fixed $l$ is $dl/(2l^{3/2})$, hence $D(h)=1/60$. Since
$\|h\|_2^2=1/12$ this proves the factor 5.

For a general shape the intensity gives
$$
 A(h)=\frac1{2\pi}\int_{0<s<t<1}
 \frac{(F(t)-F(s))^2}{\sqrt{s(1-t)}(t-s)^{5/2}}\,ds\,dt .
$$
Put $t=t(x)=e^x/(1+e^x)$, $a(x)=\sqrt{t(x)(1-t(x))}=1/(2\cosh(x/2))$,
and $u(x)=F(t(x))/a(x)$. On the real line use the inner product
$\langle u,v\rangle_E=\int(u'v'+uv/4)$. Since $t'=a^2$,
$$
 \|h\|_2^2=\int (u'+(a'/a)u)^2=\|u\|_E^2 .
$$
Indeed $(a'/a)^2-(a'/a)'=1/4$ and $u=O(a)$ at both ends.
Also $u'\in L^2$ by the first identity.

**Translation formula.** Write $\tau_d u(x)=u(x+d)$,
$C_u(d)=\int u\,\tau_d u$ and $W(d)=e^{-d}/\sqrt{1-e^{-d}}$. Then
$$
 A(h)=\frac4{3\pi}\int_0^\infty W(d)\langle u,\tau_d u\rangle_E\,dd .
                                                               \tag{3}
$$
To verify it, set $s=t(x)$ and $t=t(x+d)$ in the double integral.
The common coefficient of the cross product after factoring out
$-2u(x)u(x+d)$ is $e^{-d}(1-e^{-d})^{-5/2}/(2\pi)$.
For the two squares the additional factors are $a(x)/a(x+d)$ and
its reciprocal. Translate the second square back to $x$. The two
factors now sum to $2\cosh(d/2)$. Integrating first in $x$ gives
$$
 A(h)=\frac1\pi\int_0^\infty
 \frac{e^{-d}}{(1-e^{-d})^{5/2}}
 \left[\cosh(d/2)\|u\|_2^2-C_u(d)\right]\,dd .
$$
Keep the bracket together at zero. It is $O(d^2)$ with derivative
$O(d)$, since $C_u''=-C_{u'}$ by weak differentiation and translation
continuity in $L^2$. Use
$e^{-d}(1-e^{-d})^{-5/2}=\tfrac43(W''-W/4)$ and integrate twice by
parts. The boundary terms vanish since $W=O(d^{-1/2})$ and
$W'=O(d^{-3/2})$ at zero and both decay as $O(e^{-d})$ at infinity.
The hyperbolic cosine cancels, proving (3).

Since $\int_0^\infty W=2$, (3) implies
$$
 \frac8{3\pi}\|h\|_2^2-A(h)
 =\frac2{3\pi}\int_0^\infty W(d)\|u-\tau_d u\|_E^2\,dd>0 .
$$
A nonzero $L^2$ function cannot be periodic. In particular $D(h)>0$.

For sharpness take the smooth strictly decreasing directions
$h_\delta=F_\delta'$ where
$F_\delta(t)=\sqrt{t(1-t)+\delta}-\sqrt\delta$ and $\delta\downarrow0$.
Then $u_\delta=a/(\sqrt{a^2+\delta}+\sqrt\delta)$ tends to 1 locally,
so $\|u_\delta\|_2\to\infty$. Its derivative has bounded squared
integral, since
$|u_\delta'|\le\frac12\min(\sqrt\delta/a,a/\sqrt\delta)$ and
$a\asymp e^{-|x|/2}$. For each fixed $d$,
$\|u_\delta-\tau_d u_\delta\|_E^2\le(4+d^2/4)\|u_\delta'\|_2^2$.
The deficit divided by $\|h_\delta\|_2^2$ therefore tends to zero.
One may reverse the signs for increasing trends.

**The other extreme under monotonicity.** Take $h$ decreasing and
$\mu=-dh\ge0$ its Stieltjes measure. Then
$F(t)=\int(\min(t,r)-tr)\,\mu(dr)$ by centering. Write $y=\log(r/(1-r))$.
In the new coordinates
$$
 u(x)=\int e^{-|x-y|/2}\,\rho(dy),
$$
where $\rho$ is the image of $\sqrt{r(1-r)}\,\mu(dr)$. The kernel
$K(x)=e^{-|x|/2}$ satisfies $-K''+K/4=\delta_0$. Thus
$$
 \langle u,\tau_d u\rangle_E
 =\iint K(y-z+d)\,\rho(dy)\rho(dz)
 \ge e^{-d/2}\|u\|_E^2 .
$$
Integration in (3) gives $A(h)\ge(2/3)\|h\|_2^2$ since
$\int W(d)e^{-d/2}\,dd=\pi/2$ over the positive half-line.
For $d>0$ the kernel inequality is strict on $y<z$, a set of positive
product measure unless the nonzero measure is a point mass. Hence the
bound is strict for continuous directions. To approach equality within
the smooth class take $-h'$ to be normalized Gaussian bumps concentrating
at a fixed interior $r$ and center $h$. By weak convergence and continuity
of the bounded kernel, the double integral tends to $r(1-r)e^{-d/2}$,
including at $d=0$ for the norm. It is bounded by $1/4$ since
$\rho(\mathbb R)\le1/2$. Dominated convergence in (3) proves sharpness.
This proves both sharp bounds in Theorem 2.

## 5. The aligned grid limit

Suppose $n\mid G$, $c_n=bG\to c\in(0,\infty)$. For a finite partition
$\mathcal P$ with all cuts in $Z$, put integer labels $k_I$ on the
intervals, with sum zero. Set
$$
 D_{B,c}(h)=\inf_{\mathcal P,k}
 \sum_{I\in\mathcal P}\int_I
 \left(\frac{k_I}{c|I|}-h\right)^2,\qquad D_c(h)=\mathbb E D_{B,c}(h).
                                                               \tag{4}
$$
This is measurable. For example the first zero at or after each rational
time, the last one at or before it and the two endpoints give a countable
measurable dense subset of $Z$. Use continuity for fixed distinct cuts.
Changing the sign of $h$ just negates the labels.

On the actual grid each bin satisfies $\int_I w=k_I/c_n$ because
$G(F_n(t)-t)$ is integer at every grid point. For a fit at least as
good as one bin,
$$
 \sum |k_I|\le 2c_n\|h\|_2,\qquad
 |I|\ge (4c_n^2\|h\|_2^2)^{-1}\quad\text{if } k_I\ne0 .
$$
Merge adjacent zero-label bins. Along a subsequence realizing the
limit inferior we may pass to fixed labels and converging endpoints
by these bounds. Every limiting endpoint is a bridge zero by Section 2.
Collapsed zero-label bins contribute vanishing loss. The remaining
partition is admissible in (4), giving the lower bound.

Conversely at the $j$th interior cut of any competitor in (4) prescribe
$a_{n,j}=\sum_{i\le j} k_i/c_n$ in (2), numbering bins from one.
The downward steps have size at most one in integer units, so the first
value at or below target after a value above hits the prescribed integer
**exactly**. Thus the costs
converge to the competitor's cost. This proves convergence in law to
(4) and in mean by the one-bin bound. For $c=0$ the label bound forces
the uniform fit eventually, so $D_0(h)=\|h\|_2^2$. At infinity use
Theorem 1. Also $D_c(h)\to D(h)$ as $c\to\infty$ by rounding the
cumulative integrals on any fixed finite zero partition and using
the lower bound $D_{B,c}\ge D_B$. Section 3 now applies throughout.

**General threshold.** Define
$$
 c_*(h)=\inf_{I,J}
 \frac{|I|^{-1}+|J|^{-1}}{2|\bar h_I-\bar h_J|},
$$
over disjoint intervals of positive length with unequal means, allowing
shared endpoints. Then $D_c(h)<\|h\|_2^2$ exactly for $c>c_*(h)$.
Indeed the gain of a bin with label $k$ is
$2k\bar h_I/c-k^2/(c^2|I|)$. Bound $k^2$ below by $|k|$ and pair
each positive unit with a negative unit. A positive total requires a
profitable pair. Conversely take such a pair with labels $+1,-1$
and fill the rest with zero labels. With positive probability its
distinct interior ends can all be approximated by bridge zeros closely
enough to preserve strict gain. To see this, take disjoint neighborhoods
and prescribe opposite signs at two times in each, an event of positive
probability by nonsingularity of the finite-dimensional Gaussian law.
The no-gain inequality holds pathwise at finite sample size as well
when $c_n\le c_*(h)$. The converse concerns the limit only.

## 6. A fractional power at the first improvement

For $h(t)=t-1/2$, two intervals of total length $s$ have mean contrast
at most $1-s/2$, and their reciprocal lengths sum to at least $4/s$.
Thus $c_*=4$, attained by the two halves. For $c>4$ define
$$
 a=\sqrt{1-4/c},\qquad D=\min_{x\in Z}|2x-1|,\qquad
 M=\left[\frac1c-\frac4{c^2(1-D^2)}\right]_+ .
$$
The best single split with labels $-1,+1$ or no split has gain $M$.
Conversely, even allowing larger integer labels, a profitable bin with
positive label starting at $x$ requires $cx(1-x)>1$ since its mean is at most $x/2$ and its
length at most $1-x$. A negative label gives the same condition at its
right endpoint. Consequently, writing $V=1/12-D_{B,c}(h)$,
$$
 \Pr(V>0)=\Pr(D<a)=\frac4\pi\arctan\sqrt a .
$$
The last equality uses bridge reflection on the interval with ends
$(1\pm a)/2$.

For $4<c\le8$ every profitable bin has unit label in absolute value,
since $cx(1-x)\le2$. There is at most one profitable bin of each
sign. Each such bin needs $|\int_I h|>1/(2c)\ge1/16$, while each
sign of $h$ has total mass $1/8$. Discard all nonpositive gains for
an upper bound. Extending a negative bin to 0 increases its gain to
$$
 (1-x)\left(\frac1c-\frac1{c^2 x(1-x)}\right)
$$
where $x$ is its right end. This is at most $(1+a)M/2$. The other
sign has the same bound by reflection. Thus $M\le V\le(1+a)M$.

In fact, for $4<c\le8$, put $g(x)=(1-x)/c-1/(c^2 x)$. Then
$$
 V=\sup\big(\{0\}\cup\{g(x)+g(1-y):x,y\in Z,\ 0<x\le y<1\}\big).
$$
Two profitable bins must be ordered negative then positive by their
means. Extend both to their outer boundaries and give any gap label
zero. A sole profitable bin extends to one boundary and its complementary
bin with opposite unit label is profitable too, since both gains have
the sign of $cx(1-x)-1$ at the shared end $x$. This dominates the original
gain in each case, and every displayed pair is feasible.

**Exact mean throughout this range.** The order constraint can be
dropped when maximizing the two gains separately. Extend $g_+$ by
zero at the endpoints. If one maximum is positive so is the other,
by the shared-end sign test. Suppose in this case maximizers $x,y$ of
$g_+(x)$ and $g_+(1-y)$ on $Z$ have $x>y$. Comparing each with its
value at the other zero gives
$$
 xy\le1/c,\qquad (1-x)(1-y)\le1/c ,
$$
since $g(x)-g(y)=(x-y)(1/(cxy)-1)/c$. Multiplication contradicts
$x(1-x),y(1-y)>1/c$. Thus
$V=\max_{x\in Z} g_+(x)+\max_{y\in Z} g_+(1-y)$.

The two terms have identical laws by time reversal. For
$0\le s<s_*=(1-2/\sqrt c)/c$, the superlevel set $g>s$ is the interval
with ends $x_\pm=(1-cs\pm\sqrt{(1-cs)^2-4/c})/2$. Integrate the
probability that the bridge hits zero there, using §4, to obtain
$$
 \boxed{\displaystyle \frac1{12}-D_c(h)=
 \frac4\pi\int_0^{s_*}
 \arccos\sqrt{\frac{x_-(1-x_+)}{x_+(1-x_-)}}\,ds
 \qquad (4<c\le8).}
$$
For example at $c=8$ the ratio is approximately $2.880073$.
No independence between the two maxima is required.

**Leading term at onset.** From the distribution of $D$,
$$
 \mathbb E M=\frac{2}{\pi c}\int_0^a
 \frac{a^2-d^2}{(1-d^2)(1+d)\sqrt d}\,dd
 \sim\frac4{5\pi}a^{5/2}.
$$
It follows that
$$
 \boxed{\displaystyle
 \frac1{12}-D_c(t\mapsto t-1/2)
 \sim\frac{(c-4)^{5/4}}{5\pi\sqrt2}\quad(c\downarrow4).}
$$
This expansion takes the sample limit at fixed $c$ first. The
probability above concerns the limiting gain. No rate for a moving
critical window or finite-$c$ formula for unaligned grids is claimed.
