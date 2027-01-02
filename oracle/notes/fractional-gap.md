# A shorter secant for the homogeneous gap

See [the paired sweep](gap-sweep.md) for the subsequent 60-triangle experiment.

Research draft. The finite comparisons below suggest a stronger test in the
hard cells of [the homogeneous reduction](homogeneous-gap.md). The pilot
estimates expectations at one point. Strictness on the full domain is open.
The [one-cell linear program](#a-limitation-of-one-cell-linear-programs)
below gives deterministic upper bounds and a limit on their accuracy
when using a small number of profiles.

## Keep some of the noise

Use the notation of §2 of the reduction, with floor one, $t=\delta^{3/2}$,
$s=\lambda/t$ and $F=N/t-tB-2X-sm$. For $0<q\le1$ set

$$
G_q=F-q(N/t+tB)=(1-q)N/t-(1+q)tB-2X-sm.
$$

On any finite horizon, the loss divided by $t$ of an $F$-maximiser is at
least $(\max F-\max G_q)/q$. This follows by testing that maximiser in
$G_q$. Since $q\mapsto\max G_q$ is convex, this exact bound increases
weakly as $q$ decreases towards zero. Finite approximation errors also
get divided by $q$, so the best numerical test may use an intermediate
tilt. The old bound is $q=1$.

## How to keep the cell-minimum upper comparison

Take $h=1/64$, $l=jh\ge1$ and $k=(1-q)/t>0$. After uniform phase
rounding, first keep the original Brownian endpoint values $u,v$.
Jensen gives the correct upper direction for the new term
$k(u-v)^2/l$, since rounded lengths are unbiased and stay positive.
The cubic correction is $(1+q)th^2/12$ per unit length. The trapezoid
part works as before.

The endpoint-dependent term is $H(u,v)=k(u-v)^2/l-l(u+v)$. Write
$m_i,m_{i+j}$ for the cell minima. If $u\ge v$, decreasing $v$ to
$m_{i+j}$ can only increase $H$. Decreasing $u$ to $m_i$ may cost
something. Put $d=u-m_i$ and $R=u-m_{i+j}$. The decrease is

$$
\frac{k}{l}\left[2d\left(R-\frac{l^2}{2k}\right)-d^2\right]
\le \frac{k}{l}\left(R-\frac{l^2}{2k}\right)_+^2 .
$$

The reverse order is symmetric. Thus one may use the same two minima
on every edge plus an error bounded by the right side with $R$ replaced
by the largest absolute difference between values in the two cells.
This works even for cuts selected after observing the path.

For one orientation the largest difference has the law of the sum of
two independent half normals of scale $\sqrt h$ and an independent
normal of variance $l-h$. Split at the inner ends of the cells and
apply reflection to the two outer pieces. Taking the four sign choices
and the two orientations gives $P(R>z)\le8\bar\Phi(z/\sqrt{l+h})$.
The independent mesh phase allows this unconditional bound even though
the edges chosen are random, by summing over **all** possible lattice
edges. There are asymptotically $1/h$ starts per unit length per offset.

With $x_l=l^2/(2k\sqrt{l+h})$, the expected correction per unit length
is therefore bounded by

$$
D\le\frac{16k}{h}\sum_{j\ge 1/h}
 \frac{l+h}{l}\frac{\varphi(x_l)}{x_l^3}
\le\frac{16k(1+h)}h\frac{\varphi(x_1)}
 {x_1^3(1-\exp(-3h x_1^2/2))}.
$$

Here $E(Z-x)_+^2\le 2\varphi(x)/x^3$ for a standard normal, by
integrating $u^2\varphi(x+u)$ over $u>0$. Also $x_l^2\ge l^3 x_1^2$
and $l^3\ge1+3(l-1)$. For $q=1$ take $D=0$.

For $(1+q)t\ge2$ the old long-edge truncation still applies.
Splitting increases the lattice squared-noise sum by Cauchy–Schwarz
and the cubic saving is at least the old one at slope one. Keep the
same sliding-window weights, adding $k(m_{i+j}-m_i)^2/l$ and replacing
$t/6$ by $(1+q)t/12$ in the cubic coefficient. In the notation of §3
the lower test on the original risk scale becomes

$$
\frac{t^{1/3}}q
\left(E[A+z-U_q]-(1+q)th^2/12-D-10^{-7}\right).
$$

For the triangle argument keep a common $q$ throughout each triangle.
The true upper optimum is convex in $(t,s)$ because the coefficient
of $1/t$ is nonnegative. Use the unnormalised difference and compare
to $q r_* t^{-1/3}$, so the original tangent correction is unchanged.
Use $q=1$ for the relaxed floor case.

## Paired diagnostic

Run `OMP_NUM_THREADS=4 python3 tilt-pilot.py` in `oracle/sim/homogeneous`.
The script reuses the C++ comparator on 256 fresh paths of length 128
at $(t,\lambda)=(1.99,0.24)$. The printed values include cubic rounding
and precede both tail corrections. The last two columns compare with
the old tilt on the same paths.

| Tilt | Estimate | SE | Paired gain | Paired SE |
|---:|---:|---:|---:|---:|
| 1 | 0.85206 | 0.00417 | 0 | 0 |
| 0.85 | 0.86064 | 0.00434 | 0.00858 | 0.00030 |
| 0.80 | 0.86366 | 0.00441 | 0.01160 | 0.00042 |
| 0.75 | 0.86682 | 0.00449 | 0.01476 | 0.00055 |

At $q=0.8$ the displayed geometric bound gives $t^{1/3}D/q$ about
$6.4\times10^{-6}$. The truncation allowance adds less than
$2\times10^{-7}$. These deterministic allowances do not bound Monte Carlo
error. The estimates are pointwise and omit the triangle interpolation
cost. The next test is a paired cover at $q=0.8$ in the hard triangles,
keeping the original test available elsewhere. A proof still needs
rigorous expectation bounds or a different analytic argument.

## A limitation of one-cell linear programs

**Proposition (Paper).** At $q=1$, $\lambda=0$, one can bound the
upper lattice score in [§3 of the reduction](homogeneous-gap.md#3-a-finite-brownian-integral-sufficient-for-a-lower-bound)
using a finite family of vectors of continuation values, called
profiles below. With $J$ profiles the resulting upper certificate $U$
necessarily satisfies, for each allowed length $\ell=mh$,
$$
 U\ \ge\
 2\sqrt{2h/\pi}-t\ell^2/6+
 \frac{4\ell}{3\sqrt{2\pi h}}
 \left[\frac{(1-1/m)^2}{J}-\frac{J}{m^2}\right].                 \tag{P}
$$
Thus bounded certificates require $J$ to grow at least as fast as
$1/\sqrt h$. More precisely, for $\limsup_{h\downarrow0} U\le A$,
$A>0$, testing lengths tending to any $\ell\in[1,K]$ gives
$$
 \liminf_{h\downarrow0} J\sqrt h\ge
 \frac{4\ell}{3\sqrt{2\pi}(A+t\ell^2/6)}.
$$
Indeed, along any subsequence on which $J\sqrt h$ stays bounded,
the term $J^2/m^2$ tends to zero. This limits the certificate.
The optimal lattice score can be smaller. An independent AI agent
checked the derivation. No human has read this.

### The upper certificate

Use $1/h$ an integer at least two and lengths $1\le mh\le K$ with
$K$ fixed. In each cell take the increment $Z$ and drop $D$ from its
left value to its minimum. These pairs are iid across cells. The state
$(m,r)$ means phase $0\le r<m$ of a bin, with the following convention.
At a cut ($r=0$), $m$ is the **previous** length in cells and the new
length $n$ can be any allowed one. Inside a bin $n=m$ is forced.
Move to $(n,(r+1)\bmod n)$ and assign the transition $i\to j$ reward
$$
 R_{ij}=(n-2r-1)h Z+
 1_{\{r=0\}}\big[(m+n)hD-t(nh)^3/6\big].
$$
Indeed the trapezoid minus endpoint sum in a bin gives the displayed
weights on the increments. The two endpoint drops at a common cut
combine into $(m+n)hD$. For a path between two fixed cuts, the extra
initial length and omitted terminal drop cost $O(K E D)$ in expectation.

For a vector of scores $x$ write $x'_j=\max_{i\to j}(x_i+R_{ij})$.
Take deterministic profiles $a^k$ with probabilities $p_k$ and
$\Phi(x)=\sum_k p_k\max_i(x_i+a_i^k)$. Let the terminal label $k$
have law $p$ independently of $(Z,D)$. Couple an initial label $l$
of marginal law $p$ to $(k,Z,D)$ arbitrarily. Put
$$
 H_i=E[a^l_i\mid k,Z,D],\qquad
 U=\frac1h E\max_{i\to j}
 \left(R_{ij}+a^k_j-H_i\right).
$$
Then $E\Phi(x')\le\Phi(x)+hU$. Subtract $H_i$ inside the maximum
and bound the remaining maximum of $x_i+H_i$ by conditional Jensen.
Start with all scores zero, iterate over independent cells and use
$|\Phi(x)-\max_i x_i|\le\max_{k,i}|a_i^k|$. This bounds the limiting
upper mean score per length of complete lattice paths by $U$.
The phase rounding and long-edge errors are separate.

On a finite innovation law with fixed probabilities and coupling,
minimising $U$ over profiles is a linear program. Use a variable per
scenario $(k,Z,D)$ bounding all the displayed transition expressions
and minimise its weighted mean divided by $h$. For fixed profiles and
probabilities one may instead optimise the coupling by linear programming.
For an upper bound on the Brownian version, a discrete replacement
would have to preserve the upper direction.

### Why the number of profiles matters

Keep only the cycle with length $mh$. Write $a^k_r$ for the profile
entries on it. Couple a uniform phase $r$ to label $k$ to maximise
$E a^k_{r+1}$, with the subscript taken modulo $m$. Call the joint
masses $q_{kr}$. The optimal value is the same with the unshifted
entries, since a cyclic shift preserves uniformity. Realise this
coupling by choosing the phase given $k,Z,D$ using extra randomness
independent of $l$. Then
$$
 E a^k_{r+1}\ge E a^l_r = E H_r .
$$
Thus testing just this transition in the maximum yields
$hU\ge E R_{r,r+1}$.

For label $k$, choose phase zero independently of the cell data with
probability $q_{k0}/p_k$ (omit zero masses). When the remaining joint
mass $b_k=p_k-q_{k0}$ is positive, assign phases $1,\ldots,m-1$ in order
of **decreasing** $Z$, using probabilities $q_{kr}/b_k$.
The mean contribution from phase zero per unit length is
$2\sqrt{2h/\pi}-t\ell^2/6$.
The increment reward from the nonzero phases of label $k$, before
division by $h$, equals
$$
 2h\sqrt h\, b_k\sum_{r=1}^{m-2} I(u_r),\qquad
 u_r=\sum_{j=1}^r q_{kj}/b_k,\qquad I(u)=\varphi(\Phi_0^{-1}(u)),
$$
where $\Phi_0,\varphi$ denote the standard normal cdf and density,
$I(0)=I(1)=0$. This follows by summing the successive coefficient
differences $2h$ times the truncated first moments of $Z$.

Use $I(u)\ge4u(1-u)/\sqrt{2\pi}$. Indeed the difference vanishes at
zero and $1/2$ with derivative zero at $1/2$. Its second derivative
$-1/I(u)+8/\sqrt{2\pi}$ changes sign once from negative to positive on
$(0,1/2)$, and reflection gives the other half. The mesh of the $u_r$,
including zero and one, is at most $w=1/(mb_k)$ by uniformity of the
phase. The trapezoid sum of $u(1-u)$ is $(1-\sum_r(\Delta u_r)^3)/6$,
hence at least $(1-w^2)/6$ and at most $w\sum_r u_r(1-u_r)$.
Substitution and $\sum b_k^2\ge(1-1/m)^2/J$ give (P).

### Exact check at the central tuning

**Computer-assisted.** For $\delta=1.9$, $\lambda=0$, $q=1$,
the [area upper bound](homogeneous-gap.md#the-area-left-after-cancelling-the-noise)
for the continuum score in floor units is $1.329/\sqrt\delta<0.965$.
With $K=4$, (P) gives $U>1.48$ for $h=1/8$, $J=1$, $m=14$ and
$U>1.30$ for $h=1/64$, $J\le3$, $m=105$. We also tested two equally
weighted profiles, $h=1/8$, $K=4$, taking $l$ to be the sign of $Z$.
Even a relaxation of this linear program has optimum in
$(1.19376550,1.19376552)$. All three tests fail to improve the area
bound even before adding rounding and truncation costs.
An independent AI agent checked the arithmetic and solved the linear
program separately. No human has read this.

For the relaxation, put $S=2D+Z$ and $u=Z/S$. By Brownian reflection
the joint density of $(D,Z)$ is
$2(2D+Z)\varphi((2D+Z)/\sqrt h)/h^{3/2}$ for $D>\max(0,-Z)$.
Hence $u$ is uniform on $[-1,1]$, independent of $S$, and
$ES=2ED=2\mu$, $\mu=\sqrt{2h/\pi}$. Replace $(Z,D)$ by the conditional
mean $(2\mu\bar u,\mu(1-\bar u))$ in each quartile of $u$ with midpoint
$\bar u$. This preserves $l$ and **lowers** the objective by Jensen,
giving a lower bound on what this choice of coupling can certify.

The [rational checker](../sim/homogeneous/check-profile.py) verifies the
two numerical consequences of (P) and brackets the optimum of this relaxation.
There are eight equiprobable scenarios and 1,100 transitions per scenario.
For the lower bound, weight the inequalities by nonnegative masses
summing to $1/8$ per scenario and balancing inflow and outflow at every
labelled state. The profiles cancel. For the upper bound on the
relaxation the checker gives eight charges, constructs profiles by
iteration and verifies all 8,800 inequalities. These results leave
larger profile families and longer updates open.

### Arbitrary couplings at four meshes

**Computer-assisted.** Still at $\delta=1.9$, $\lambda=0$, $q=1$,
every two-profile certificate at $h=1/8$ satisfies $U>0.9654$,
already on the cycle $m=8$. This includes arbitrary probabilities
and couplings of the labels. An independent AI agent contributed this
argument and checked the numbers. No human has read this.

To realise the optimal phase coupling in the proof of (P), first
assign each phase $r$ independently to a label $j$ with probability
$m q_{jr}$. Given the assignment, draw $k$ with probabilities equal
to the group sizes divided by $m$. Then draw the innovation independently
and use the prescribed coupling for $l$ conditional on $(k,Z,D)$.
Select the phase uniformly in group $k$ in marginal law, letting the
choice depend on the innovation. This preserves $q_{kr}$ and the
conditional mean argument since the assignment gives no further
information about $l$ given $(k,Z,D)$.

Fix an assignment. Let $n$ be the size of the group containing phase
zero and $b=8-n$ the other size. When drawing from the first group,
give phase zero the upper $1/n$ tail of $S$ and order the other $n-1$
phases by decreasing $u$. Write $e_n$ for the expectation of $S$ times
the indicator of this tail. The second group orders its phases by
decreasing $Z$. The resulting lower bound per unit length is
$$
 n e_n+
 \frac n{24}(2\mu-e_n)\left(n-1-\frac1{n-1}\right)
 +\frac{2b\sqrt h}8\sum_{i=1}^{b-1} I(i/b) -t/6 .
$$
Omit the second term for $n=1$ and the third for $b=0$. At phase zero
the random reward is $S-hZ$ and the $Z$ contribution averages to
zero by symmetry. For the other phases in that group, conditional
on $S$, the angle means in order are $1-(2i-1)/(n-1)$ for
$1\le i\le n-1$. The coefficients of $Z$ decrease by at least $2h$
between successive phases. Summing with exactly this spacing gives
the second term since the angle means have nonnegative partial sums
and total zero. The same spacing bound with Gaussian quantiles gives
the third term.

The [checker](../sim/homogeneous/check-profile.py) verifies all eight
cases. For an upper bound $x$ on the $1-1/n$ quantile of
$S/\sqrt h\sim\chi_3$ it uses $e_n\ge\mu(x^2+2)e^{-x^2/2}$ by
integrating the density $2x^2\varphi(x)$. The total coefficient of
$e_n$ is positive. It encloses the quantiles by integrating the Taylor
lower polynomial for $e^{-v}$ through degree 39 at $v=x^2/2$, and
likewise checks upper bounds on the absolute normal quantiles.

The same argument works for $J\ge2$ and other meshes. In every group
of size $b$ missing zero, sort by angle instead of $Z$. Its contribution
is at least $2\mu(b^2-1)/(3m)$, also valid for an empty group. Sum
these estimates and use Cauchy–Schwarz on the $J-1$ sizes. The group
containing zero has cut reward $\ell S-hZ-t\ell^3/6$ at zero, giving
the following bound valid after minimising over $n=1,\ldots,m$,
with the second term again omitted for $n=1$.
$$
 n e_n+\frac{n}{3m}(2\mu-e_n)\left(n-1-\frac1{n-1}\right)
 +\frac{2\mu}{3m}\left[\frac{(m-n)^2}{J-1}-(J-1)\right]-t\ell^2/6 .
$$
The checker gives these further strict lower bounds on $U$ at the
same tuning with $K=4$. Fewer profiles are covered by allowing labels
of zero probability.

| $h$ | $J$ | $m$ | Bound |
|---:|---:|---:|---:|
| 1/16 | 2 | 20 | 1.18 |
| 1/32 | 3 | 39 | 1.01 |
| 1/64 | 4 | 81 | 0.99 |
