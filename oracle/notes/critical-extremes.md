# The price of inserting one bin at a movable cut

Research draft. The calculation below gives a local theorem for the empirical
problem, with a proof on paper. Its use as a prediction for the full
partition requires a separate [global block argument](critical-global.md).
The two exterior endpoints here are deterministic.

## Result

Use the weighted score below with fixed fitting power
$\alpha\ge 0$. Let $x_0$ be a fixed interior point where the density is
locally $C^{1,\eta}$, $f_0=f(x_0)>0$ and $f'_0\ne0$. Put
$$
 L=\Lambda=2\log(n^{-1/3}/w)\to\infty,\qquad
 \ell=(6f_0L/(n(f'_0)^2))^{1/3},\qquad q=w/\ell .
$$
Assume $nw/(\log n)^3\to\infty$, as for any fixed polynomial width
$K n^{-\beta}$ with $1/3<\beta<1$. Use coordinates $x=x_0+\ell t$ on
$[-1,1]$. Compare the following two families on this block.

* Two bins separated at any $t\in A=[-1/2,1/2]$.
* Three bins separated at any $a,b\in A$ with $b-a\ge q$.

Let $S_j$ be the supremum for $j$ bins of the sum over physical bins $I$ of
$$
 n|I|\phi_\alpha(g_I)-\lambda g_I^\alpha(1-N_I/n),
 \qquad g_I=N_I/(n|I|),\qquad \phi_\alpha''(z)=2z^{\alpha-1}.
$$
Use full-sample counts from $n$ iid observations and one consistent half-open
convention. No conditioning on the block count is required.

**Local insertion theorem.** For deterministic $0\le\lambda=O(L)$,
$$
 \boxed{\displaystyle
 (S_3-S_2)/f_0^\alpha=L+\tfrac53\log L-\lambda+O_P(1).}
 \tag{1}
$$
The remainder is tight. Hence a diverging additive margin on either side
decides this comparison with probability tending to one. The same centring
holds if the middle bin is restricted to $[w,2w]$ in physical units.
The theorem gives neither a limiting distribution nor an expected risk.

Here is the arithmetic behind $5/3$. A continuous scan over both endpoints
in a window of length $H$ has squared maximum
$2\log(H/w)+3\log\log(H/w)+O_P(1)$. The useful window around the
optimised cut has scale $H=\ell/L$, so $2\log(H/w)=L-\frac43\log L+O(1)$.
Scanning the entire block without paying for cut displacement gives
$11/3$ instead. A purely quadratic displacement cost would suggest
$H=\ell/\sqrt L$ and $8/3$. The rough fluctuation of the long-bin score
changes the answer. We prove the window calculation with the **same noise**
driving the long and short bins.

## 1. Continuous scan estimates

Write $Z(a,b)=(W(b)-W(a))/\sqrt{b-a}$ for Brownian motion. In a deterministic
window of length $H\ge q$, for $u\ge 2$,
$$
 \Pr\{\sup_{b-a\ge q}|Z(a,b)|>u\}
 \le C(H/q)u^3 e^{-u^2/2}.                                      \tag{2}
$$
Both endpoints must lie in the window. For $H\ge 6q$,
$$
 \Pr\{\sup_{q\le b-a\le 2q}Z(a,b)\le u\}
 \le \exp\{-c(H/q)u^3 e^{-u^2/2}\}.                           \tag{3}
$$

*Proof.* Scale the minimum length to 1. In a block of length 3 consider
lengths in $[1,2]$. Cover the endpoint pairs by $O(u^4)$ squares of side
$u^{-2}$. Within one square the common core has length $r\ge 1-2/u^2$.
Its increment divided by $\sqrt r$ is a standard normal $G$ independent
of the two strips outside. An exceedance requires $G+V/u>u$, where $V$
is bounded by a constant times the sum of two independent unit-time
absolute Brownian suprema, using Brownian scaling. By reflection $V$ has
a sub-Gaussian tail. On $V\le u^2/2$, Mills' bounds give
$\bar\Phi(u-V/u)\le C e^V\bar\Phi(u)$. The complementary probability
is $O(\bar\Phi(u))$ too. Summing and using symmetry proves the block
upper bound. Cover each dyadic length band $[r,2r]$ by blocks of length
$3r$ with starting points spaced $r$ apart, extending the motion if needed.
Summing $O(H/r)$ over the bands proves (2).

For the lower bound place an endpoint lattice of spacing $B/u^2$ in
$[0,1/4]\times[3/2,7/4]$. For two distinct lattice points let $d$ be
their endpoint $\ell^1$ distance. The correlation $\rho$ satisfies
$1-\rho\ge d/4$ by the squared distance of the normalised interval
indicators on their symmetric difference. A double exceedance implies
that the standardised sum exceeds $u\sqrt{2/(1+\rho)}$, giving probability
at most $C\bar\Phi(u)e^{-u^2d/16}$. Per point there are at most $4j$
neighbours at distance $jB/u^2$. Choose $B$ large so the sum of pair
bounds per point is at most $\bar\Phi(u)/2$. Bonferroni gives a block
probability at least $c u^4\bar\Phi(u)$, decreasing $c$ for bounded $u$.
Independent disjoint blocks prove (3). This also proves the deterministic
window formula above as $H/q\to\infty$.

## 2. Which cells are close to the best cut?

Let
$$
 V(t)=\sigma\sqrt L W(t)-3Lt^2,\qquad D(t)=\max_A V-V(t)
$$
for a fixed nonzero $\sigma$. Here and below an arbitrary additive constant
in $W$ is immaterial. For a second Brownian motion $U$ independent of $W$,
write $Z_U$ for its standardised increments. Put
$B_L=L+\frac53\log L$ and $\delta=L^{-8}$. We claim
$$
 \sup_{a,b\in A,\ q\le b-a\le\delta}
       \{Z_U(a,b)^2-D(a)\}=B_L+O_P(1).                         \tag{4}
$$
The lower bound only needs lengths in $[q,2q]$.

With $z=L^{1/3}t$, the potential, modulo constants, has law
$L^{1/3}(\sigma W_*(z)-3z^2)$ for two-sided Brownian motion $W_*$.
For any desired error probability we can choose a fixed $R>0$ so that
outside $[-R,R]$ in $z$ the drop is at least $L^{1/3}$ except on that
error event. This follows from $W_*(z)/z^2\to0$ almost surely at both
ends and comparison with $z=0$. By (2) the entire scan has squared
maximum at most $B_L+O_P(\log L)$, so these starts are negligible.
On the compact interval use the drop from the compact maximum. This
equals the original drop there on the localisation event.

On this fixed compact interval it suffices to prove tightness with the
parabola deleted. Indeed adding the drift $-3z^2/\sigma$ to $W_*$ changes
event probabilities $p$ to at most
$\exp(\frac12\int_{-R}^R (6z/\sigma)^2 dz)\sqrt p$. On finite grids
containing zero this follows by Cauchy–Schwarz applied to the Gaussian
increment likelihood ratio and the integral bound on squared drift
increments divided by mesh lengths. The bound extends to path events by
approximation on nested dense grids, and includes the independent scan.

Divide the compact interval into $m=\lceil 2R L^{2/3}\rceil$ equal cells
of length $r$ in $z$, so each has length comparable to $1/L$ in $t$.
For the driftless potential let $d_i$ be its minimum drop on cell
$i=0,\ldots,m-1$ and $O_i$ the oscillation of $W_*$ there divided by
$\sqrt r$. Then
$$
 \mathbb E\#\{i:d_i\le x\}\le C(1+x)^2\quad(x\ge0),
 \qquad O_{i_*}=O_P(1)
 \tag{5}
$$
where $i_*$ contains the maximiser. To see this, condition on the increments
within a cell. The two stretches outside, measured relative to the two
cell endpoints and running outwards, are independent Brownian motions
(up to sign). For $d_i\le x$ each must have maximum at most
$\sqrt r(O_i+Cx)$ since $L^{1/3}\sqrt r\asymp1$. Reflection bounds the
conditional probability by
$$
 C(1+O_i+x)^2/\sqrt{(i+1)(m-i)}.
$$
The reciprocal square-root weights sum to a bounded constant. Each $O_i$
has the unit Brownian oscillation law, with finite second moment.
Summing gives the first bound. Taking $x=0$ and inserting
$1_{O_i>K}$ before averaging gives the second as $K\to\infty$.

For starts in cell $i$ extend it by $\delta$ on the right and use (2)
conditionally with $u^2=B_L+y+d_i$, $y\ge0$. Since
$$
 (Lq)^{-1}B_L^{3/2}e^{-B_L/2}\asymp1,
$$
the bound is $C\exp(-(y+d_i)/4)$. Its sum has expectation $O(e^{-y/4})$
by (5). Conversely the whole winning cell costs only $O_P(1)$ in drop,
and lies inside $A$ for large $L$. Conditional on the cell, (3) at
$u^2=B_L-y$ bounds the miss probability by $\exp(-c e^{y/2})$ for fixed
$y\ge0$ and all sufficiently large $L$. This proves (4) after drift
transfer and localisation.

## 3. Removing independence

Equation (4) still holds with $U=W$. Interpolate $W$ linearly on a regular
grid of spacing $p\asymp L^{-4}$ on $A$, writing $W=P+E$. The bridges $E$
are independent of the grid increments. Let $P'$ be an independent copy
of $P$. Then $U'=P'+E$ has Brownian increments independent of $P$.
Reflection and a union bound give
$$
 \|E\|_\infty=O_P(\sqrt{p\log L}),\qquad
 \operatorname{Lip}(P)+\operatorname{Lip}(P')
    =O_P(\sqrt{(\log L)/p}).
$$
Replacing $W$ by $P$ in the potential changes the drop uniformly by
$o_P(1)$. Replacing $W$ by $U'$ in the scan changes the standardised
increments by $O_P(\sqrt{\delta\log L/p})$, even across grid points.
Their squares change by $o_P(1)$ since (2) bounds both maxima in absolute
value by $O_P(\sqrt L)$. The pair $(P,U')$ now has the same increment
law as $(P,U)$ in the independent experiment, where the interpolation
error in the potential is again negligible. This proves the assertion.

## 4. Two versus three Gaussian bins

On $[-1,1]$ take Brownian increments and define
$$
 Y(t)=\sqrt{6L}\,t^2/2+W(t),\qquad J(a,b)=(Y(b)-Y(a))^2/(b-a).
$$
Write $G(t)=J(-1,t)+J(t,1)$ and
$B(t)=W(t)-W(-1)-(t+1)(W(1)-W(-1))/2$. Expanding gives
$$
 G(t)=3L(1-t^2)-2\sqrt{6L}B(t)+O_P(1)
$$
uniformly on $A$. The remainder consists of two squared standardised
increments of long intervals. The bridge increments on $A$ have density
relative to Brownian increments bounded by $\sqrt2$. Indeed conditioning
the total increment over length 2 to be zero weights the middle by the
Gaussian density of the remaining length 1 divided by the length-2
density at zero. Thus (4) with shared noise and $\sigma=-2\sqrt6$
transfers to bridge increments for both the potential and the scan.
For lengths at most $\delta$, replacing the bridge scan by the motion
scan changes the standardised increments by $O_P(\sqrt\delta)$.

For $q\le b-a\le\delta$ we have uniformly
$$
 J(-1,a)+J(a,b)+J(b,1)=G(a)+Z_W(a,b)^2+o_P(1).
$$
The signal in the short standardised increment is $O(\sqrt{L\delta})$.
Moving the right long endpoint changes its numerator increment by
$O_P(\sqrt{L\delta})$ by (2), and its denominator by at most $\delta$.
Hence (4) gives the difference of optima $B_L+O_P(1)$.

For $b-a\ge\delta$, (2) gives noise increments after standardisation
of order $O_P(\sqrt{\log L})$ uniformly, so all terms involving noise
are $o_P(L)$. The deterministic score for lengths $r_j$ equals
$6L(2/3-\sum_j r_j^3/12)$ by integrating the variance of a linear signal.
Since $\sum_{j=1}^3 r_j^3\ge 8/9$, the deterministic gain over $G(0)$
with noise deleted is at most $5L/9$. Thus these alternatives cannot
affect the tight centring.

## 5. Empirical transfer

Use the classical uniform empirical CDF coupling of Komlós, Major and
Tusnády as in [the recursive phase notes](recursive-phase.md). For every
physical interval $I$ in the block, writing $p_I=\int_I f$,
$$
 (N_I-np_I)/\sqrt n=\int_I\sqrt f\,dW_x-p_I Z_0
                 +O_P(\log n/\sqrt n)
$$
uniformly, with $Z_0=\int_0^1\sqrt f\,dW_x$ standard normal. This is the
Brownian bridge representation in the probability coordinate. We can
extend the coupling to include the motion by adding the independent
normal endpoint and representing the time-changed motion as white noise
with weight $\sqrt f$.

For $I$ corresponding to $[a,b]$ of length at least $q$, divide by
$\sqrt{f_0|I|}$ and add the deterministic trend. After multiplying by
$\operatorname{sign}(f'_0)$, the resulting
$\sqrt{n|I|/f_0}(g_I-f_0)$ equals the standardised increment of $Y$
from Section 4, with uniform error
$$
 O_P\left(\frac{\log n}{\sqrt{nw}}+\sqrt\ell+
       \ell\sqrt L+\sqrt L\,\ell^\eta\right)=o_P(L^{-1/2}).
$$
Indeed the bridge correction costs $O_P(\sqrt\ell)$. The integrand
$\sqrt{f/f_0}-1$ is $O(\ell)$ on the block. Its stochastic integral
has Brownian time change of speed at most $C\ell^2$. For physical
lengths in $[r,2r]$ cover by $O(\ell/r)$ blocks of length $3r$ and
apply reflection within each, giving tails $C e^{-c u^2}$ per block
at level $u\ell\sqrt r$. Summing dyadically uses $O(1/q)$ blocks in
total and gives the third error term. The last term comes from the
Taylor remainder of $f$. Here $L=O(\log n)$ and $\log(1/q)\sim L/2$.

By (2) the standardised increments are uniformly $O_P(\sqrt L)$.
Consequently $\sup |g_I-f_0|=O_P(\sqrt{L/(nw)})=o_P(1/L)$.
Subtract the affine Taylor terms of $\phi_\alpha$ at $f_0$, which sum
to the same quantity in every partition. After division by $f_0^\alpha$
the quadratic term is exactly $n|I|(g_I-f_0)^2/f_0$, equal to $J(a,b)$
up to uniform $o_P(1)$. The cubic remainder is $o_P(1)$ by the last
height bound. The penalty per bin in the same units is
$\lambda+o_P(1)$ since $N_I/n=O_P(\ell)$ uniformly. There are at most
three terms, so taking suprema proves (1).

## From one insertion to the global problem

The [global proof draft](critical-global.md) derives the same coefficient
$5/3$ for the **global** transition with
continuous endpoints and these sufficiently populated widths. It is
independent of the fixed power and polynomial exponent in $L$ units.
A fixed multiplier of $w$ shifts $L$ by a constant, which matters on
the tight scale. A grid with pitch comparable to $w$ changes the scan
calculation. For example disjoint fixed-width trials in the same
deterministic window $\ell/L$ give $L-\frac73\log L+O_P(1)$ by Mills'
bounds.

For a whole histogram the exterior endpoints are selected from the data.
A pointwise bound for each deterministic pair does not control the
selected pair. Neighbouring cuts might move together, and several adjacent
short bins have to be priced jointly. A global result would need to
control the aggregate improvement over a jointly optimised long partition,
then convert the number and heights of short bins to risk with tail
control for expectations. Even an $O_P(1)$ local comparison leaves the
finite-offset mixture unresolved. The empirical approximation above also
uses more than $nw/\log n\to\infty$. No conclusion for the entire
fast-width range, or for the full subcritical expected risk, follows
from (1) alone.
