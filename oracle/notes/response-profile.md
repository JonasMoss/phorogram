# Optimal prices at exceptional scales

Conditional paper argument. Assume the inputs and estimates of the
[pressure comparison](response-window.md), including first-order
localisation. No curvature assumption and no exceptional set are
needed for the variational formula below. This is an asymptotic
formula involving one universal Brownian function. Evaluating that
function to the required precision remains a separate problem.

The [Lean comparisons](../lean/Penalised/FastResponseProfile.lean)
check unit-increment telescoping, subdivision, the regret from a
slope jump, the comparison after a price shift and the quadratic
bound at the predicted minimum. The limiting arguments below
remain on paper.

Condition (3) below is **Lean** for the [compact Wiener pool](response-dilation.md#the-compact-wiener-pool),
including the [left derivative at corners](../lean/Penalised/FastWienerSlope.lean).
For the empirical histogram, the [sharp price](critical-optimum.md)
is **Lean** via the [direct tests on the original fit](#from-regular-tiles-to-the-proposed-price).
No human has read these proofs.

## A deterministic scalar problem for every width sequence

Use [the optimum notation](critical-optimum.md), including $T>0$,
$b=T/3$, $A>0$, $P=L+(11/3)\log L$, $s_*=2\log(A/(2b))$.
Let $F$ be the [unit Brownian pressure](response-dilation.md).
Define for positive prices $p$
$$
 j(p)=F'_-(p^{-1/2}),\qquad
 g(s)=bs+A e^{-s/2},\qquad
 \mathcal B_L=\frac{TL}{3}(P/L)^{2/3}F(P^{-1/2}).
$$
Concavity makes $j$ nondecreasing and right continuous, with $j(p)\to0$
by the homogeneous noise lemma. Define
$$
 G_L(s)=g(s)-\frac T2\sqrt L\, j(P+s),\qquad
 I_L=[s_*-1,\sqrt L].
$$

**Theorem.** For every admissible sequence,
$$
 \boxed{L\inf_{\lambda\ge0}R_n(\lambda)=
 \mathcal B_L+\min_{s\in I_L}G_L(s)+o(1).}                                \tag{1}
$$
The minimum exists by lower semicontinuity. For any minimiser
$m_L$, prices $P+m_L+\epsilon_n$ achieve $o(1/L)$ scaled regret
for sufficiently slowly decreasing $\epsilon_n\downarrow0$.
The small positive shift matters when the minimiser lies at a
downward jump. This is an existence statement with no explicit
rate for the shift.


**Proof.** For any fixed $0<\delta\le1$, along sequences with
$s\ge s_*-2$ and $s=o(\sqrt L)$ we have
$$
 G_L(s+\delta)-C\delta-o(1)
 \le L R_n(P+s)-\mathcal B_L
 \le G_L(s-\delta)+C\delta+o(1).                                  \tag{2}
$$
Here $C$ does not depend on $\delta$ and the remainders may.
Use the two tilt bounds of [the pressure transfer](response-pressure.md)
with $a=c_0\delta$ where $c_0>0$ is sufficiently small. In (2)
of the [window calculation](response-window.md#secants-in-the-tilt)
use the actual secant slope at each spatial point. The Taylor
error there is $O(a/L)+o(1/L)$ for fixed $a$, since the only
non-smooth term uses its exact secant. The corresponding two
price arguments of $j$ are $P+s$ and
$(P+s)(1+vk/L)$, $v=\pm a$, $k=f^{\gamma-\alpha}$.
Both lie strictly between $P+s-\delta$ and $P+s+\delta$.
The secant therefore lies between $j(P+s-\delta)$ and
$j(P+s+\delta)$, even at corners.

For clarity, after multiplication by $L$, the term involving
$F$ without a secant contributes
$$
 \frac{TL}3 ((P+s)/L)^{2/3} F((P+s)^{-1/2})
 = \mathcal B_L+bs+o(1).
$$
Indeed the change in $F$ costs $O(|s|/\sqrt L)$, and
$F(P^{-1/2})=3/2+O(L^{-1/2})$. The quadratic Taylor error costs
$O(s^2/L)$. The factor on the negative slope can be replaced by
$\sqrt L/2$ before integrating against $f^\gamma/r$, since the
error is $O((|s|+\log L)/\sqrt L)$. The correction from $-1/\lambda$
cancels the variance contribution $T$ up to $o(1)$.
The short loss contributes $A e^{-s/2}+o(1)$, using the upper
mark bound for $s\to+\infty$ and the good-bin Taylor calculation
with negligible exceptional loss. Finally $g$ has bounded derivative
on $[s_*-3,\infty)$, proving (2).

Every scalar minimiser satisfies $m_L\ge s_*$ since $g$ decreases
below $s_*$ and $j$ is nondecreasing. Also $m_L=o(\sqrt L)$ by
comparison with $s_*$ and uniform smallness of $j$ there.
Apply the upper bound in (2) at $s=m_L+\delta$.
For the reverse bound take true $o(1/L)$ near minimisers. By
[the one-sided result](response-window.md#one-sided-conclusion-for-every-sequence)
their offsets satisfy $\liminf s\ge s_*$ and $s=o(\sqrt L)$,
so $s+\delta\in I_L$ eventually. Apply the lower bound of (2).
Letting $\delta\downarrow0$ proves (1), and a diagonal choice
gives the assertion about shifted minimisers. Conversely for
any true near minimisers there are $\epsilon_n\downarrow0$ with
$G_L(s+\epsilon_n)-\min G_L=o(1)$ by the same diagonal argument.


## The exact obstruction

For a fixed admissible density and evaluation, consider **all**
admissible width sequences. The following assertions are equivalent.

1. Every sequence of $o(1/L)$ near minimisers has
   $\lambda-P=s_*+o(1)$.
2. For all real $p\to\infty$,
   $$
    \boxed{\sqrt p\, [j(p+1)-j(p)]\to0.}                          \tag{3}
   $$

Even the existence of near minimisers with the stated offset for
each width sequence implies (3). Conversely (3) makes *every*
sequence at the stated offset near optimal.

**Sufficiency.** Telescope unit intervals. For any offsets
$s,t\in I_L+[-1,1]$,
$$
 \sqrt L |j(P+s)-j(P+t)|\le o(1)(1+|s-t|)
$$
uniformly, since all arguments are asymptotic to $L$.
Thus scalar $o(1)$ near minima must have bounded offsets by the
positive linear growth of $g$ to the right. Strict minimality of
$g$ then forces $s\to s_*$. Use the converse after (2) for
true near minima. For a prescribed $s=s_*+o(1)$ use the upper
bound in (2), followed by $\delta\downarrow0$.

**Necessity.** Suppose instead that the left side of (3) exceeds
$\eta>0$ along $p_i\to\infty$. Fix a large integer $k$,
$h=1/k$. Partition each price interval into $k$ equal parts.
Some $[a_i,a_i+h]$ has
$$
 \sqrt{p_i}\,[j(a_i+h)-j(a_i)]\ge\eta h .
$$
Choose $L_i$ by $P(L_i)+s_*=a_i-h$, so $L_i\sim p_i$.
This is an admissible subsequence: take integers $n_i$ growing
sufficiently fast and $w_{n_i}=n_i^{-1/3}e^{-L_i/2}$, filling
other indices with any admissible polynomial widths. In fact for
any fixed $w_n=K n^{-\beta}$ in the permitted range one can
choose a subsequence with the required equality up to $o(1)$
since successive $P(L_n)$ increments tend to zero.

For $s=s_*+o(1)$ and fixed $\delta<h/4$, the lower comparison
in (2) sees $j$ at an argument below $a_i$. For the competitor
$s=s_*+3h$ the upper comparison sees it above $a_i+h$. Hence
the liminf of the scaled regret multiplied by $L$ at the claimed
offset is at least
$$
 (T/2)\eta h - [g(s_*+3h)-g(s_*)]-2C\delta .
$$
The square bracket is $O(h^2)$ since $g'(s_*)=0$. Choose $h$
small first and then $\delta$ small to obtain a strictly positive
gap. This contradicts even existence at that offset. Thus the
exceptional-set issue cannot be bypassed merely by weakening the
increment theorem to an argmin theorem. The example in the
[curvature note](response-curvature.md) violates (3) for an
abstract pressure. It says nothing definitive about this particular
Brownian $F$.


The [finite-count comparison](response-interlace.md) reformulates
(3) on a single finite horizon, and handles the effect of changing
the coarse Brownian increments there.

## A narrower upper window without excluding prices

The [translated-grid bound](critical-long.md#a-uniform-comparison-to-translated-regular-grids)
gives the quantitative estimate
$$
 0\le 3/2-F(\tau)\le C\tau^{4/3}\log^2(1/\tau),
 \qquad |j(p)|=O(p^{-1/6}\log^2 p).
$$
Indeed take integer horizon $M=\lceil\tau^{-4}\rceil$, with
$L=\tau^{-2}$ in that bound. Every chain here has $m\asymp M$
intervals, $q=1$ and mean squared error $E$ about one. The
deterministic excess per length is at least $cE$. By (3) of
the long draft, absorbing the fixed factor $2\sqrt6$ into constants,
the possible stochastic gain per length is bounded by
$$
 C\tau\sqrt{\log L}(M^{-1/2}+\log L\, E^{1/4}+L^{-3})
 +C\tau^2\log L
$$
simultaneously with failure $O(L^{-12})$. Use the unit-cell
oscillation bound for $Q$ and Cauchy–Schwarz on failures (the
per-length absolute supremum has bounded second moment).
Optimising the bound minus $cE$ gives the claimed order.
The finite-horizon correction is $O(1/M)$, and the unit grid
gives the other inequality. Concavity brackets the slope at
$\tau$ by secants to zero and $2\tau$, proving the second estimate.

Thus the scalar minimisers and all $o(1/L)$ near minimisers of
the original scaled risk satisfy
$$
 s=O(L^{1/3}\log^2 L).
$$
Indeed on $I_L$ this bounds the entire slope correction, whereas
$g(s)\ge bs$. Apply (1)–(2) and the one-sided lower bound.
This improves the upper window without proving (3).


The same estimate improves the [exceptional set bound](response-curvature.md).
On a dyadic interval indexed by $M=2^j$ the curvature mass
$m_j$ there is $O(M^{-1/6}\log^2 M)$. Taking
$\epsilon_j=1/j$ in that proof gives
$|E\cap[M,2M]|=O(M^{1/3}\log^3 M)$ and the same bound on
the number of covering intervals. The tilt argument is unchanged.

## A finite-horizon alternative to computing derivatives

For any fixed tolerance $0<a\le 1/4$ there is a prescription with
limsup regret at most $Ca$ in the units of (1). Take a grid of
step $a$ from $s_*-1$ up to $\sqrt L$. In $G_L$ replace $j(p)$
by the secant slope between $(p+a)^{-1/2}$ and $p^{-1/2}$ of
the **finite-horizon** pressure $F_M$ with $M=\lceil L^4\rceil$.
Choose a minimising grid point $m$ and use price $P+m+2a$.

Indeed replacing $F$ by $F_M$ costs $O(L^2/(aM))=o(1)$ in
the profile uniformly, by the $O(1/M)$ value estimate. With
exact $F$ the secant is between $j(p)$ and $j(p+a)$.
Consequently the new profile $\widetilde G_L$ satisfies
$$
 G_L(s+a)-Ca-o(1)\le\widetilde G_L(s)\le G_L(s)+o(1).
$$
These bounds and smallness of $j$ give $m=o(\sqrt L)$.
Round an exact scalar minimiser **up** to the grid. This increases
$G_L$ by at most $Ca$ since the correction is nonincreasing.
Thus (2) at $s=m+2a$ bounds the actual centred risk from above by
$G_L(m+a)+Ca+o(1)\le\min G_L+O(a)+o(1)$, proving the prescription.
Here the inputs still include the finite-horizon expected Brownian
minima. Numerical approximations to those values would need
uniform errors $o(a/L^2)$ to cost $o(1)$ in this comparison.

## Pressure comparison

[WienerCriterion.optimal](../lean/Penalised/FastWienerCriterion.lean)
is **Lean, conditional**. Write $R_n$ for scaled expected loss,
$m_n=\inf_{\lambda\ge0}R_n(\lambda)$ and
$$
 P=L+\tfrac{11}{3}\log L,\quad c=T_\gamma/3,\quad A=A_\gamma,\quad
 s_*=2\log(A/(2c)),\quad q=P+s_* .
$$
Under the inputs below, for every eventually nonnegative deterministic price sequence,
$$
 L(R_n(p)-m_n)\to0 \quad\Longleftrightarrow\quad p-P\to s_* .
$$
The [first-order theorem](price-localisation.md#first-order-risk) already holds
unconditionally under the [model assumptions](critical-geometry.md#model-and-notation).
Use at least one slope, arbitrary fixed fitting and evaluation powers
$\alpha,\gamma\ge0$ and any family of observable one-unit near-maximisers.
Use the raw heights for positive evaluation powers and the $1/n$ uniform
mixture for twice forward KL.

### Two routes to the price

The criterion above uses both signs of the [empirical pressure comparison](../lean/Penalised/FastPressureComparison.lean).
The pressure is that of the [compact Wiener pool](response-dilation.md#the-compact-wiener-pool).
[WienerTheorem.shape](../lean/Penalised/FastWienerTheorem.lean)
supplies the shape hypothesis from the two endpoint trials and the
[Gaussian score bound](response-tubes.md#finite-gaussian-score-bound).

The [direct proof](#from-regular-tiles-to-the-proposed-price) tests
the original fit against local competitors. It avoids an unrestricted
global supremum at negative tilt. [SlopeSumPriceProfile.test](../lean/Penalised/FastSlopeSumPriceProfile.lean)
is **Lean** for every fixed $|v|\le1$ throughout the first-order
optimal region. The comparison of unrestricted suprema below is
a separate sufficient condition.

### Empirical comparison

Let $h=(L/n)^{1/3}$, $s=p-P$ and $D(s)=1+|s-s_*|+A e^{-s/2}$.
Use the empirical doubled criterion $S_p$. For each feasible partition $\pi$
let $J(\pi)$ be $h^{-2}$ times its realised loss summed over all bins
wider than $h/L^6$. Set
$$
 V_p(v)=\mathbb E\sup_\pi \{h S_p(\pi)-v J(\pi)\},\qquad
 \Delta V_p(v)=V_p(v)-V_p(0).
$$
The [supremum](../lean/Penalised/FastPressureValue.lean) ranges over partitions
with arbitrary real cuts and the original minimum width. It is measurable
up to null sets and integrable for all sufficiently large rows. For the
actual estimator at zero tilt, [PressureSupport.support](../lean/Penalised/FastPressureSupport.lean)
gives $0\le\Delta V_p(v)+vH_n(p)+h$, where $H_n$ denotes scaled expected long loss.

**Choice of charge.** This version includes flats and junctions and has no cap.
It avoids the discarded-loss estimate (1) of the [capped draft](price-loss-tilt.md).
It also changes the comparison one must prove. A negative tilt rewards
large losses. An upper bound on the capped supremum at negative tilt
does not by itself bound the uncapped one.

Put $k=f^\gamma/f^\alpha$ and define
$$
 \Phi(L,p,x)=L(p/L)^{2/3}(1+x/L)^{1/3}
 F\!\left((p(1+x/L))^{-1/2}\right),\qquad
 M_p(v)=\int_{\rm slopes}\frac{f^\alpha}{r}
 [\Phi(L,p,vk)-\Phi(L,p,0)] .
$$
The required one-sided estimate at a fixed tilt is
$$
 \limsup_n \frac{L(\Delta V_p(v)+M_p(v))}{D(s)}\le0 .
$$

| Result | Positive tilt $v=a$ | Negative tilt $v=-a$ |
|---|---|---|
| Optimality of $q$ and necessity of $p-P\to s_*$ | Throughout the first-order optimal region | Only at $q$ |
| Also sufficiency of $p-P\to s_*$ | Same | Along every sequence with $p-P\to s_*$ |

Here $0<a\le1$ is fixed before sending $n$ to infinity.
The first-order optimal region means $p/L\to1$ and $p-L-\tfrac53\log L\to+\infty$.

#### Equivalent formulation by repair

[PressureSelection.select](../lean/Penalised/FastPressureSelection.lean)
proves measurable choice almost everywhere for a Borel relation on
standard Borel spaces under an s-finite source measure, with nonempty
target and almost surely nonempty sections. This handles the strict
long-bin test. [PressureFit](../lean/Penalised/FastPressureFit.lean) constructs
observable tilted near-maximisers for every positive tolerance.
[PressureTransfer.compare_iff](../lean/Penalised/FastPressureTransfer.lean)
allows replacing both suprema by arbitrary such fits with tolerance $h$.

[PressureRepair.repair_iff](../lean/Penalised/FastPressureRepair.lean)
gives another equivalent condition. For every $\varepsilon>0$, eventually
for every tilted fit $\pi_v$ with tolerance $h$, one may use any coupling
with the correct sample law. Find an integrable random variable $Z$
such that almost surely there exists a valid $\pi'$ with
$$
 h S_p(\pi_v)-vJ(\pi_v) \le h S_p(\pi')+Z,\qquad
 L(\mathbb E Z+M_p(v))\le\varepsilon D(s).
$$
Only the first inequality is sample dependent. The competitor can
depend on the full coupling, with no measurability requirement.
The reverse construction uses the original sample space and an
observable zero-tilt fit. The slack $hL$ vanishes.

### Tilted Brownian blocks

**Lean.** This is a local input for the long bins in a sloping piece.
Take $L\ge4$, $p\ge L/2$, $|vk|\le L/2$, $|k|\le c$, $a\ge0$,
a real horizon $n\ge4$ and $\epsilon>0$. Here $n$ denotes
normalised block length, independently of the histogram sample size.
Let $d=(p/(L+vk))^{1/3}$, $H=nd$. On $[a,a+H]$ use the images
under $x\mapsto a+dx$ of **all** partitions of $[0,n]$ with widths
in $[1/2,2]$. Write the Brownian cost of a partition as
$$
 S=\sum_I\left[L B_I+p-\sqrt L X_I-Q_I+vk(B_I+Q_I/L)\right]
$$
using [the Brownian statistics](response-dilation.md#model-and-finite-horizons).
[WienerPhysical.block](../lean/Penalised/FastWienerPhysical.lean)
gives integrable $Y_-,Y_+$ on Wiener space. On every path all these
costs are at least $Y_-$ and some partition has cost at most $Y_+$.
With $\Phi=\Phi(L,p,vk)$ defined above and $K,C_{\rm cut}$ from
[the compact pool](response-dilation.md#the-compact-wiener-pool),
$$
 H(\Phi-\epsilon)\le\mathbb E Y_-,\qquad
 \mathbb E Y_+\le H(\Phi+\epsilon+4v^2c^2K/L^2)+pC_{\rm cut}.
$$
The [clock change](../lean/Penalised/FastWienerTilt.lean)
makes the linear coefficient $t=(p(1+vk/L))^{-1/2}$. The difference
between $t^2$ and the noise-square coefficient $(1-vk/L)/p$ is
$(vk)^2/((L+vk)Lp)$. Its sign allows a lower bound for every partition.
The [upper comparison](../lean/Penalised/FastWienerBlock.lean) charges
this difference to the pathwise bound on the noise squares. With
$p/L\to1$, bounded $v,c$ and $H$ of order $L^4$, the two explicit
errors per length are $O(L^{-2})$ and $O(L^{-3})$.

### Empirical slope blocks

**Lean.** The comparison on regular slope blocks holds under the
[model assumptions](critical-geometry.md#model-and-notation) with no
extra coupling hypothesis. Use $L\to\infty$, $nw/(\log n)^3\to\infty$,
$h=(L/n)^{1/3}$, the density and pieces above, and fixed
$\alpha,\gamma\ge0$. Write $0<l\le f\le U$, and take any two fixed
nonnegative integers $k,m$.

[SlopeBlockTheorem.simultaneous](../lean/Penalised/FastSlopeBlockTheorem.lean)
gives, for each sufficiently large sample size, a joint law for the
iid sample and one Wiener path $B$, and an event $E$ of probability
at most $n^{-m}$. Almost surely off $E$ the following holds
simultaneously.

* Start at any interior point $y$ of a slope. Put $u=f(y)$,
  $r=(6u/f'(y)^2)^{1/3}$ and $x(t)=y+hrt$. Use $0\le T\le L^5$,
  with $x(T)$ in the same closed slope piece. Write $P_f$ for the
  CDF and $\sigma$ for the sign of the slope. The path
  $W(t)=\sigma[B(P_f(y)+hru t)-B(P_f(y))]/\sqrt{hru}$ for $t\ge0$
  has [Wiener law](../lean/Penalised/FastSlopeBlockTheorem.lean)
  for each deterministic choice of $y$.
* Take any $0\le a<t\le T$, any partition $D$ of $[a,t]$ with widths
  in $[1/4,4]$, and $|p|\le 2L$, $|v|\le1$. The physical image $x(D)$
  is feasible on its span. Let $\mathcal S(D)$ be the Brownian cost
  above on $[a,t]$, with $k$ in that cost replaced by $z=u^\gamma/u^\alpha$.
  Define the centred empirical cost by
  $$
   C_v(D)=\mathcal B(a,t)-
    \{hS_p(x(D))-vJ(x(D))\}/h .
  $$
  The [baseline](../lean/Penalised/FastSlopeBlockCompare.lean) is
  $u^\alpha$ times the [empirical affine term](../lean/Penalised/FastScanPower.lean)
  on $[x(a),x(t))$ plus $u^\alpha[\Psi(t)-\Psi(a)]$, where
  $\Psi(t)=2Lt^3+2\sqrt{6L}(tW(t)-\int_0^t W)$.
  It depends on the span, sample, path, frozen coefficients and price,
  and is common to all cuts and tilts. The bound is
  $$
    |C_v(D)-u^\alpha\mathcal S(D)|\le (t-a)L^{-k}.
  $$

The [strict-left coupling](../lean/Penalised/FastSlopeBlockKmt.lean)
uses probability time. The [two meshes](../lean/Penalised/FastSlopeBlockEvent.lean)
control the fluctuations over whole blocks and the smaller errors
from linearising the probability clock. With $Z=(\log n)^6$ their
widths are $hZ^4$ and $h^2Z^8$. This handles random cuts without
conditioning the Wiener law on a fitted partition. The
[height estimate](../lean/Penalised/FastSlopeBlockControl.lean)
includes the $1/n$ mixture for KL. The [quadratic identities](../lean/Penalised/FastSlopeBlockModel.lean)
give the telescoping potential for the score and the cubic plus
squared noise for realised loss. The [Taylor and coupling errors](../lean/Penalised/FastSlopeBlockBudget.lean)
per unit length vanish faster than every inverse power of $Z$.

**Lean.** [SlopeBlockPressure.block](../lean/Penalised/FastSlopeBlockPressure.lean)
gives the following expectation bounds with the same model and choice
of exponents. Again there is a single coupling and event $E$ per row.
Fix a slope location as above, $p\in[L/2,2L]$, $|v|\le1$,
$d=(p/(L+vz))^{1/3}$ and $H=jd$ for a real $j\ge4$.
Use $a\ge0$, $a+H\le L^5$ and $x(a+H)$ in that piece.
Use the images under $t\mapsto a+dt$ of the partitions of $[0,j]$
with spacings in $[1/2,2]$. For any measurable $E'\supseteq E$
with $\Pr(E')\le\delta^2$, $\delta>0$, and any $\epsilon>0$, there
are integrable $Y_-,Y_+$. On $E'$ they bracket zero. Almost surely
outside $E'$, all the costs $C_v(D)$ are at least $Y_-$ and some
feasible competitor has cost at most $Y_+$. Put $c_0=U^\gamma/l^\alpha$,
$\Phi_v=\Phi(L,p,vz)$ and
$R=u^\alpha pj(K+2)\delta+HL^{-k}$. Then
$$
 u^\alpha H(\Phi_v-\epsilon)-R \le \mathbb E Y_-,
 \qquad
 \mathbb E Y_+ \le u^\alpha\{H(\Phi_v+\epsilon+4v^2 c_0^2 K/L^2)
                     +pC_{\rm cut}\}+R .
$$
The [exceptional event estimate](../lean/Penalised/FastSlopeBlockRestricted.lean)
uses the sum of squared Brownian cost bounds. It allows the event to
depend on the full sample. These bounds pay for **omitting** the
block on $E'$. Any realised loss left there must be accounted for
in the global comparison.

### Repair on a common span

**Lean.** [SlopeBlockRepair.block](../lean/Penalised/FastSlopeBlockRepair.lean)
compares the empirical scores directly. Use the preceding model, $k,m$,
$y,p,v$, $E'\supseteq E$, $\epsilon,\delta$ and notation. Fix
$a\ge0$, $T\ge8$, $a+T\le L^5$ and $x(a+T)$ in the slope piece.
On $[x(a),x(a+T)]$ take all patches $D$ with widths between
$hrd/2$ and $2hrd$, $d=(p/(L+vz))^{1/3}$. There exists an integrable
random variable $R$, nonnegative on $E'$, such that almost surely off
$E'$ **one feasible patch** $C$ on that same span satisfies, for every
such $D$. The replacement itself has widths in
$[hrd_0/2,2hrd_0]$ with $d_0=(p/L)^{1/3}$. The comparison is
$$
 hS_p(D)-vJ(D)\le hS_p(C)+hR .
$$
The expectation bound is
$$
 \mathbb E R+u^\alpha T(\Phi_v-\Phi_0)
 \le u^\alpha\left(2T\epsilon+pC_{\rm cut}
                  +4pT(K+2)\delta\right)+2TL^{-k}.
$$
The quantifiers allow every deterministic span in the given range
on the same coupling. The random bound and witness can depend on
that choice. For $T$ of order $L^4$, $\epsilon=L^{-3}$,
$\delta=L^{-4}$ and $k=3$, the error per unit length is $O(L^{-3})$.

The [inverse coordinate map](../lean/Penalised/FastSlopeBlockSpan.lean)
represents each tested patch by a partition of $[0,T/d]$. Use the
lower comparison there and the upper comparison at tilt zero on
$[0,T/d_0]$, with $d_0=(p/L)^{1/3}$. The
[real-horizon theorem](response-dilation.md#the-compact-wiener-pool)
allows both comparisons without rounding. The two physical endpoints
agree, so the random baseline cancels. The upper comparison uses
zero tilt, where the noise-square correction vanishes. Both
normalised lengths are at most $2T$.

### Expected pressure on regular tiles

**Lean.** Under the [empirical slope block assumptions](#empirical-slope-blocks)
put $t=hL^4$. A tiling $G$ is a finite set of starts with disjoint
half-open tiles $[x,x+t)$ strictly inside slope pieces. Every endpoint
lies more than $t$ from the ends of its slope piece. Distinct tile
endpoints are at least $t$ apart. The total tile length is at most one
and the uncovered slope length is at most $4t$ times the number of
slope pieces. At start $x$ freeze $r,k$
there, set $d_v=(p/(L+vk))^{1/3}$ and let $\mathcal R_v(x)$ contain
all patches on the tile with widths in $[hrd_v/2,2hrd_v]$.
Define
$$
 U_G(v)=\mathbb E\sum_{x\in G}\sup_{D\in\mathcal R_v(x)}
       \{hS_p(D)-vJ(D)\}.
$$
This reference omits the exterior score. The same observations enter
every term. The patches at the two tilts use their respective width
ranges. [SlopeSumFit.site](../lean/Penalised/FastSlopeSumFit.lean)
and the patch lemmas there give nonemptiness and feasibility, with
every width above the long cutoff. [SlopeSumValue.meas](../lean/Penalised/FastSlopeSumValue.lean)
and [SlopeSumOptimum.Ready.integrable](../lean/Penalised/FastSlopeSumOptimum.lean)
justify taking the expectation over the unrestricted real cuts within those ranges.

[SlopeSumPressure.signed](../lean/Penalised/FastSlopeSumPressure.lean)
proves that eventually, for every $p\in[L/2,2L]$ and $|v|\le1$,
there exists a **deterministic** tiling $G$ such that
$$
 L[U_G(v)-U_G(0)+M_p(v)]\le
 \frac{4+2|C_{\rm cut}|+8(K+2)}{L}
 + L\,\#S\,t(1+32L^4)+12/n = o(1).
$$
Here $\#S$ counts the slopes. The error vanishes even when $L$ grows
slowly. [SlopeSumPressure.allowance](../lean/Penalised/FastSlopeSumPressure.lean)
checks this using the sample regime. The tiling may depend on $p,v$.
The theorem is one-sided.

* Let $g$ be the integrand of $M_p(v)$. On each slope $[a,b]$ use
  $m=\lfloor(b-a-3t)/t\rfloor$ tiles. Integrating the sum of $g$ at
  starts $x+jt$, $0\le j<m$, over $a+t<x<a+2t$ gives
  $\int_{a+t}^{a+t+mt}g$. [SlopeSumAverage.phase](../lean/Penalised/FastSlopeSumAverage.lean)
  chooses an interior start for which $t$ times the sum is at least
  this integral minus $t$. The [buffered grid](../lean/Penalised/FastSlopeSumGrid.lean)
  leaves two strips in the integral with combined length at most
  $4t$ and $g\le8L^4$. [SlopeSumTiling.quadrature](../lean/Penalised/FastSlopeSumTiling.lean)
  adds these inequalities with the sign needed for the pressure bound.
* Use the common-span repair with $T=L^4/r$, $\epsilon=L^{-4}$,
  $\delta=L^{-5}$ and approximation exponent four.
  [SlopeSumTheorem.all_slopes](../lean/Penalised/FastSlopeSumTheorem.lean)
  sums the integrable errors and provides one family of replacements
  against all the tested patches. [SlopeSumMean.mean_bound](../lean/Penalised/FastSlopeSumMean.lean)
  integrates the comparison. The [polynomial bound](../lean/Penalised/FastSlopeSumEnvelope.lean)
  on discarded paths is proportional to tile length. All tiles together
  cost at most $12/n$ after multiplication by $L$.
* If a valid histogram $B$ already contains a tested patch on every tile,
  [SlopeSumGlue.replace](../lean/Penalised/FastSlopeSumGlue.lean) glues
  all replacements into one valid histogram $B'$. For the summed
  error $Z$, off the exceptional event the comparison is
  $hS_p(B)-vJ(B)\le hS_p(B')+Z-vJ(B_{\rm out})$, where $B_{\rm out}$
  consists of untouched bins. This keeps the sign of the exterior term.

### Inserting prescribed cuts

**Lean.** Under the same sample and density hypotheses, fix $\alpha\ge0$.
[SlopeSumInsertion.expected](../lean/Penalised/FastSlopeSumInsertion.lean)
gives, for every $\epsilon>0$ and all sufficiently large sample sizes,
a nonnegative integrable error $Z$ with $L\mathbb E Z\le\epsilon$.
Almost surely the following holds simultaneously for every
$p\in[L/2,2L]$, every valid histogram $B$, every finite cut set
$Q\subset[3w,1-3w]$ with spacings at least $6w$ and
$\#Q\,hL^4\le2$, and every per-bin mark $|m(I)|\le L$.
There exists a valid $C$ containing all the prescribed knots with
$$
 h\left[S_p(B)+\sum_{I\in B}m(I)\right]
 \le h\left[S_p(C)+\sum_{I\in C}m(I)\right]+Z.
$$
Even $Q$ can depend on the sample. Zero marks give the original criterion.
Clipping $-vJ(I)/h$ to $[-L,L]$ gives the
[capped specialisation](../lean/Penalised/FastSlopeSumInsertion.lean).

For a prescribed cut $x$, first split at $x\pm2w$ or take an existing
knot within $w$ of that point if the split would be illegal.
[SlopeSumCut.bracket](../lean/Penalised/FastSlopeSumCut.lean) preserves
all old knots in these two steps. Replace the at most six bins in
between by two bins meeting at $x$. The empirical tangent terms
cancel in the [local estimate](../lean/Penalised/FastSlopeSumMarked.lean).
The residual noise over the edited strips uses
[one scan bound](../lean/Penalised/FastSlopeSumMany.lean) since the strips
have disjoint interiors. The proof pays for exceptional samples with
the polynomial envelope.

### Local comparison with all bin widths

**Lean.** Keep the preceding model, tilings and notation. Use the auxiliary score
$$
 C_v(B)=hS_p(B)+h\sum_{I\in B}
       \operatorname{clip}_{[-L,L]}\bigl(-vJ(I)/h\bigr).
$$
For $x\in G$ let $\mathcal F(x)$ be all partitions of its tile with
real cuts and minimum width $w$, including shorts. Write
$$
 F_G(v)=\sum_{x\in G}\mathbb E\sup_{B\in\mathcal F(x)} C_v(B),
 \qquad \Delta F_G(v)=F_G(v)-F_G(0).
$$
[SlopeSumFree.integrable](../lean/Penalised/FastSlopeSumFree.lean)
justifies this expectation for all sufficiently large rows in the
price and tilt ranges below. No independence between tiles is used.

[SlopeSumLocal.positive](../lean/Penalised/FastSlopeSumLocal.lean)
proves, uniformly over $p\in[L/2,2L]$, $0\le v\le1$ and tilings $G$,
$$
 L\bigl[\Delta V_p(v)-\Delta F_G(v)\bigr]\le o(1).
$$
For these tilts [clipping](../lean/Penalised/FastSlopeSumClip.lean)
raises the score and the clipped marks are nonpositive.
[Insert every endpoint](../lean/Penalised/FastSlopeSumBoundary.lean)
and keep the exterior fixed. Dropping its marks gives an upper
bound. At tilt zero glue in arbitrarily close approximations to the
local suprema with exactly that exterior. The exterior score cancels.

**Lean.** Take an observable one-unit near-maximiser $\widehat B_p$
at deterministic prices $p/L\to1$. A bin is covered if it lies wholly
in a single tile. Define the expected missed charge by
$$
 R_G=\mathbb E\left[
   \sum_{I\in\widehat B_p\ {\rm uncovered}}J(I)
   +\sum_{I\in\widehat B_p\ {\rm covered}}(J(I)-hL)_+
 \right].
$$
[SlopeSumMissed.integrable](../lean/Penalised/FastSlopeSumMissed.lean)
bounds the random sum by the full realised long charge and verifies
measurability. [SlopeSumSupport.signed](../lean/Penalised/FastSlopeSumSupport.lean)
proves uniformly in $|v|\le1$ and $G$ that
$$
 L\bigl[-vH_n(p)-\Delta F_G(v)-(-v)_+ R_G\bigr]\le o(1).
$$
[Mark only covered bins](../lean/Penalised/FastSlopeSumMask.lean) before
insertion. Inside a tile the mark gives exactly $C_v$, while outside
it vanishes. At negative tilt $v=-a$, the clipped reward on a covered
bin is at least $a\min(J(I),hL)$ because $a\le1$. Pay the resulting
deficit on the original fit and use its one-unit optimality at zero.
That costs at most $Lh=o(1)$ in the display. No upper bound on the
loss of a negatively tilted optimiser is used.

### Removing slope bins from the missed charge

**Lean.** Let $H_n^{\rm flat}(p)$ be the expected sum of $J(I)$ over
fitted bins meeting a flat piece. All intervals here are half-open.
Include a bin that extends into a flat across a junction. Under the
same model and sample regime,
[SlopeSumExterior.expected](../lean/Penalised/FastSlopeSumExterior.lean)
and [SlopeSumExterior.meets_flat](../lean/Penalised/FastSlopeSumExterior.lean)
give
$$
 L R_G \le L H_n^{\rm flat}(p) + o(1).
$$
The error is uniform over $0\le p\le2L$ and all tilings $G$.
In fact there is one integrable error with expectation at most
$\epsilon$ for all sufficiently large rows. The bound before taking
expectations holds almost surely with this error simultaneously for
every such price, every one-unit near-maximiser and every tiling.
This includes any bins crossing between adjacent slopes, even if the
slope changes sign. With no flat pieces the right-hand side tends to zero.

The proof uses an estimate for selected bins. Write $Z_I$ for the count
minus its mean divided by the square root of that mean, and $\ell_I$
for the realised contribution to the original divergence before
scaling or restricting to long bins.

* [SlopeSumWide.expected](../lean/Penalised/FastSlopeSumWide.lean)
  gives a nonnegative integrable $R$ with $h\mathbb E R=O(L^{-2})$
  such that $\sum_I(Z_I^2-2L)_+\le R$ for every disjoint family of
  intervals of length at least $w$ in $[0,1]$. The existing scan
  estimate stops at $u=hL^3$. For a longer interval,
  [refine it](../lean/Penalised/FastSlopeSumRefine.lean) into widths
  in $[u/4,u]$. By weighted Cauchy–Schwarz the squared score cannot
  exceed the sum on the pieces. The extra allowance over all intervals
  is at most $8L/u$ because their lengths sum to at most one.
* [SlopeSumCubic.expected](../lean/Penalised/FastSlopeSumCubic.lean)
  supplies a simultaneous estimate, with another $R$ of the same order.
  For any subset $C$ of the fitted bins and any slope piece $d$,
  $$
      n\sum_{I\in C}|I\cap d|^3 \le c_d(\#C\,L+R).
  $$
  When an overlap exceeds $4w$, compare sample heights on its two
  middle quarters. A large difference would pay for splitting off the
  two quarters, so near-optimality bounds the cube. Otherwise one of
  the [two counts](../lean/Penalised/FastSlopeSumContrast.lean)
  has squared score at least a constant times $n|I\cap d|^3$.
  The chosen quarters are disjoint. On the exceptional height event
  the proof uses the crude bound $n$ for the entire sum on the left.
* [SlopeSumSelected.expected](../lean/Penalised/FastSlopeSumSelected.lean)
  yields constants $K,C_0$ and nonnegative integrable $R$ with
  $h\mathbb E R\le C_0/L^2$. Simultaneously for all subsets $C$ of
  fitted bins, including those meeting flats,
  $$
      n\sum_{I\in C}\ell_I\le K(\#C\,L+R).
  $$
  [SlopeSumFlatCost.constants](../lean/Penalised/FastSlopeSumFlatCost.lean)
  bounds $n\ell_I$ by a constant times
  $n\sum_{d\in S}|I\cap d|^3+Z_I^2+1$ on the height event, including
  the $1/n$ mixture for KL. For a bin in the slope union,
  [SlopeSumUnion.longest](../lean/Penalised/FastSlopeSumUnion.lean)
  places at least $|I|/\#S$ in one slope. If the bin contains an
  entire slope, use the positive minimum length of the fixed set of
  slope pieces. Otherwise, when it meets a flat, the
  [common height argument](../lean/Penalised/FastSlopeSumFlat.lean)
  gives the same value on every flat portion inside the bin.
  The projection loss is at most the cost of this constant reference.
  The integrand vanishes on the flats and on each slope $d$ is at
  most a constant times $|I\cap d|^2$. Integrating gives the cube.
  The polynomial envelope pays for the complementary height event.
* Apply the estimate to bins in the slope union with positive missed charge.
  In units of $n\ell_I$, each covered bin then pays $L^2$ toward
  the cap. This absorbs its $KL$ allowance eventually.
  For the number $m$ of uncovered long bins in the slope union,
  [SlopeSumGaps.count](../lean/Penalised/FastSlopeSumGaps.lean) gives
  $hLm\le 2/L^3+4\,\#S\,hL^{11}=o(1)$. At most two bins per tile
  can meet it without being contained in any tile. The rest lie in
  the uncovered length and have width greater than $h/L^6$.
  [SlopeSumOmit.compare](../lean/Penalised/FastSlopeSumOmit.lean)
  uses $LJ(I)=hn\ell_I$ on long bins to conclude.

### Long loss meeting flats

**Lean.** Under the same assumptions, for any deterministic $p/L\to1$,
[SlopeSumFlats.limit](../lean/Penalised/FastSlopeSumFlats.lean) and
[SlopeSumFlats.tail](../lean/Penalised/FastSlopeSumFlats.lean) prove
$$
    L H_n^{\rm flat}(p)\to0,\qquad L R_G\to0
    \quad\text{uniformly in the tiling }G.
$$
The second statement uses the [preceding estimate](#removing-slope-bins-from-the-missed-charge)
for the other bins. The first follows from a stronger simultaneous
bound. For every $\epsilon>0$, eventually there is an integrable
random upper bound with expectation at most $\epsilon$ for
$L\sum_{I\ {\rm meeting\ a\ flat}} J(I)$, almost surely for all
$p\in[0.98L,2L]$ and all one-unit near-maximisers.
[SlopeSumFlats.direct](../lean/Penalised/FastSlopeSumFlats.lean)
includes every bin that crosses between a slope and a flat.

To see why, let $m$ be the number of bins meeting a flat.
[SlopeSumMeeting.expected](../lean/Penalised/FastSlopeSumMeeting.lean)
controls $hLm$ by a single random variable with expectation tending
to zero. Cover each flat by at most $1+4/(hL^3)$ tiles of length at
most $hL^3$. The [sparse tile bound](../lean/Penalised/FastShapeSparse.lean)
counts all bins meeting the tiles, including their edge bins.
On the exceptional height event the count is at most $n$ eventually
since $nw\ge1$. Apply the selected loss estimate to these bins,
using $LJ(I)\le hn\ell_I$. The upper bound is $K(hLm+hR)$.

### From regular tiles to the proposed price

**Lean.** [SlopeSumOptimal.optimal](../lean/Penalised/FastSlopeSumOptimal.lean)
gives the [sharp price](critical-optimum.md) for the same model and
observable family as the [pressure criterion](#empirical-comparison).
The reduction in [SlopeSumFlats.optimal](../lean/Penalised/FastSlopeSumFlats.lean)
uses the change in expected tile gain. Write
$$
 g_v(x)=\mathbb E\sup_{B\in\mathcal F(x)}C_v(B)
       -\mathbb E\sup_{B\in\mathcal R_v(x)}\{hS_p(B)-vJ(B)\}.
$$

For each fixed $0<a\le1$ and each $\epsilon>0$, eventually for every
tile of length $t$ strictly inside one slope piece, require
$$
   L[g_v(x)-g_0(x)]\le t\,\epsilon D(s).
$$
Use $v=a$ throughout the first-order optimal region and $v=-a$
along every sequence with $s\to s_*$. The zero-tilt gain need not
be negligible. These conditions are the same with and without flats,
by the [long loss estimate](#long-loss-meeting-flats).

[SlopeSumGain.summed](../lean/Penalised/FastSlopeSumGain.lean) sums the
bound using total tile length at most one. The resulting bound on
$L[\Delta F_G(v)-(U_G(v)-U_G(0))]$ also suffices directly in
[SlopeSumReduction.test](../lean/Penalised/FastSlopeSumReduction.lean).
Use the particular tiling supplied by the regular-tile theorem.
Adding the three signed estimates bounds
$L[-vH_n(p)+M_p(v)]$ above by $\epsilon D(s)$ for every fixed
$\epsilon>0$ eventually. [SlopeSumTest.optimal](../lean/Penalised/FastSlopeSumTest.lean)
pairs this bound at opposite tilts as below and applies the signed
long-loss criterion. The estimator and the final risk use the original
uncapped loss.

**Lean, conditional.** An alternative is [SlopeSumCriterion.optimal](../lean/Penalised/FastSlopeSumCriterion.lean).
Under the same hypotheses and sign ranges, put $E_G(v)=V_p(v)-U_G(v)$.
It suffices that $L[E_G(v)-E_G(0)]\le\epsilon D(s)$ eventually for
each $\epsilon>0$ and every tiling. This is still open. At negative
tilt it involves an unrestricted supremum rewarding large losses.

### Fixed cap and removal of short bins

**Lean.** Use the same tile, model and auxiliary loss $J$ as in the
[local comparison](#local-comparison-with-all-bin-widths). Assume $S$
is nonempty. On the tile use a fixed $K\ge0$ and a surcharge $q$ in
the original doubled score units per short bin. Define
$$
 W_v(q)=\sup_{B\in\mathcal F(x)}
 \left\{hS_p(B)-hv\sum_{I\in B}\min\{K,J(I)/h\}
             -hq\,\#\{I\in B:|I|\le h/L^6\}\right\}.
$$
Here $J(I)=0$ on shorts. Write $W_v^\ell$ for the same supremum
over all-long patches, which is independent of $q$. In these
definitions $W$ is random. Throughout this section, a one-unit
local fit is within $h$ of the displayed supremum. For each fixed
tuple of parameters, [SlopeSumOffer.integrable](../lean/Penalised/FastSlopeSumOffer.lean)
and [SlopeSumSelector.selector](../lean/Penalised/FastSlopeSumSelector.lean)
give integrability and a measurable real-cut fit on sufficiently
large rows, for $L/2\le p\le 2L$, $|v|\le1$ and arbitrary real $q$.
The selector can have any positive tolerance.

* **Width and loss.** [SlopeSumTileBound.uniform](../lean/Penalised/FastSlopeSumTileBound.lean)
  gives constants $R,M>0$. For each fixed natural $j$, on each
  deterministic tile contained in a slope, except on an event of
  probability $O(L^{-j})$, every bin of every local one-unit fit
  satisfies $|I|<Rh$ and $nD_I\le ML$. Here $D_I$ is the realised
  evaluation loss with the same KL convention. This holds simultaneously
  for $0\le p\le2L$ and any additive perturbation bounded by $L$ per
  long bin in original units. Its values on shorts are unrestricted.
  Indeed, [the scan bound](../lean/Penalised/FastSlopeSumTileScan.lean)
  controls all intervals up to length $hL^3$ and all touching pairs of
  such bins on the tile. In a very wide bin, split off two adjacent
  intervals of a large fixed multiple of $h$, leaving long bins on
  both sides. The slope forces enough contrast to pay for all five
  changed marks and the slack. [SlopeSumTileSplit.Window.length](../lean/Penalised/FastSlopeSumTileSplit.lean)
  proves this without a lower bound on the other selected widths.
* **Cost of a fixed cap.** For some $M,T>0$, uniformly for
  $M\le K\le L$, $p\in[L/2,2L]$, $|v|\le1$ and strictly interior tiles,
  [SlopeSumCapMean.uniform](../lean/Penalised/FastSlopeSumCapMean.lean) gives
  $$
   \left|\mathbb E\sup_{\mathcal F(x)} C_v-\mathbb E W_v(0)\right|
       \le 2Tt/L^2 .
  $$
  The two suprema [agree on the good event](../lean/Penalised/FastSlopeSumCap.lean)
  by testing arbitrarily close approximations in both directions.
  Even on its complement at most $L^{10}$ long bins fit. Thus
  the absolute difference is at most $2tL^7$ on every sample.
  Taking $j=9$ suffices.
* **Terminal surcharge.** Fix $K\ge0$ and a natural $j$. There is
  $c>0$ such that on each deterministic tile contained in a slope,
  except on an event of probability $O(L^{-j})$, simultaneously for
  $0\le p\le2L$, $q\ge0$, $|v|\le1$,
  $$
       p+q/U^\alpha\ge L+c\log L
       \quad\Longrightarrow\quad
       \text{every one-unit local fit is all long}.
  $$
  Here $U$ is the density upper bound.
  [SlopeSumTerminal.effective](../lean/Penalised/FastSlopeSumTerminal.lean)
  includes both ends of the tile.
  [SlopeSumTerminalCost.pair](../lean/Penalised/FastSlopeSumTerminalCost.lean)
  compares a short and its neighbour with their merger. Use the
  neighbour's population average as the Taylor reference. Its drift
  then vanishes and the short's drift is small. The touching-pair
  scan pays for both noise terms.
  [SlopeSumTerminalValue.equal](../lean/Penalised/FastSlopeSumTerminalValue.lean)
  gives $W_v(q)=W_v^\ell$ there for interior tiles and $p\ge L/2$.
  At $q=L$ and $L\le p\le2L$,
  [SlopeSumSelectorTilt.uniform](../lean/Penalised/FastSlopeSumSelectorTiltMean.lean)
  proves $\left|\mathbb E[(W_v(L)-W_0(L))-(W_v^\ell-W_0^\ell)]\right|
  =O(t/L^2)$. The bound on each tilt difference is $tL^7$ even
  on the exceptional samples.

### Count tests and the all-long comparison

**Lean.** Under the [same model and price assumptions](#from-regular-tiles-to-the-proposed-price),
take $p/L\to1$ and $p-L-\tfrac53\log L\to+\infty$. Put
$$
  g^\ell_v(x)=\mathbb E W_v^\ell
     -\mathbb E\sup_{B\in\mathcal R_v(x)}\{hS_p(B)-vJ(B)\}.
$$
For every sufficiently large fixed cap $K$ there is a constant $C$
such that eventually, uniformly over deterministic tiles strictly
inside slopes and $|v|\le1$,
$$
   g^\ell_v(x)-g^\ell_0(x)\le Ct/L^2 .
$$
[SlopeSumLongMean.estimate](../lean/Penalised/FastSlopeSumLongMean.lean)
proves this one-sided estimate. In particular it proves the entire
all-long comparison required by [SlopeSumResponse.Long](../lean/Penalised/FastSlopeSumResponse.lean).

On the height event, outside a further set of probability $O(L^{-80})$,
[SlopeSumLongRegular.uniform](../lean/Penalised/FastSlopeSumLongRegular.lean)
makes every one-unit fit at $q=L$ regular, with all its charges below
the cap. Here is why this holds even at the ends of the tile.

* The terminal surcharge excludes shorts. Start with any selected bin
  and [extract a block](../lean/Penalised/FastSlopeSumChain.lean) of
  $m$ consecutive bins containing it, of span at most $mRh$. Freeze
  the height and slope at the left endpoint $z$ of this block.
  The [long-interval scan](../lean/Penalised/FastSlopeSumLongScan.lean)
  bounds every squared standardized fluctuation by $O(\log L)$.
  The profile error on the block is $O_m(\sqrt{L\log L})$ per bin.
* [SlopeSumTriplet.compare](../lean/Penalised/FastSlopeSumTriplet.lean)
  first tests a single replacement bin. Its score rules out a span
  too small for $m+1$ long bins. Equal partitions at counts $m-1,m,m+1$
  are now available. The marks and slack cost $O_m(1)$.
  Given any tolerance, choose $m$ large and then $L$ large.
  [SlopeSumLongLocal.close](../lean/Penalised/FastSlopeSumLongLocal.lean)
  puts the selected width divided by $h$ within that tolerance of
  $r(z)$. [Uniform continuity](../lean/Penalised/FastSlopeSumLongRadius.lean)
  and the tilt spacing formula give regularity.
* [SlopeSumLongGap.gap](../lean/Penalised/FastSlopeSumLongGap.lean)
  tests arbitrarily accurate fits. The sample gap at $v$ is then
  nonpositive and the gap at zero is always nonnegative. On the
  exceptional set within the height event, [subtract one common
  tangent](../lean/Penalised/FastSlopeSumAffine.lean) from both
  regular scores. The gap change is bounded above by $CtL^{20}(1+Z)$
  for a [noise envelope](../lean/Penalised/FastSlopeSumNoise.lean)
  with $\mathbb E Z^2\le C'L^{20}$. Outside the height event use
  [the deterministic bound](../lean/Penalised/FastSlopeSumLongBound.lean)
  $20tn^{k+4}$ with failure probability $O(n^{-k-10})$ for a fixed
  integer $k$ large enough for the two powers.
  [SlopeSumLongTail.integrate](../lean/Penalised/FastSlopeSumLongTail.lean)
  includes both contributions in the expectation.

**Lean.** [SlopeSumLongMean.optimal](../lean/Penalised/FastSlopeSumLongMean.lean)
reduces the [price comparison](#from-regular-tiles-to-the-proposed-price)
to short-count estimates for arbitrarily large fixed $K$.
[SlopeSumRunCore.reduce](../lean/Penalised/FastSlopeSumRunCore.lean)
derives these estimates from the [interior tests](#two-tests-on-interior-short-counts)
for both signs of tilt.
All estimates are uniform in the starting point of a deterministic
tile strictly inside a slope.

Use a measurable good event $E$ per tile with
$\Pr(E^c)\le T/L^9$ on which the terminal surcharge implication
above holds with a common $c$. [SlopeSumKeep.prepare](../lean/Penalised/FastSlopeSumKeep.lean)
provides such events. They may be shrunk if the same order of
probability loss is preserved. For any measurable coded local
one-unit fit set
$m_v(q)=L^{-4}\mathbb E[1_E\,\#\text{ short bins}]$.
[SlopeSumActive.Rare](../lean/Penalised/FastSlopeSumActive.lean)
requires that the events can be chosen so that, for some $B,b_0>0$,
$$
  m_v(q)\le B e^{-b_0 q}D(s)/L+B/L^3,\qquad
  L[m_v(q)-m_0(q)]\le\epsilon D(s).
$$
The first bound is eventual for all $0\le q\le L$. The second is
eventual for each fixed $q>0$ and $\epsilon>0$, with any pair of
such fits. Both are required only where
$p+q/U^\alpha<L+c\log L$. Since $p\ge L$ eventually, this implies
$p<L+c\log L$ and $q<cU^\alpha\log L$.
[SlopeSumActive.high](../lean/Penalised/FastSlopeSumActive.lean)
supplies this input outright when $(p-L)/\log L\to+\infty$.

For the proof, testing the same fit at $q'$ gives
$$
 t^{-1}\mathbb E[1_E(W_v(q)-W_v(q'))]
 \le (q'-q)m_v(q)+L^{-4}.
$$
Use this [secant bound](../lean/Penalised/FastSlopeSumMeshTrim.lean)
at opposite ends of each mesh interval for $v$ and zero. A
[finite mesh](../lean/Penalised/FastSlopeSumMesh.lean) uses only
positive fixed surcharges for the matching tests. The first interval
costs its width times the envelope at zero. Beyond the mesh, unit
steps give a geometric tail plus $O(L^{-2})$.
[SlopeSumActive.integrate](../lean/Penalised/FastSlopeSumActive.lean)
therefore bounds
$L\mathbb E[1_E(W_v(0)-W_v(L)-W_0(0)+W_0(L))]$
above by $t\epsilon D(s)$ eventually for each $\epsilon>0$.
[SlopeSumKeep.difference](../lean/Penalised/FastSlopeSumKeep.lean)
removes the indicator at cost $O(t/L)$ on this scale, comparing
tilts at the same surcharge. The terminal and fixed-cap estimates
combine with the all-long comparison to finish the reduction. The surcharge and fixed
cap affect only the auxiliary optimisation. No human has read these proofs.

### Geometry with both short and long bins

**Lean.** In the [same model](#fixed-cap-and-removal-of-short-bins), fix
$K\ge0$. [SlopeSumRunKeep.prepare](../lean/Penalised/FastSlopeSumRunKeep.lean)
gives positive constants $T,c,\delta,R,M_0,J_0$. Eventually on each
deterministic tile $[x,x+t]$ strictly inside a slope, $t=hL^4$, there is
one measurable event $E$ with $\Pr(E^c)\le T/L^9$. It retains the
terminal surcharge implication, height and scan bounds. On $E$, for
**every** $L\le p\le 2L$, $0\le q\le cU^\alpha\log L$, $|v|\le1$
and every one-unit fit for $W_v(q)$, the following hold.

* Each bin has width below $Rh$. Two consecutive widths cannot both
  be below $\delta h$. Every bin narrower than $\delta h$ is short
  (width at most $h/L^6$), with squared standardised count fluctuation
  at least $p-M_0\log L$.
* For two long bins $(a,z),(u,b)$ sharing a cut or separated by
  exactly one short $(z,u)$,
  $|2z-a-b|/h\le J_0(\log L/L)^{1/4}$.
  [SlopeSumRunQuarter.uniform](../lean/Penalised/FastSlopeSumRunQuarter.lean)
  compares the selected interface with the empty midpoint.

For every price sequence $p/L\to1$, $p-L-\tfrac53\log L\to+\infty$
and every fixed $\epsilon>0$, eventually on these same events,
$$
  \left||I|/h-r(\inf I)\right|<\epsilon
  \qquad\text{for every long bin }I
$$
uniformly in the tiles, surcharges, tilts and fits above. This includes
the first and last bins when long. The events are chosen before the
price sequence or tolerance.

The [isolation proof](../lean/Penalised/FastSlopeSumRunIsolation.lean)
bounds the combined residual cost of two adjacent small bins by
[$1.3L$](../lean/Penalised/FastSlopeSumRunCost.lean). Merging a run
of [up to four bins](../lean/Penalised/FastSlopeSumRunMerge.lean)
with a suitable [neighbour](../lean/Penalised/FastSlopeSumRuns.lean)
then saves enough to contradict the one-unit fit, even at an end.
For [spacing](../lean/Penalised/FastSlopeSumRunSpacing.lean), take
$2m$ consecutive bins containing the long bin in question.
[At least $m$ are long](../lean/Penalised/FastSlopeSumRunHalf.lean).
If their number is $j$, compare the **whole span**, including the
shorts, with equal grids of counts $j-1,j,j+1$. The
[normalised comparison error](../lean/Penalised/FastSlopeSumRunCompare.lean)
vanishes for fixed $m$. The cubic spacing test then gives the result
by choosing $m$ large enough for the tolerance. No human has read these proofs.

### Two tests on interior short counts

**Lean.** [SlopeSumOptimal.counts](../lean/Penalised/FastSlopeSumOptimal.lean)
proves both tests below. Use the [model and powers](critical-optimum.md)
with $p/L\to1$, $X=p-L-\tfrac53\log L\to+\infty$ and any fixed
$|v|\le1$. For arbitrarily large fixed caps $K$ take the retained
events above. Write $m_v^M(q)$ for $m_v(q)$ counting only short
starts in $(x+Mh,x+t-Mh)$, still divided by $L^4$. Both estimates
are restricted to $p+q/U^\alpha<L+c\log L$.

1. For some fixed $M\ge0$ and $B,b_0>0$, eventually on every interior
   tile for all $0\le q\le L$ and **every** measurable coded one-unit fit,
   $m_v^M(q)\le B e^{-b_0 q}D(s)/L+B/L^3$.
2. For each fixed $q>0$ and $\epsilon>0$ one can choose $0<d<q$ and
   $M\ge0$ so that eventually on each interior tile there exists
   **one pair** of measurable coded fits, within $h/L$ of $W_v(q-d)$
   and $W_0(q+d)$ respectively, satisfying
   $L[m_v^M(q-d)-m_0^M(q+d)]\le\epsilon D(s)$.

[Separation of short starts](../lean/Penalised/FastSlopeSumRunPacking.lean)
bounds [the discarded count](../lean/Penalised/FastSlopeSumRunTrim.lean)
by $2(1+M/\delta)/L^4$ after normalisation, including both inner endpoints.
Testing fits [across the surcharge difference](../lean/Penalised/FastSlopeSumSandwich.lean)
gives, whenever $q+d\le cU^\alpha\log L$,
$$
 L[m_v(q)-m_0(q)]\le L[m_v^M(q-d)-m_0^M(q+d)]
       +\frac{4/d+2(1+M/\delta)}{L^3}.
$$
[SlopeSumRunCore.bracket](../lean/Penalised/FastSlopeSumRunCore.lean)
allows arbitrary one-unit fits on the left.

**Proof of the tests.** Apply the [shifted scan comparison](rare-exterior.md#tilted-fits-on-an-interior-window)
on windows $[y,y+h\tau]$ with $\tau\le\delta$. Separation makes the
indicator of a short start in a window equal to its count, and likewise
for long ends. [SlopeSumScanCount.transfer](../lean/Penalised/FastSlopeSumScanCount.lean)
integrates over the window start $y$. For a set $G$ of retained core
positions in $(0,\tau)$, each interior point contributes exactly
$h|G|$ and every point contributes at most this much. The ratio
$|G|/\tau$ tends to one. This integration keeps the error for a
single deterministic window on the same scale after normalisation.

For the first test, shift by $q/f(y)^\alpha$ and absorb the one-unit
tolerance and the cap into a constant. The exponential factor is at most
$e^{-X/2}e^{-q/(2U^\alpha)}$. Since $Le^{-X/2}=e^{-s/2}\le D(s)/A$,
[SlopeSumScanPoolUpper.upper](../lean/Penalised/FastSlopeSumScanPoolUpper.lean)
gives the bound simultaneously over the required surcharges.

For the second test use [SlopeSumScanMatch.matching](../lean/Penalised/FastSlopeSumScanMatch.lean).
Choose $d$ small and use the fits at $q-d$ and $q+d$ with slack $1/L$
in score units. Both scans can use the same offset $z=X+q/f(x)^\alpha$
and radius $\rho=r(x)$, frozen at the tile's left endpoint. Small
core moves change the two tilted rewards by arbitrarily little.
The [upper and lower coefficients](../lean/Penalised/FastSlopeSumScanPoolRate.lean)
are then within an arbitrarily small multiple of $e^{-z/2}$ of
$\kappa(\rho)e^{-z/2}$, where $\kappa(\rho)=\rho/(3\sqrt{2\pi})$.
[SlopeSumScanCountSharp.pair](../lean/Penalised/FastSlopeSumScanCountPair.lean)
bounds the long-end rates by spacing, with an edge error of order
$L^{-4}$ and short-width fraction of order $L^{-6}$. The common
leading factor $\kappa(\rho)/\rho$ cancels in the difference.
[SlopeSumScanWitnessMatch.uniform](../lean/Penalised/FastSlopeSumScanWitnessMatch.lean)
gives the required tolerance after multiplication by $L/D(s)$.
No human has read these proofs.

### Why the signs suffice

Write $j(p)$ for a bounded supporting slope of $F$ at $p^{-1/2}$ for
$p\ge1$. Assume it is nondecreasing with
$\sqrt p[j(p+1)-j(p)]\to0$, $F$ continuous and $F(0)=3/2$.
For $p/L,q/L\to1$, uniformly in bounded signed $x$,
[PressureUniform.uniform](../lean/Penalised/FastPressureUniform.lean) gives
$$
 L[\Phi(L,p,x)-\Phi(L,p,0)]
 \ge x[C_n(q)+(p-q)/3]-x^2/6-o(1+|p-q|),
$$
where $C_n(q)=L(q/L)^{2/3}[F(q^{-1/2})/3-j(q)/(2\sqrt q)]$.
The proof uses a support at the shifted amplitude. It works at corners.
[Integrating](../lean/Penalised/FastPressureIntegral.lean) and adding the
two comparisons at $(p,v)$ and $(q,-v)$ cancels $C_n(q)$ exactly.
For $K\ge\sup k$ as supplied by the density bounds, the result is
$$
 L[\Delta V_p(v)+\Delta V_q(-v)]+vc(p-q)
 \le v^2 K^2 T_\alpha/3 + o(D(s)).
$$
[PressurePair.sandwich](../lean/Penalised/FastPressurePair.lean) bounds the
same expression below by $-v[L(H_n(p)-H_n(q))-c(p-q)]-2hL$.
Choosing a sufficiently small fixed tilt of either sign gives the
corresponding [one-sided risk estimate](../lean/Penalised/FastAttainedLower.lean).

### From a finite Gaussian count to supporting slopes

The [tuple model](../lean/Penalised/FastPressureTuple.lean) takes a compact
pool of $(B,N,X,Q)$ per unit length and minimises $B+N-tX-t^2Q$ to
define $F(t)$. The minimum of $B+N$ is $3/2$, and $|B|,|X|,Q$ are bounded
by $K\ge1$ with $Q\ge0$. An active tuple gives a supporting slope
$-X-2tQ$. Here $K$ is a bound on the pool, independent of the earlier
density-ratio bound.

Use the [finite menu](../lean/Penalised/FastPressureGrid.lean) at central
price $p$ with mesh $\delta$ and $m$ increments. It selects a maximiser of
$\sum_I[(\Delta_I Y)^2/|I|-1]$ with a measurable tie rule, for
$Y(x)=\sqrt6\,x^2/2+\sqrt\delta\sum_{(i+1)\delta\le x}z_i$.
The tie rule takes the fewest bins among score maximisers. The
general [PressureCriterion.optimal](../lean/Penalised/FastPressureCriterion.lean)
takes a menu and a correlation bound as inputs. The dyadic case uses
all admissible grid partitions in [the finite experiment](response-tubes.md#the-finite-experiment).
Write $G_p(z)$ for the winning count divided by $m\delta$ and
$C_p(t)=\mathbb E G_p(tZ)$ for iid standard normals $Z$.

[PressureScore.identity](../lean/Penalised/FastPressureScore.lean) proves,
for **any bounded measurable statistic** and $t>0$,
$$
 t C'_p(t)=\mathbb E\left[G_p(tZ)\sum_i(Z_i^2-1)\right].
$$
The proof differentiates the [joint density](../lean/Penalised/FastPressureGaussian.lean)
and [dominates its derivative](../lean/Penalised/FastPressureDominated.lean)
locally by a multiple of a wider Gaussian density. Dimension and
the statistic's bound may vary with $p$.

Take $a=(p+2)^{-1/2}$ and $d=(p-1)^{-1/2}$. A uniform $o(1)$ bound
on the absolute right side over $[a,d]$ implies $p|C_p(d)-C_p(a)|\to0$.
At each endpoint $t$ assume a tuple in the pool with count $C_p(t)$,
cost at most $F(t)+e^2$ for $e=p^{-2}$, and dilated cost at least
$F(t)-e^2$ for both dilations by $(1\pm e)^2$. Dilation by $u$
maps the tuple to $(u^2B,N/u,\sqrt u X,Q/u)$.
[PressureDilation.Trial.count](../lean/Penalised/FastPressureDilation.lean)
then bounds $|N-(2F(t)/3-t(-X-2tQ)/2)|$ by $13Ke$.
[PressureCount.jump](../lean/Penalised/FastPressureCount.lean) proves for $p\ge4$
$$
 0\le\sqrt p[j(p+1)-j(p)]\le4p|C_p(d)-C_p(a)|+184K/\sqrt p .
$$
[WienerTheorem.endpoints](../lean/Penalised/FastWienerTheorem.lean)
verifies these assumptions for the proposed mesh and horizon. See
[the proof and explicit rates](response-tubes.md#from-the-derivative-to-the-pressure).

### Verification of pressure comparison

From the repository root run

    lake build Penalised
    lake env lean oracle/lean/PenalisedPressureAudit.lean
    lake env lean oracle/lean/PenalisedSlopeBlockAudit.lean
    lake env lean oracle/lean/PenalisedSlopeSumAudit.lean

The three audits cover 111, 100 and 625 declarations respectively.
They use only propext, Classical.choice and Quot.sound.
The final audit includes [SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean),
the [concrete linear example](../lean/Penalised/FastSlopeSumPriceExample.lean)
and the [stationary neighbourhood bounds](critical-optimum.md#positive-stationary-points).
No human has read these proofs.
