# From observations to grid sites for nonuniform Sobolev densities

**Sharp order with moving witness distances, proved in Lean.** Let $M$
be the least occupied count among all exact grid minimizers. For each
strictly positive, nonuniform $H^1[0,1]$ density there are $a,c,C>0$
such that for all sufficiently large $n$,
[grid_endpoint_order](../lean/GridH1/CriticalOrder.lean) gives
$$
cS\le \mathbb E M\le CS,\qquad S=n^{4/15}G^{1/5},
\qquad n^{319/240}\le G\le a n^{13/9}.
$$
For each $\varepsilon>0$,
[grid_endpoint_probability](../lean/GridH1/CriticalOrder.lean) gives
$a_\varepsilon,c_\varepsilon>0$ with
$\Pr(M<c_\varepsilon S)\le\varepsilon$ eventually for
$n^{319/240}\le G\le a_\varepsilon n^{13/9}$. The constants are uniform
in deterministic $G$. The event may depend on $G$.

Consequently every deterministic sequence with $G\ge n^{319/240}$
eventually and $G=o(n^{13/9})$ has $M=\Theta_P(S)$ by
[grid_subendpoint_probability](../lean/GridH1/CriticalOrder.lean)
and Markov's inequality. This includes $G$ near $n^{13/9}/\log n$.
For each fixed $319/240\le p<13/9$, the two
[grid_adaptive theorems](../lean/GridH1/CriticalOrder.lean) apply
uniformly up to $n^p$. At $G\asymp n^{4/3}$ the order is $n^{8/15}$.
See [the three-band argument](#three-groups-cover-the-bounded-resonances)
and [the moving windows](#moving-witness-distances).

**Subsequent Lean proof.** The [all-grid argument](count-upper-gap.md)
uses recursive occupation bounds and a separate swing radius to extend
the order law to every deterministic grid for the same class of
densities. See [FullCount](../lean/GridH1/FullCount.lean) for both the mean and the tails. Open questions
below describe the individual approaches at the time of writing.

## Local supply of observations

**Proved in Lean.** Let $f$ be any nonuniform density in $H^1[0,1]$.
Write $T=n^{1/3}$. For an exact oracle grid fit $P$ write
$d(x)=\#\{i:X_i<x\}-n\int_0^x P(t)\,dt$.
There are $0<A<B<1$ with $\inf_{[A,B]} f>0$, and constants $c>0,D\ge1$
depending on $f$, such that for each deterministic $G\ge DT$, with
probability tending to one, simultaneously for every tied fit and all
$D\max(1,n/G)\le b\le T$,
$$
\#\{j:[j/G,(j+1)/G]\subset[A,B],\ |d(j/G)|\le4b\}
\ \ge\ c bG/T .
$$
The probability estimate is uniform in the grid. The event can depend on
the grid. For some coarse grids the width interval is empty.

## A direct count on fine grids

**Proved in Lean.** For every nonuniform $H^1$ density, including densities
with arbitrary zeros, [FineLower](../lean/GridH1/FineLower.lean) gives
constants $c,C>0$ such that
$$
\sup_{G\ge Cn}\Pr\left\{K_{\min}(G)<
c\frac{n^{2/3}}{1+n/\sqrt G}\right\}\longrightarrow0 .
$$
The corresponding mean bound holds with a possibly smaller constant.
In particular, for each fixed $D>0$, the lower bound is $c_{f,D}n^{2/3}$
on $G\ge Dn^2$. The grid is deterministic. The supremum is outside
the probability, and the count is the least among all tied minimizers.

The proof uses the unshifted crossings from the same good blocks as
the site argument. [StripEvent](../lean/GridH1/StripEvent.lean) retains
at least $\alpha n^{2/3}$ such crossings for each minimizer, with
margin $\beta/n$. Each lies within one mesh step of the good slope
set and in a bin with bounded scaled loss. This bounds its fitted
height by a fixed $M$.

[CrossPack](../lean/GridH1/CrossPack.lean) takes two such crossings
$u<v$ in one bin $[l,r)$. They are separated by at least $\beta/(Mn)$.
For $24Mn\le\beta G$ the bin is therefore long enough to apply the
local slope estimate. Write $z$ for the fitted CDF minus the left
empirical CDF and $\delta=3/G$. Between the crossings the grid
lemma finds a value of $z$ in $[M\delta,2M\delta]$ for positive
slope $a$. For negative $a$, applying the lemma to
$(z+3M\delta)/M$ puts $z$ in $[-2M\delta,-M\delta]$.

Take $w=\sqrt{24M/(|a|G)}$. If both crossings are at distance at
least $w$ from the edges, the intermediate grid point $t$ satisfies
$0<|z(t)|\le |a|(t-l)(r-t)/4$. The sign gives a strictly profitable
split, contradicting optimality. Thus there is at most one interior
crossing. Separation bounds the total per occupied bin by
$1+2\lceil wMn/\beta\rceil$. Dividing the supply by this number
gives the claim.

The separation argument gives exponent $p/2-1/3$ for $G=n^p$ with
$1<p<2$. It stays useful near $n^2$ because it has no logarithmic loss.

## Counting visits inside the edge strips

**Proved in Lean.** For every nonuniform $H^1$ density, including ones
with zeros, [EdgeLower](../lean/GridH1/EdgeLower.lean) gives
$$
m^-_G \ \ge\ c_f\frac{n^{2/3}}{\sqrt{1+\log n}\sqrt{n/\sqrt G}}
 = c_f\frac{n^{1/6}G^{1/4}}{\sqrt{1+\log n}}
$$
with probability tending to one for $C_f n\le G\le n^2$. The estimate
is uniform over deterministic choices of $G$. The same lower bound
holds in mean with a possibly smaller constant.

[EdgePack](../lean/GridH1/EdgePack.lean) uses a second grid $H=N_f n$
with $N_f$ a sufficiently large fixed integer. Between two robust
crossings in the same edge strip, the one-sided rise bound for $z$
forces a site $t=i/H$ with $|nz(t)|\le1$. This proof allows arbitrary
downward jumps. Rank the crossings by the number of such sites strictly
before them, adding one for leaving the left strip and one for entering
the right strip. The rank strictly increases even if the strips overlap.
Indeed, without a change of strip membership, any two crossings must
share a strip since two interior crossings are impossible.

[EdgeOccupation](../lean/GridH1/EdgeOccupation.lean) bounds the sites
for each ordered pair of knots and pair of endpoint counts. The first
knot selects the edge. On the positive interval the auxiliary clock
agrees with the CDF. A Poisson increment over $j$ auxiliary cells has
largest atom $O_f(j^{-1/2})$.
[FastHits](../lean/GridH1/FastHits.lean) uses this estimate on shorter
windows to save half the logarithm. Let $D$ be the span in auxiliary
cells, $k=\lceil9\log_2 n\rceil$ and $L=\lfloor D/k\rfloor$ for $n>1$.
Given the site of a specified hit, the expected number of hits in the
next $L$ cells is at most $t/4$ for $t=O_f(1+\sqrt L)$. This follows
by summing the atom bound, since the rank event depends only on the past.

If the span is less than $b(L+1)$, the probability of more than $qt$
hits is at most $4^b2^{-q}$. To see the induction, locate hit
$(q-1)t+1$. If at least $L+1$ cells remain, the first $(q-1)t+1$
hits fit in the prefix with one block removed. Otherwise the last $t$
hits must arrive in the next $L$ cells, which costs a factor of $1/4$
by Markov's inequality. The two terms sum to the claimed bound.
Taking $b=k$ and $q=3k$ gives failure probability at most $2^{-k}$.
For $D<k$ the deterministic cap $D+1$ suffices. Together these give
$O_f(1+\sqrt{kD})$ visits, enough for the polynomial union over lines
and conditioning on sample size. Here $D=O_f(n/\sqrt G)$.

For fixed $1<p<2$ this improves both previous lower exponents.
The conjectured exponent $4/15+p/5$ exceeds $1/6+p/4$ by $(2-p)/20$.
At $p=4/3$ the lower bound is $\sqrt n/\sqrt{1+\log n}$ and the strictly
positive case has mean upper bound of order at most $n^{8/15}$.

### Which bin lengths remain difficult?

The Lean lemma `pair_bound_adaptive` also allows width $w$ whenever
$w d\ge 48M/(G|a|)$ for a bin of length $d$. Indeed, if both crossings
are interior, both distances from the intervening site to the endpoints
are at least $w$, and the larger is at least $d/2$. For $d\le 2w$
the two strips already cover the bin. The packing theorem uses the
length condition only for bins longer than $2w$.

The critical physical width is $n^{-1/5}G^{-2/5}$. The identity
$J\sqrt{n\cdot n^{-1/5}G^{-2/5}}=n^{2/3}$ for $J=n^{4/15}G^{1/5}$
explains the choice of widths in the two-scale argument below.

### Counting bins whose heights lie near rational values

**Proved in Lean.** Choose an exact fit for which every adjacent merge
strictly increases loss. We can choose one attaining the least occupied count by
[min_strict](../lean/GridH1/StrictChain.lean). Write $H_i$ for fitted
heights in density units and $\nu=n/G$. On $I=[l,r]$ put
$$
 V=\int_I |f'|,\qquad E=V-|f(r)-f(l)|.
$$
Thus $E=0$ on a monotone interval of either orientation. Count any set
of $M$ bins contained in $I$ for which
$$
 |H_i-p/(\nu q)|\le v/2,\qquad R\le q<2R
$$
for integers $p\ge0,q>0$ which may depend on the bin. For $R>0,v\ge0$,
[band_card_cube](../lean/GridH1/RunCount.lean) gives
$$
 2V+v<\frac1{4\nu R^2}
 \quad\Longrightarrow\quad
 (M-1)^3\le 27 nG |I|^2(v+2E).
$$
In particular a right side below one allows at most one such bin.
The bound also controls the number of jumps from the first selected
bin to the last, counting every intervening bin. The fitted oscillation
on this whole run is at most $v+E$.

Here is the argument. Write $F_i$ for the true average density on bin
$i$ and choose an interior point $u_i$ with $f(u_i)=F_i$. The merge
inequality gives $|\Delta H-\Delta F|\le |\Delta F|$ on each pair.
[RunHeights](../lean/GridH1/RunHeights.lean) sums this bound between
mean-value points. Any two heights in $I$ differ by at most $2V$.
Distinct rational centers are separated by more than $1/(4\nu R^2)$,
so the end heights differ by at most $v$.

For the direction of the net change of $f$ on $I$, the total fitted
movement against this direction is at most twice the corresponding
movement of $f$, hence at most $E$. Movement along the direction is
therefore at most $v+E$. This gives the oscillation bound and a total
fitted variation bound of $v+2E$ on the run.

With consecutive widths $a,b$ in cells, strictness gives
$\nu ab|\Delta H|\ge1$ by integrality. For any $L>0$ this implies
$1\le (a+b)/L+\nu L^2|\Delta H|$. Summing over $d>0$ jumps gives
$d\le 2D/L+\nu L^2(v+2E)$ where $D$ is the run width in cells.
Taking $L=3D/d$ and using $D\le G|I|$ proves the cubic bound.

### Crossings in a family of rational bands

**Proved in Lean.** For every nonuniform $H^1$ density, fix a
deterministic grid $C_f n\le G\le n^2$ and a deterministic $D\ge1$.
Write
$$
 J=n^{4/15}G^{1/5},\qquad
 z=\frac{D^2}{1+\log n}\,n^{-1/5}G^{-2/5},\qquad
 H=\sqrt{(1+\log n)n/\sqrt G}.
$$
[grid_middle_alternative](../lean/GridH1/BandCrossings.lean) proves
that with probability tending to one at least one of the following holds.

1. The least occupied count is at least $c_f J/D$.
2. One strict least-count fit has a set $U$ of at least $\alpha_f n^{2/3}$
   distinct robust crossings of margin $\beta_f/n$, all assigned to
   occupied bins with lengths $2L_f z<d<2L_f/(Gz)$. The same set
   satisfies both bounds below for every finite family of valid bands.

All positive constants depend only on the density. The probability
estimate is uniform in deterministic $G,D$. The family of bands can be
chosen after the fit and the crossings. For each window $b=(I,R,v)$
use the separation condition above and count only bins contained in $I$.
Let $T$ be the union of these sets of bins. Define
$$
 B=\sum_b\left(1+[27nG|I|^2(v+2E_I)]^{1/3}\right).
$$
If $k(x)$ denotes the bin assigned to crossing $x$, then
$$
 \#\{x\in U:k(x)\in T\}\le K_f H B,\qquad
 |U|\le K_f H\big(B+\#(k(U)\setminus T)\big).
$$
The second inequality counts distinct uncovered bins. The first
uses the [union bound on bin counts](../lean/GridH1/BandCover.lean)
and a single occupation event uniform over bin subsets. Overlap is allowed.

The [two-width proof](../lean/GridH1/EdgeLower.lean) uses strips of
width $L_f z$ outside the intermediate range and $L_f/\sqrt G$ for
arbitrary subsets. The narrow estimate costs at most
$K_f\sqrt{(1+\log n)nz}=K_f D n^{2/3}/J$ crossings per bin.
Even if $nz<1$, the deterministic cap on the number of auxiliary sites
suffices since $(1+\log n)nz\ge1$. When the first alternative fails,
the narrow estimate spends at most half the original crossing supply.

Taking $D=1$ tests the full conjectured order. At $G=n^{4/3}$ the
intermediate lengths then run from $2L_f n^{-11/15}/(1+\log n)$
to $2L_f n^{-3/5}(1+\log n)$. Failure at the $n^{8/15}$ threshold
requires $B+\#(k(U)\setminus T)\gtrsim_f\sqrt{n/(1+\log n)}$
for every such family. Taking $D=\sqrt{1+\log n}$ narrows the length
range by removing the logarithms at the two ends.

**Open.** The second alternative has not been excluded. The cubic
cost can exceed the actual number of bins and the union may leave
many bins uncovered. The unconditional lower exponent is unchanged.

### Critical-width visits away from rational rates

**Proved in Lean.** This argument counts small-drift grid sites, separately
from the crossing argument above. Put $\nu=n/G$, $q=(G^3/n)^{1/5}$,
$J=n^{4/15}G^{1/5}$ and $H=\sqrt{\nu q}$. For fixed $D\ge1$,
nonzero local slope $a$ and clock threshold $S_0\ge1$,
[arithmetic_scale](../lean/GridH1/ArithmeticScale.lean) gives a constant
$B_0$ such that for large $n$ and $n^3\le G^4,\ G\le n^2$ we can take
$$
Q=\lceil B_0 q\rceil\le G,\qquad h=\sqrt{\nu/Q},\qquad
hQ=\sqrt{\nu Q}\ge\max(32,S_0,4DH).
$$
Here $h\le1/4$, $h\sqrt{Q/\nu}=1$ and
$h\le |a|nQ^2/(4G^2)$. The identity $q^5=G^3/n$ makes the
last inequality possible at a constant multiple of $q$.

A bin with empirical count per grid cell $u$ is resonant if some
positive integers $p,r$ satisfy
$$
r\le4/h,\qquad |ur-p|<32/(rhQ).
$$
For $R\le r<2R$ dyadic, the fitted density $u/\nu$ is then within
$32/(\nu R^2 hQ)$ of $p/(\nu r)$ by
[bad_band](../lean/GridH1/ArithmeticPath.lean).

For a fixed admissible clock and either slope sign, the
[point hitting estimate](../lean/GridH1/PointHit.lean) and
[arithmetic reward](../lean/GridH1/ArithmeticReward.lean) give a common
$c_*>1$ for all nonresonant rates. In every safe bin where the clock
agrees with the target, each direction has at most $Qt$ eligible
starts, except on an event of probability at most
$$
M\sqrt n\,2Q(G+1)^2(n+1)c_*^{-t}.
$$
The [tail bound](../lean/GridH1/ArithmeticTail.lean) already includes
the choice of bin and observed count. Taking
$t=\lceil10\log n/\log c_*\rceil$ makes this at most $\varepsilon$
for $n\ge24M/\varepsilon$ by arithmetic_slack.

Under the local slope supply, clock agreement and fit hypotheses of
[FewVisits.critical](../lean/GridH1/ArithmeticPath.lean), including
no adjacent empty bins, write $m$ for the occupied count and $Z$ for
the number of slope sites at radius $4DH$ in resonant occupied bins.
On the visit event,
$$
cDqJ\le (16Dq+2Q)m+Z+(2t+6)Q(2m+1)+2Qn\,\mathrm{loss}.
$$

**Consequence on paper.** If $Z+2Qn\,\mathrm{loss}\le cDqJ/2$, this
gives $m\gtrsim J/(1+\log n)$ for large $n$. At $G=n^{4/3}$,
$q=n^{3/5}$ and $J=n^{8/15}$. To reach the sharp order this way,
the three-band argument below controls the resonant sites and replaces
the worst-case logarithmic allowance by a bound on total visits.

### Counting resonant bins by variation and the limit of that count

**Proved in Lean.** For a strict grid fit, fix an interval $[l,r]$ and
write $V=\int_l^r |g|$, $E=V-|f(r)-f(l)|$, $\nu=n/G$. For any $R>0$
and $0\le v\le 1/(8\nu R^2)$, the number of whole bins in the interval
with fitted height within $v/2$ of some $p/(\nu d)$, $R\le d<2R$, is
at most
$$
B_R(L)=2G(r-l)/L+2\nu L^2 E+(1+16\nu R^2 V)(1+\nu L^2 v)
$$
for every $L>0$ in grid cells. Here strict means no adjacent pair
can be merged at equal loss.

[variation_band_count](../lean/GridH1/VariationBands.lean) groups
selected bins by the accumulated variation at their mean-value points.
Within a group the variation span is less than $1/(16\nu R^2)$.
The rational separation argument identifies a single center there.
The width charges telescope across groups, as do the charges for
reversals, since $x\mapsto\int_l^x |g|-|f(x)-f(l)|$ is nondecreasing
and its increments dominate the corresponding reversal costs.

For $hQ\ge512$ take $v=64/(\nu R^2 hQ)$. The stronger threshold is
available by taking $S_0\ge512$ above. For $2^k>4/h$ and any $U\ge0$,
[resonant_sites_le](../lean/GridH1/Resonance.lean) gives
$$
Z\le Z_{>U}+U\sum_{j=0}^{k-1} B_{2^j}(L_j),
$$
where $Z_{>U}$ counts all slope sites in resonant bins carrying more
than $U$ such sites. The $L_j$ can be chosen separately.

**Obstruction proved in Lean.** For $h\le CnQ^2/G^2$, $C>0$,
[resonanceCost_floor](../lean/GridH1/Resonance.lean) gives
$$
C(Q B_R(L))^3\ge 27\cdot1024\,G^3(r-l)^2V .
$$
Indeed $B_R(L)\ge 2x+y$ for $x=G(r-l)/L$ and
$y=1024\nu L^2 V/(hQ)$. Apply $(2x+y)^3\ge27x^2y$.
This is a lower bound on the **estimate**, with no lower bound
implied for the actual resonant count.

**Implication on paper.** On a fixed interval of positive variation,
even one term with $U=Q$ costs at least a constant times $G$.
At $G=n^{4/3}$ the supply $qJ=n^{17/15}$ is smaller by $n^{1/5}$.
Varying $Q$ cannot fix this comparison. A useful refinement would
charge visits jointly over runs near a single center, exploiting the
fact that the fitted lines in that run come from one sample path.

### One chord for a whole run

**Proved in Lean.** Take a run of complete bins between knots $l,r$
inside a fixed positive spot. Write $P$ for the fitted density,
$F_P$ for its integral from zero and $C$ for the chord through
the empirical CDF values at $l,r$. If the oscillation of $P$ on the
open run is at most $\delta$, then
$$
|C(x)-F_P(x)|\le\delta\min(x-l,r-x),\qquad l\le x\le r.
$$
The chord slope averages $P$ over the run. Integrating the difference
from either endpoint gives [run_chord_error](../lean/GridH1/RunEdges.lean).
In particular when $n\delta w\le b$, every site within $w$ of either
end with $|d|\le b$ is within $2b$ in count units of this single line.

For each deterministic $G\le n^2$, $b>0$ and $w>0$,
[run_edges_probability](../lean/GridH1/RunEdges.lean) bounds the
number of such sites by $2K$ with high probability, simultaneously
for every partition and qualifying run. Here $K$ is the
[edgeBudget](../lean/GridH1/EdgeOccupation.lean) at diameter
$\lceil2wG\rceil$, radius $2b$ and logarithmic tail parameter.
Only local positivity is needed. The event can depend on $G,w,b$.
For endpoint bins in a common denominator band with the separation
condition of RunPoints.band_run, RunEdges.band uses
$\delta=v+E$ where $E$ is the target variation lost to reversals
between the two mean-value points. Intermediate bins need not belong
to that band.

For densities bounded away from zero,
[block_edges_probability](../lean/GridH1/RunBlocks.lean) combines this
with [visited_uniform](../lean/GridH1/UniformCells.lean). With failure
probability at most $\varepsilon$, one may select one run per dyadic
cell of width $d_0$ visited by a positive left knot, or skip the cell.
The union of selected end sites has size at most
$$
(2D_f/\varepsilon)K\sqrt{T/d_0},\qquad T=n^{1/3},
$$
provided $2T\le G\le n^2$ and $n\lambda d_0\ge2$ for a density lower
bound $\lambda>0$. The choices can depend on the sample and fit.
The cell merely indexes the selection. A bounded number of runs per
cell costs the corresponding constant by repeating the estimate.

**Scale test on paper.** At $G\asymp n^{4/3}$ take $b\asymp n^{2/15}$,
$d_0\asymp n^{-3/5}$ and $w=n^{-13/20}$. The smallest center spacing
at critical walk width is of order $1/q=n^{-3/5}$ in density units.
The block width can be a small constant times that scale on a patch
with bounded derivative. The edge condition allows
$\delta\lesssim b/(nw)\asymp n^{-13/60}$, so even oscillation of order
$d_0$ suffices. Expanding the budget gives
$$
K=O\big(bG\sqrt{w\log n/n}\big),\qquad
\frac{K\sqrt{T/d_0}}{qJ}
=O\big(\sqrt{(w/d_0)\log n}\big)
=O\big(n^{-1/40}\sqrt{\log n}\big).
$$
Here $qJ=bG/T$ up to constants. This saving concerns the selected
ends only. It does not require a count of the bins within a run.

### Interior exclusion for either slope sign

**Proved in Lean.** On a run $[L,R]$ of complete bins, let $P$ be
the fitted density and $d(x)=n(F_n(x)-\int_0^x P)$ with the left
empirical CDF. Fix $a\ne0$, $w>0$ and put
$$
\delta=|a|w/2048,\qquad d_0=n|a|w^2/32 .
$$
Assume the oscillation of $P$ on $[L,R)$ is at most $\delta$.
At any grid point $t$ at least $w$ from both run ends, suppose
every $[l,r]\subset[L,R]$ containing $[t-w,t+w]$ satisfies
$$
\int_l^r |g-a|\le |a|(r-l)/4,\qquad g=f'.
$$
Then [run_interior](../lean/GridH1/RunInterior.lean) excludes
$$
a(-d(t))>0,\qquad d_0\le |d(t)|\le 2d_0 .
$$
The slope condition permits sign changes. No pointwise lower bound
on the derivative or on the fitted density is required.

**Comparison.** Take the left endpoint of the bin covering $t-w$
and the right endpoint of the bin covering $t+w$, using $R$ when
$t+w=R$. Replace everything between those knots by the two bins
cut at $t$. The old height on each side differs from its outer value
only on a strip of length at most $w$, with integrated error at most
$\delta w$. Write $z=-d(t)/n$, $D=|a|(r-l)$ and let $Y,X$ be the
right-minus-left differences of the target averages and the two
competing empirical heights, respectively. The
[loss comparison](../lean/GridH1/RunCompare.lean) gives
$$
\text{old loss}-\text{new loss}
\ \ge\ 2(Y-X)z-8D\delta w .
$$
The chord estimate gives $|Y-a(r-l)/2|\le D/4$. The competitor
has $|X|\le |a|w/6\le D/12$. Thus the first term is at least
$D|z|/3$, strictly larger than the error. Optimality rules out the cut.

**From a swing to the ends.** Assume $P\le C$ on the run and
$Cn/G\le d_0$. Take a site $x$ in the run within $w$ of a
nonexceptional point of the local Calm certificate. Suppose two
grid points $s\le t$ in $[x-w,x+w]$ satisfy
$$
d(s)>2d_0,\qquad d(t)\le-2d_0 .
$$
Then [RunSwing.edge](../lean/GridH1/RunSwing.lean) proves
$\min(x-L,R-x)<2w$. Otherwise $-d$ can increase by at most
$d_0$ per cell on this window. Its first passage through $d_0$
for $a>0$, or through $-2d_0$ for $a<0$, produces a forbidden
contact. The same nonexceptional point certifies every comparison
interval because it is at most $2w$ from the contact and the
interval has length at least $2w$.

For a separated band run as above, it suffices that $v+E\le\delta$.
With $2n\delta w\le b$, RunPoints.band_swing_selection puts all
such swinging sites with $|d(x)|\le b$ into one EdgeSelection of
width $2w$. The visited-cell bound therefore applies directly to
one such selection per visited cell.

### Probabilistic bound for whole runs

**Proved in Lean.** Fix a positive spot $[A,B]\subset(0,1)$ and
the exceptional set $O$ in the Calm certificate. For deterministic
$1\le G\le n^2$, $Q\ge1$, $2Q/G\le w$, and $H=\sqrt{nQ/G}$
above a spot-dependent constant, let
$$
k=\lceil 9\log(n)/p\rceil,\qquad
K=\operatorname{edgeBudget}(C_f,n,G,\lceil4wG\rceil,
          \operatorname{logBudget}(n),2H)
$$
for fixed $p>0,C_f>0$ from the local clock. With probability tending
to one, [run_visits_probability](../lean/GridH1/RunVisits.lean)
gives the following inequality simultaneously for every exact grid
fit $P$ and every finite family of $m$ qualifying runs of that fit.
The runs can overlap and may be chosen after observing the fit.
If $S$ is the union of their selected grid sites, then
$$
|S|\le m(2K+2Qk)+2Qn\,\mathrm{loss}.
$$
For selections at least $2w$ from both ends one can drop $2K$ by
[run_interiors_probability](../lean/GridH1/SwingLoss.lean).
The event may depend on $G,Q,w,H,O$. Local positivity suffices.

A qualifying run $[L,R]\subset[A,B]$ consists of complete bins.
For some nonzero $a$ satisfying Calm with the given $O$, the fitted
height is bounded above by $C$ and has oscillation at most $\delta$
on $[L,R)$, where
$$
Cn/G\le n|a|w^2/32\le H,\qquad
0\le\delta\le |a|w/2048,\qquad n\delta(R-L)\le H .
$$
Each selected site $x$ lies in the run, has $|d(x)|\le H$, and is
within $w$ of some $y\in[A,B]\setminus O$. These are exactly the
conditions of RunSelection at margin zero. No observed swing is
assumed.

**Proof mechanism.** Use the outer chord in count units. For each
possible pair of endpoints and empirical counts, fix a set of trial
starts at least $2w$ from the ends with a nearby certificate. In each
of the next two $Q$-cell windows require the chord increment to be
within $4H$ of the expected count. This test is deterministic once
the four chord parameters are specified.

* In probability time the two independent Poisson counts have means
  comparable to $H^2$. Their centered increments lie in $(20H,22H)$
  and $(-50H,-48H)$, respectively, with joint probability at least
  $p$ by [clockSwing_chance](../lean/GridH1/ClockSwing.lean).
* At a start within $2H$ of the chord, such increments would force
  a [swing](../lean/GridH1/SwingPath.lean) since the chord differs
  from the cumulative fit by at most $H$ throughout the run.
  RunSwing.edge rules this out. The [repeated trials](../lean/GridMiddle/Trials.lean)
  allow overlapping windows. A successful trial removes all later
  probes starting at least $2Q$ cells after it. The probability of
  more than $2Qk$ probes before removal is at most $(1-p)^k$.
  [SwingTests.interior](../lean/GridH1/SwingRun.lean) applies the
  [simultaneous estimate](../lean/GridH1/SwingTrials.lean) after
  conditioning on the sample size and taking the union over chords.
* If the integrated squared error on the next $2Q$ cells is at most
  $1/n$, Cauchy–Schwarz bounds each fitted increment error by
  $\sqrt2 H$. The two chord endpoint errors add at most $2H$, so
  both tests pass. The other starts belong to one common steep set
  with cardinality at most $2Qn\,\mathrm{loss}$ by
  [tracks_pair and the union argument](../lean/GridH1/SwingLoss.lean).
  This charge is independent of the number of runs.
* The two ends together use one edge estimate at width $2w$.
  This proves the bound without a separate count of nonswinging sites.

### Counting the runs in one denominator band

**Proved in Lean.** Let $d=2^{-N}$ and let $Z$ consist of the visited
cells contained in $[A-d,B+d]$. For each cell $I=[l,r]$ write
$E(I)=\int_l^r |g|-|f(r)-f(l)|$. For sites meeting
[BandSite](../lean/GridH1/BandRuns.lean) in a single band of
denominators $[R,2R)$, take $\eta>0$ and require
$$
2|a|(d+(d+w)/8)+v < 1/(4(n/G)R^2).
$$
Use the preceding mesh, depth and flatness conditions with height
$C+v+\eta$, oscillation $v+\eta$ and length $d$, where $C$ bounds
the selected bin heights. Then band_run_cover gives a cover with
$$
m\le 2|Z|+F,\qquad F=\sum_{I\in Z}\lfloor E(I)/\eta\rfloor .
$$
Group bins by the cell of their left knot. Reserve one label for
the sole possible bin crossing the right boundary. For each remaining
bin with mean value point $u$, use the label
$1+\lfloor E([l,u])/\eta\rfloor$. By [superadditivity](../lean/GridH1/ReversalCells.lean),
two such points with the same label have reversal below $\eta$
between them. Calm bounds the variation across their bins by
$|a|(d+(d+w)/8)$. Thus separation applies to the two outer bins
even if the intervening bins are outside the band.

Under $f\ge\lambda>0$, $T=n^{1/3}\ge2$, $G\ge2T$ and
$n\lambda d\ge2$, [band_visits_probability](../lean/GridH1/BandProbability.lean)
allows $2L_f\sqrt{T/d}/\varepsilon+F$ in place of $m$ in the site
bound with failure probability at most $\varepsilon$ for large $n$.
For fixed $G,N,Q,w,H,O$ this holds simultaneously for all fits and
admissible band parameters. If $g$ has one sign almost everywhere
on $[A-d,B+d]$, extraRuns_zero gives $F=0$.

**Scale test on paper.** At $G\asymp n^{4/3}$ take $Q\asymp n^{3/5}$,
$H\asymp n^{2/15}$ and $w=n^{-13/20}$. The replacement depth
$n|a|w^2/32\asymp n^{-3/10}$ dominates the mesh for bounded $C$.
For the largest denominators $v\asymp n^{-11/15}=o(w)$.
If $m=O_P(n^{7/15})$ as for a bounded number of runs per visited
cell of width $\asymp n^{-3/5}$ under global positivity, and
$\mathrm{loss}=O_P(n^{-2/3})$, then
$$
2mK=O_P(n^{133/120}\sqrt{\log n}),\quad
2mQk=O_P(n^{16/15}\log n),\quad
2Qn\,\mathrm{loss}=O_P(n^{14/15}).
$$
All three are $o_P(n^{17/15})$, the critical site supply.

The largest denominator scale is $R\asymp 1/h\asymp n^{7/15}$
since $h=\sqrt{\nu/Q}$. This gives $1/(\nu R^2)\asymp n^{-3/5}$.
For this $R$, a sufficiently small constant times
$n^{-3/5}$ for $d$ and a sufficiently small constant times $w$ for
$\eta$ meet the spacing and flatness tests for fixed $a\ne0$.
Thus the one-sign case gives the required run count for this band.

### Sign changes and the cost of reversals

**Proved in Lean.** Fix a slightly larger interval $[L,R]$ containing
$[A-d,B+d]$. Suppose $U$ is nondecreasing there and for $x\le y$
$$
|g(y)-g(x)|\le c+U(y)-U(x),\qquad c\ge0.
$$
[extraRuns_increment](../lean/GridH1/ReversalBudget.lean) gives
$$
F\le \frac{2d}{\eta}(|Z|c+U(R)-U(L)).
$$
Indeed on each cell compare $|g|$ with $g$ or $-g$ according to
the sign at the left endpoint. The pointwise difference is at most
twice the increment allowance for that cell. The increments of $U$
sum to at most $U(R)-U(L)$ since the cells have disjoint interiors.
BandVisits.increment uses the same event for the site bound and
$|Z|\le M=L_f\sqrt{T/d}/\varepsilon$.

* For a derivative of bounded variation on the enlarged patch,
  extraRuns_bv takes $c=0$ via Jordan decomposition. The bound is
  uniform over fits and does not require positivity.
* If $|g(y)-g(x)|^p\le V(y)-V(x)$ for an integer $p\ge1$,
  IncrementBound.of_power takes $U=V/c^{p-1}$ for any $c>0$.
  This condition follows on paper from finite $p$-variation by taking
  $V(t)$ to be the supremum of sums of $p$th powers of increments
  over partitions of $[L,t]$ and appending $y$ to a partition ending at $x$.

**Scale calculation on paper.** At the preceding scales $F=O(n^{1/20})$
in the BV case. For fixed finite $p$, take $c=n^{-7/(15p)}$. Under
global positivity the resulting bound is
$$
F=O_P(n^{1/20+(7/15)(1-1/p)}).
$$
This beats $n^{59/120}/\sqrt{\log n}$ for integers $1\le p\le18$.
For any fixed integer $p\ge1$ one can instead take
$w=n^{-3/5-e}$ and $\eta$ a small constant times $w$, where
$0<e<\min(1/15,14/(15p))$. Then $v=o(w)$ and $nw^2\gg n/G$.
The edge budget is $O(n^{2/3-e/2}\sqrt{\log n})$ and
$F=O_P(n^{e+(7/15)(1-1/p)})$. Both $|Z|$ and $F$ therefore have
exponent strictly below $7/15+e/2$, as needed for this band.

**Limitation on paper.** Bounded $g$ alone permits a substantial
charge in *every* cell. Under Lebesgue measure on $[0,1]$, split the
binary digits into successive independent blocks indexed by $j\ge2$
of length $\lceil 2\log_2 j\rceil$. Start at sign $+1$ and flip the
sign whenever a block is all zeros. The flip probabilities satisfy
$1/(2j^2)\le p_j\le1/j^2$, so almost surely only finitely many flips
occur. Let $g$ be the final sign, defined arbitrarily as $+1$ on the
null exceptional set. The primitive of $g$ plus a constant normalizing
its integral to one is an $H^1$ density bounded below by $1/2$
since it is 1-Lipschitz.

On every depth-$N$ cell, block $N+2$ is entirely beyond the fixed
prefix. Its sign factor is independent of the prefix and all other
blocks. Thus the absolute cell average of $g$ is at most
$1-2p_{N+2}$, while $|g|=1$. Hence $E(I)\ge d/(N+2)^2$.
[extraRuns_lower](../lean/GridH1/ReversalBudget.lean) gives
$$
F\ge |Z|\left(\frac{d}{\eta(N+2)^2}-1\right).
$$
At the original scales the multiplier grows at least as fast as
$n^{1/20}/(\log n)^2$. This rules out a uniform power saving from
cellwise cancellation alone. It gives no lower bound on $|Z|$ or
on the number of runs actually required by a fit.

### Charging excursions of the fitted histogram

**Proved in Lean.** Fix the same band parameters, fit and selected
sites $S$. In a cell $z$, take two complete bins $i<j$ containing
certified sites of $S$, with both left knots in the cell. Call $[i,j]$
an excursion if the fitted height has range greater than $v+\eta$
over the whole stretch of bins from $i$ through $j$. Let $D_z$ be
the maximum number of these intervals in order, with the end of one
allowed to be the start of the next. Put $D_S=\sum_{z\in Z}D_z$.

[RunVisits.fitted_sites](../lean/GridH1/FittedRuns.lean) gives
$$
|S|\le (2|Z|+D_S)(2K+2Qk)+2Qn\,\mathrm{loss}.
$$
For a complete bin $i$, use the maximum number of excursions ending
by $i$ as its label. An excursion from $i$ to $j$ strictly increases
this label by appending one interval. Hence all selected bins of
one label span a run with the required oscillation. The sole possible
boundary-crossing bin still gets its own label. This uses only the
existing run event. Under global positivity BandVisits.fitted_sites
replaces $|Z|$ by $M$ on the same event as band_visits_probability.

Two estimates hold simultaneously.
* [fittedCharge_le](../lean/GridH1/FittedRuns.lean) gives $D_S\le F$.
  Each excursion forces a strict increase in the old reversal label
  between its endpoint mean-value points.
* [fittedCharge_le_turns](../lean/GridH1/FittedTurns.lean) gives
  $D_S\le\sum_{z\in Z}\min(U_z,V_z)$. Here $U_z,V_z$ are maximum
  counts of ordered intervals of complete bins with a fitted rise,
  respectively fall, strictly greater than $\eta/2$. Neither depends
  on $S$. Rational separation gives endpoint heights within $v$.
  If a rise exceeds $v+\eta$, the two complementary pieces together
  drop by more than $\eta$, so one drops by more than $\eta/2$.
  The reverse argument covers a large fall. Shrinking each excursion
  to either witness preserves the packing order.

In particular a cell pays zero extra whenever its fitted heights have
no drop above $\eta/2$ or no rise above $\eta/2$. This includes monotone
fits in either direction and permits arbitrary smaller fluctuations
whose cumulative displacement in one direction stays under the threshold.

**Scale calculation on paper.** We can restrict the outstanding problem
to short excursions. Keep $w=n^{-13/20}$ and take a finer dyadic width
$d\asymp n^{-5/8}$ instead of $n^{-3/5}$. This only relaxes spacing
and the chord condition. Under global positivity the visited count is
$O_P(n^{23/48})$, leaving a factor $n^{1/80}/\sqrt{\log n}$ to spare
in the edge term. Only excursions spanning at most $d$ now contribute.
It suffices to show $D_S=o_P(n^{59/120}/\sqrt{\log n})$ at this
width for the relevant sites and fits.

### How large an exceptional interval does a turn require?

**Proved in Lean.** Write $d=2^{-N}$ and put
$$
V_d=|a|\big(d+(d+w)/8\big),\qquad L=2nR(2V_d+v/2).
$$
Each charged excursion forces a pair of adjacent bins $[l,t),[t,r)$
in its cell with $a(P(t)-P(l))<0$, where $P$ denotes the fitted height.
The pair satisfies
$$
L(r-l)>1,\qquad [l-(r-l),r+(r-l)]\cap[A,B]\subset O .
$$
Indeed the rise and fall give an adjacent jump against the slope.
If a Calm witness were in the enlarged interval, Calm.near and
run_mean_gap would force the target bin averages to change in the
direction of $a$. Merge optimality then forbids the fitted jump in
the opposite direction. This is [reverse_isolated](../lean/GridH1/ReverseJump.lean).

Take a rational center $p/(\nu q)$ from the first selected bin,
$q<2R$. At least one member of the pair has a different height $b$.
If its physical length is $s$ and its empirical count is $c$, then
$$
1\le |cq-pGs|=nqs\,|b-p/(\nu q)|.
$$
The determinant is a nonzero integer. The target variation along the
excursion is at most $V_d$ by Calm, so RunPoints.span bounds the
absolute difference by $2V_d+v/2$. This proves the width claim for
that bin and hence for the pair, without a strictness assumption.

Let $Z_*$ be the visited patch cells containing such an interval
$[l,r]$ and within $w$ of a witness in $[A,B]\setminus O$.
The interval test in HoleCell uses only its location, width and the
displayed inclusion, so the candidate cells can be specified before
seeing the fit. [fittedCharge_le_holes](../lean/GridH1/ExcursionHoles.lean)
gives
$$
D_S\le |Z_*|\left\lfloor 2V_d/\eta\right\rfloor .
$$
For the rank bound, measure accumulated target variation from the
larger of $A$ and the cell's left edge. Every excursion consumes
more than $\eta/2$ between the endpoint mean-value points, and
the accumulated variation through the last endpoint is at most $V_d$.

**Scale calculation on paper.** At $d\asymp n^{-5/8}$ and
$w=n^{-13/20}$ we have $L\asymp n^{101/120}$ and
$V_d/\eta=O(n^{1/40})$. Thus
$|Z_*|=o_P(n^{7/15}/\sqrt{\log n})$ suffices. The existing visited
bound alone only gives $O_P(n^{23/48})$.

A deterministic sufficient condition uses the number $N_O(t)$ of
interval components of $O\cap[A,B]$ of length greater than $t$.
Each qualifying pair lies in one component longer than $1/L$.
Since a witness outside the component is within $w$ of the cell,
one of the component's endpoints is within $w$ of the cell too.
When $w\le d$ this gives $|Z_*|=O(N_O(1/L))$ even for dense $O$.
Thus $N_O(t)=O(t^{-\alpha})$ with $0\le\alpha<56/101$ suffices at
the displayed scales.

For the largest band one can reach any $\alpha<5/8$ on paper.
Take $w=n^{-u}$ and $d\asymp n^{-b}$ with $3/5<b<u<2/3$,
$\eta$ a small constant times $w$. Then $L\asymp n^{22/15-b}$,
and the exponent of the charge is at most
$\alpha(22/15-b)+u-b$. The edge budget is
$O(n^{29/30-u/2}\sqrt{\log n})$, so the run exponent must be
strictly below $1/6+u/2$. The visited exponent $1/6+b/2$ already
is. As $b,u$ approach $2/3$ from below, the charge exponent tends
to $4\alpha/5$ and the threshold tends to $1/2$. Strict slack
therefore permits fixed choices of $b,u$ for each such $\alpha$.

### Visits to a sparse family of candidate cells

**Proved in Lean.** Let $f\ge\lambda>0$, $T=n^{1/3}\ge2$, $G\ge T$
and $d=2^{-N}$ with $nd$ above a density-dependent constant. Fix a
deterministic set of depth-$N$ cells occupying at most a fraction
$\mu>0$. [visited_sparse](../lean/GridH1/SparseVisits.lean) gives
an integrable random upper bound on the number of these cells visited
by positive left knots, simultaneously for every exact fit. Its mean is
at most
$$
C_f\left(\sqrt{T/d}\,\mu^{1/8}+1+\log n\right).
$$
The proof transfers the candidate set to probability time at depth
$N+p$, where $2^{-p}\le\lambda$. The share grows by at most a fixed
factor by timeCells_card, and one time cell accounts for at most two
spatial cells. The energy comparison for the fit lets us apply
[visited_in](../lean/GridH1/VisitSmall.lean) to this fixed time set.

Fix $O,w,L$ before sampling. Use as candidates all cells in $[0,1]$
passing HoleCell for this $L$, regardless of the fit. Under the
hypotheses of band_visits_probability and the depth condition above,
[sparse_band_probability and SparseBandVisits.sites](../lean/GridH1/HoleProbability.lean)
give, with failure probability at most $\varepsilon$ for large $n$,
$$
|S|\le \left(2M+W\lfloor 2V_d/\eta\rfloor\right)(2K+2Qk)
       +2Qn\,\mathrm{loss},
\qquad
M=\frac{J_f}{\varepsilon}\sqrt{T/d},\quad
W=\frac{F_f}{\varepsilon}\left(\sqrt{T/d}\,\mu^{1/8}+1+\log n\right).
$$
This holds for all certified site sets, fits and admissible bands with
$2nR(2V_d+v/2)\le L$ on the same event. It bounds each band separately.

**Endpoint covers.** Enclose each exceptional interval longer than
$1/L$ in its component of $O\cap[A,B]$. Suppose a finite set $E$
approximates both endpoints of every such component within $d$.
For $w\le d$, a candidate cell has an endpoint of the enclosing
component within $w$, hence a point of $E$ within $2d$. At most six
depth-$N$ cells can lie this close to a given point.
HoleNet.card and HoleNet.share formalize the bound $\mu=6d|E|$
when $E$ is nonempty. If there are no candidates, the charge vanishes.
This also works with a cover much smaller than the list of endpoints.

**Largest band at $G\asymp n^{4/3}$, on paper.** Suppose
$N_O(t)=O(t^{-\alpha})$ for some $0\le\alpha<5/6$.
Using the endpoints themselves, $\mu=O(n^{\alpha(22/15-b)-b})$.
The polynomial exponent of the main term in the extra charge is now
$$
\frac16+\frac b2+\frac{\alpha(22/15-b)-b}{8}+u-b.
$$
The additive logarithmic term costs $O(n^{u-b}\log n)$.
[sparse_exponents](../lean/GridH1/HoleProbability.lean) proves the
main exponent is strictly below $1/6+u/2$ for some $3/5<b<u<2/3$
if and only if $\alpha<5/6$. One choice is
$\delta=(2/3-4\alpha/5)/24$, $b=2/3-2\delta$, $u=2/3-\delta$.
The equivalence is for these exponent inequalities only.
The same calculation works with a bound on the size of the endpoint
cover at the chosen scales.

**Logarithmic refinement on paper.** At exponent $5/6$ suppose
$N_O(t)=O(t^{-5/6}(\log(1/t))^{-\beta})$ with $\beta>49/6$.
Take $w=c n^{-2/3}$ with $c$ sufficiently large for the mesh condition,
$d\asymp w(\log n)^p$ and $\eta$ a sufficiently small fixed multiple of
$w$. Here $p>1$ and $4+25p/6<\beta$. Then
$L\asymp n^{4/5}(\log n)^p$ and
$\mu=O((\log n)^{p/6-\beta})$.
Relative to the site supply $n^{17/15}$, the ordinary edge term is
$O_P((\log n)^{(1-p)/2})$ and the main extra edge term is
$O_P((\log n)^{(1+p)/2+p/48-\beta/8})$. Both vanish.
The additive $1+\log n$ term, the trial term and the loss term retain
polynomial slack under the same loss assumption as above.

### Short reverse jumps at a finer resolution

**Proved in Lean.** We can replace the minimum interval length from
the determinant calculation with a freely chosen fine cell width
$t=2^{-M}\le d=2^{-N}$. For a coarse cell $z$, let $F_z$ be the
number of its fine cells visited by positive knots, and let
$E_z=\int_z g^2$. Mark all coarse cells passing HoleCell at $L=1/t$
and all cells with $E_z>D$ for a deterministic $D>0$. The latter
family has cardinality at most $\int_0^1 g^2/D$ by disjointness.

Suppose an unmarked cell contains an excursion. Every adjacent jump
against the slope inside that excursion has combined bin width at
most $t$, by reverse_isolated and the nearby witness. For every
$c>0$, [FittedExcursion.short_cost](../lean/GridH1/ShortJumps.lean)
gives
$$
c\eta/2 < 3c^2tF_z+E_z .
$$
Take the rise or fall against the slope of size greater than $\eta/2$.
Across each contributing step between mean-value points $u_i,u_{i+1}$,
the merge inequality and Cauchy–Schwarz give
$$
c|\Delta H_i|\le 2c|f(u_{i+1})-f(u_i)|
 \le c^2(u_{i+1}-u_i)+\int_{u_i}^{u_{i+1}}g^2 .
$$
Those intervals have disjoint interiors. Each lies in the fine cell
of the shared knot enlarged by $t$ on either side. In Lean a sum of
clipped linear functions measures the length in those enlarged cells.
Its increments dominate the contributing lengths and its total
increase is at most $3tF_z$, regardless of how many knots use a cell.

Put $c=4D/\eta$. An unmarked cell with an excursion must have
$1<48DtF_z/\eta^2$. If $W$ counts visited marked cells and $Y$
counts all visited fine cells, [fittedCharge_split](../lean/GridH1/JumpSplit.lean)
therefore gives
$$
D_S\le \lfloor 2V_d/\eta\rfloor\left(W+\frac{48Dt}{\eta^2}Y\right).
$$
The deterministic split uses no global lower bound on the density.

Under global positivity and the previous band assumptions with $nt$
above a density-dependent constant, [jump_visits_probability and
JumpVisits.sites](../lean/GridH1/JumpProbability.lean) combine all
three visit estimates on one event. For fixed failure probability
and a deterministic marked share bound $\mu>0$, the costs are
$$
|Z|\lesssim\sqrt{T/d},\qquad
W\lesssim\sqrt{T/d}\,\mu^{1/8}+1+\log n,\qquad
Y\lesssim\sqrt{T/t}.
$$
Here the constants may depend on the density, spot and failure
probability. The event works for every exact fit and all qualifying
bands at the fixed resolutions, window, drift threshold and exceptional
set. It is uniform over site selections within each band.

**Scale calculation on paper.** At $G\asymp n^{4/3}$ in the largest
band, assume $N_O(t)=O(t^{-\alpha})$ for any fixed $0\le\alpha<1$.
Write $d\asymp n^{-b}$, $w=n^{-u}$, $t\asymp n^{-s}$,
$D=d n^\kappa$, and take $\eta$ a small constant times $w$.
The endpoint cover and the energy bound allow
$\mu=O(n^{\alpha s-b}+n^{-\kappa})$. Take
$$
\delta=(1-\alpha)/100,\quad b=5/8,\quad
u=b+\delta,\quad s=b+16\delta,\quad \kappa=5\delta .
$$
Then $\alpha s-b\le-\kappa$. Including the rank factor, the two main
extra run exponents are
$$
1/6+b/2-\kappa/8+(u-b),\qquad
1/6+s/2+\kappa-b-s+2u+(u-b).
$$
Both are strictly below $1/6+u/2$, with margins $\delta/8$ and
$\delta/2$ respectively. [jump_exponents](../lean/GridH1/JumpProbability.lean)
checks feasibility of these inequalities in Lean. The additive log
term costs $O(n^\delta\log n)$. Thus the single-band comparison
has polynomial slack for every such $\alpha$.

**At the limiting power, on paper.** Suppose
$N_O(t)=O(t^{-1}(\log(1/t))^{-\beta})$ with $\beta>34$. Set
$\ell=\log n$, $w=n^{-5/8}$, $d\asymp w\ell^p$,
$t\asymp w\ell^{-x}$ and $D=d\ell^\kappa$. The marked share is
$O(\ell^{p+x-\beta}+\ell^{-\kappa})$. Choose
$$
p>1,\qquad \kappa>4(1+p),\qquad x>4p+2\kappa+1,\qquad
p+x+\kappa<\beta .
$$
The limiting choices are $p=1,\kappa=8,x=21$.
After division by the site supply, the ordinary edge term and the two
main extra edge terms have log exponents $(1-p)/2$,
$(1+p)/2-\kappa/8$ and $1/2+2p+\kappa-x/2$. All are negative.
This is a sufficient condition using the earlier worst-case edge budget.

### Summing edge costs over the occupied tree

**Proved in Lean.** [marked_leaves](../lean/GridH1/MarkedLeaves.lean)
allows a real mark $Y_I$ for every leaf of a fixed dyadic time grid.
It must be measurable from that leaf's Poisson increments and satisfy
$\mathbb E_{\rm Pois}\exp Y_I\le3$. After transfer to the sample,
simultaneously for every subset $\mathcal A$ of leaves,
$$
\sum_{I\in\mathcal A}Y_I
  \le 2\,\mathrm{nodes}(\mathcal A)+Z_n,\qquad
Z_n\ge0,\qquad \mathbb E Z_n=O(1+\log n).
$$
Here nodes counts distinct leaves and all their distinct ancestors.
The proof inserts $\exp Y_I$ into [treeSum](../lean/GridCounts/Tree.lean)
with node weight $\exp(-2)$. It does not require the selected subset
to be independent of the marks.

**Largest band proved in Lean without a sparsity rate.**
[largest_band_probability](../lean/GridH1/LargestBand.lean) assumes
global positivity, a fixed interior spot, a fixed nonzero slope $a$
and a fixed Calm certificate with exceptional set $O$. Fix a height
ceiling $C\ge0$ and a constant $K>0$. Take
$$
 n^{4/3}/K\le G\le K n^{4/3},\qquad
 n^{3/5}/K\le Q\le K n^{3/5},\qquad
 H=\sqrt{nQ/G},\qquad w=n^{-5/8}.
$$
For $0<R\le K n^{7/15}$ and $0\le v\le K n^{-11/15}$ the number of
[BandSite](../lean/GridH1/BandRuns.lean) sites is $o_P(n^{17/15})$.
Precisely, for every $\delta,\varepsilon>0$, for all sufficiently
large $n$, each deterministic choice of these parameters has failure
probability at most $\varepsilon$ for the bound $\delta n^{17/15}$.
The bound holds jointly over all grid minimizers, grid sequences and
certified site sets for that choice. The threshold for $n$ can depend
on the fixed certificate. No growth or measurability condition on $O$
is needed.

1. **A local mark (Lean).** Write $R_0=3H$ in counts and
   $r=R_0/\sqrt n$. On $I=(a,a+h]\subseteq(0,1]$ consider the time
   spent in the closed tube
   $|N_{<s}-ns-\sqrt n\,v(s)|\le R_0$ for any curve of energy at
   most one on $I$. For $1\le R_0<\sqrt{nh}$,
   [local_occupation_mean](../lean/GridH1/LocalOccupation.lean)
   constructs a nonnegative mark $Q_I$ measurable from the Poisson
   increments on $I$, with $\mathbb E_{\rm Pois}Q_I\le K$ for an
   absolute $K\ge1$. The time is at most $Q_I r\sqrt h$ simultaneously
   for all such curves, almost surely on distinct samples of size $n$.
   The moment bound is unconditional. Rescaling by $h$ in time and
   $\sqrt h$ in height preserves the energy bound. A vertical shift
   absorbs the initial count. The full-set mesh envelope applies at
   mesh $1/\sqrt{nh}$ and radius $R_0/\sqrt{nh}$.

2. **Exponential moment and tree (Lean).** The formal proof uses
   dyadic subdivision in place of the earlier
   [prefix_geometric](../lean/GridH1/PrefixTail.lean) stopping argument.
   Set $C=K e^{24}$. If $R_0\ge\sqrt{nh}$ take $Y_I=1$, since
   $h\le r\sqrt h$. Otherwise, with child marks $L,U$ on the two
   halves, take
   $$
   Y_I=\min\{Q_I/C,\tfrac34(L+U)\}.
   $$
   Subdivision terminates because $R_0\ge1$. Both entries bound the
   tube time in units of $C r\sqrt h$ by restriction of the curve
   and $1/\sqrt2\le3/4$. For $Y_I\le24$ we have
   $e^{Y_I}-1\le Y_I e^{24}\le Q_I/K$. Otherwise
   $L+U-Y_I\ge Y_I/3>8$, so $e^{Y_I}\le e^L e^U/9$.
   Independence of the halves gives
   $\mathbb E e^{Y_I}\le 1+1+3^2/9=3$ by induction.
   [local_occupation_exp](../lean/GridH1/OccupationMoment.lean)
   proves this without taking a measurable supremum over curves.

   On dyadic leaves of length $b\asymp w$,
   [occupation_tree](../lean/GridH1/OccupationTree.lean) applies the
   marked tree bound and transfers to the fixed sample. Almost surely,
   for every selection $\mathcal A$ and every choice of a unit-energy
   curve on each selected leaf, total tube time is at most
   $C r\sqrt b\,(2\,\mathrm{nodes}(\mathcal A)+Z_n)$ with the
   mean bound above. The grid depth and radius are deterministic.

3. **From grid sites to volume (Lean).** Let $\lambda>0$ be a density
   floor and $\delta=\lambda/G$. For the true CDF $F$ and integral
   $\widehat F_P$ of the fitted histogram, use
   $v(s)=\sqrt n(\widehat F_P(F^{-1}(s))-s)$.
   [fitted_drift_curve](../lean/GridH1/FittedTube.lean) bounds its energy by
   $n\,\mathrm{loss}/\lambda$. At $s=F(x)$ the fitted drift equals
   $(N_{<s}-ns)-\sqrt n\,v(s)$. The grid competitor gives a common
   energy budget $D$ with $\mathbb E D=O(T)$ for all minimizers.

   Use only $(s,s+\delta]$ for each selected site $x=i/G$, $i<G$.
   These intervals are disjoint by the density floor. At most $D$
   fail unit energy and at most $n/H$ have a count increment above
   $H$. On the rest, assuming $n\delta\le H$ and $H\ge1$, both
   count and centering increments lie in $[0,H]$, so their difference
   has magnitude at most $H$. The curve moves by at most
   $\sqrt{n\delta}\le H$ in counts. Initial drift of magnitude at most
   $H$ therefore puts the whole interval inside the closed $3H$ tube.

   [SeparatedTimes.volume_bound](../lean/GridH1/GridTube.lean)
   charges all dyadic leaves failing unit energy by their total volume,
   at most $Db$. No boundary correction is needed for a short interval
   crossing leaves. The total discarded volume is at most
   $Db+(D+n/H)\delta$, or $o_P(HG/T)$ sites at the stated scales.

4. **Counting ancestors.** For $m$ nonempty runs, take the leaves meeting
   retained edge cells. They are within $O(w)$ in probability time
   of a positive knot at a run end. Both endpoints belong to
   $\mathrm{posKnots}$ since the patch is interior and every knot
   below one is the left endpoint of its covering bin. There are
   $O(m)$ such leaves.
   Through depth corresponding to width $d\ge w$, each ancestor
   lies a bounded number of cells from a cell containing a knot.
   [nodes_near_le](../lean/GridH1/VisitCells.lean) proves the counting
   step given leaf-index distance at most $c$ from a knot. Skipping
   $j$ fine levels costs $j|\mathcal A|$, and each coarser level
   costs at most $2c+1$ times its number of occupied knot cells.
   The bound [curve_cells_all](../lean/GridH1/VisitCells.lean)
   summed geometrically gives $O_P(\sqrt{T/d})$ ancestors there
   uniformly over fits. The remaining levels cost
   $O(m(1+\log(d/w)))$.
   [occupation_near_knots](../lean/GridH1/OccupationTree.lean) combines
   these estimates under PosDens and the dyadic Scales hypotheses,
   given a measurable nonnegative energy budget with mean $O(T)$.
   At depth $N$, skipping $j$ fine levels, it replaces the tree
   factor in step 2 by $2j|\mathcal A|+Z$ with
   $\mathbb E Z=O(1+\log n+(2c+1)\sqrt{T\,2^{(N+1-j)_+}})$.

   [grid_tube_near_knots](../lean/GridH1/FittedTube.lean) applies this
   to all minimizers and all subsets of grid sites within distance $a$
   of selected positive knots. For a density ceiling $M$ on $[0,1]$,
   $Ma+\delta\le cb$ guarantees the index distance bound. Each anchor
   contributes at most $2c+1$ possible leaves. The result assumes
   $T=n^{1/3}\ge2$, $G\ge T$, $nb\ge2$, $H\ge1$ and $n\delta\le H$.
   [grid_tube_runs](../lean/GridH1/TubeRuns.lean) takes $a=2w$,
   uses at most two anchors per run and adds the RunInteriors bound.
   It charges the common random remainder only once.

   Thus the edge sites, relative to $HG/T$,
   cost at most
   $$
   O_P\!\left(\sqrt{w/T}\left[
      \sqrt{T/d}+m(1+\log(d/w))+1+\log n\right]\right)+o_P(1).
   $$
   Equivalently the random terms from the tree and ancestor
   envelopes are uniform additive bounds, and the coefficient
   of $m$ is deterministic. This argument counts the union of
   sites once even if their edge windows overlap.

5. **Choose fixed ratios for each error tolerance (Lean).**
   Let $U=\sqrt{T/w}=n^{23/48}$. First choose the number $j$ of
   fine tree levels so that the mean coarse cost divided by $U$ is
   small. Its scale is $O(2^{-j/2})+O((1+\log n)/U)$.
   [tree_cut](../lean/GridH1/LargestCosts.lean) then fixes $\rho>0$
   small enough that the charge for $m\le\rho U$ runs is affordable.

   [few_band_runs](../lean/GridH1/FewBandRuns.lean) proves this run
   bound with arbitrarily high probability. Set $\eta=ew$ with
   $e=|a|/4096$. Use coarse and fine spatial widths in
   $[L^2w,2L^2w]$ and $[b^2w,2b^2w]$, and energy cutoff $Dw$.
   Here $b$ is a fixed ratio, independent of the time leaf width
   in steps 2–4. [band_ratios](../lean/GridH1/BandRatios.lean)
   first chooses $L$ large for the ordinary run count. The excursion
   rank cap is now bounded by a constant depending on $L,a,e$.
   Choose the marked share $\mu$ small for the eighth-root term,
   then $D$ large to put the energy cells within half that share,
   then $b$ small for the short-jump cost, proportional to $Db/e^2$
   before the rank factor. These choices are fixed before taking $n$
   large. The tree cut and spatial resolutions can be chosen independently.

   The remaining half of the share follows from
   [holes_vanish](../lean/GridH1/BandHoles.lean). Each candidate cell
   contains an open interval of length greater than the fine width in
   $V=\operatorname{int}(O\cap[A,B])$. These intervals are disjoint.
   Given any desired volume error, choose a compact subset of $V$
   leaving less than that error. Its distance from the complement
   of $V$ is positive when nonempty. Every candidate interval lies
   within one coarse width plus $w$ of a point outside $O$, so
   eventually all intervals miss the compact subset. Their total
   length tends to zero. The ratio of coarse to fine width is bounded,
   giving the required vanishing share, with no component count.

6. **Assemble the probability bound (Lean).**
   [LargestScale](../lean/GridH1/LargestScale.lean) verifies the spacing,
   mesh, depth, flatness and chord conditions using $x=n^{1/240}$.
   [site_cost](../lean/GridH1/LargestCosts.lean) uses the loose bounds
   $Q\le x^{145}$ and $k\le x^2$ for the interior trial count.
   After conversion to site counts, the discard and interior costs
   are $O_P(x^{263})$ against the target $x^{272}$. The leading tree
   coefficient can be made arbitrarily small by step 5.
   [largest_scale_probability](../lean/GridH1/LargestBand.lean)
   assigns one quarter of the failure probability each to the run
   cover, the interior estimate and the two Markov bounds for energy
   and tree occupation. The public theorem converts back to powers of $n$.

### Three groups cover the bounded resonances

**Deterministic reduction proved in Lean.** Put $x=n^{1/240}$, so
$G\asymp x^{320}$, $Q\asymp x^{144}$, $\nu=n/G\asymp x^{-80}$,
$h=\sqrt{\nu/Q}\asymp x^{-112}$ and $hQ=H\asymp x^{32}$.
[three_bands](../lean/GridH1/ThreeBands.lean) treats every
[BadHeight](../lean/GridFine/Heights.lean) rate $u$ with $u/\nu\le K$,
where $K\ge1$ also absorbs the scale constants. Its witness satisfies
$$
  1\le p,\quad 1\le r\le4/h,\quad |ur-p|<32/(rhQ).
$$
Thus $ur\ge1/2$ eventually and $r\ge x^{80}/(2K^2)$.
The error in density units is at most $32/(\nu r^2hQ)$.
For any $R\ge r$ the multiplier $\lceil R/r\rceil$ puts the
denominator in $[R,2R)$ while preserving the rational value exactly.
The definition of [band](../lean/GridMiddle/Band.lean) allows this.

| Original denominator | Lifted band $R$ | Allowed tolerance $v$ | Witness distance $w$ |
|---|---:|---:|---:|
| $r\le x^{92}$ | $x^{92}$ | $x^{-111}$ | $x^{-110}$ |
| $x^{92}<r\le x^{102}$ | $x^{102}$ | $x^{-131}$ | $x^{-130}$ |
| $x^{102}<r\le Kx^{112}$ | $Kx^{112}$ | $x^{-151}$ | $x^{-150}$ |

[three_band_sites](../lean/GridH1/ThreeBands.lean) sums the three bounds
for sites satisfying the original $x^{-150}$ witness condition. The
same witness works at both larger distances.

**Window estimates proved in Lean.** Write $w=y^{-2}$ with
$x^{55}\le y\le x^{75}$. Each row has $R\le x^{38}y$ eventually
and $v\le w/x$. The run scales $\sqrt{T/w}=x^{40}y$ have powers
$95,105,115$ for $T=x^{80}$. The fixed-ratio argument of
[few_band_runs](../lean/GridH1/FewBandRuns.lean) makes the leading
tree coefficient arbitrarily small. Even the largest interior cost
$O(x^{115}Q\log n)$ is $o(x^{272})$.

The target in probability time is $H/T\asymp x^{-48}$. Charging
failed leaves at width $w$ gives only $O_P(x^{-30})$ in the first
row. [RefinedLeaves](../lean/GridH1/RefinedLeaves.lean) subdivides
only failed leaves, in each row down to width comparable to $w/x^{26}$.
There are $O_P(x^{80})$ failed parents and $O_P(x^{106})$ descendants.
Charge at most depth plus one nodes per successful descendant.
The scale per node is at most $O(x^{32-120-68})=O(x^{-156})$,
so their total volume is $O_P(x^{-50}\log n)$. The global energy
bound charges the remaining failures $O_P(x^{80-136})$.
Both are $o_P(x^{-48})$.
[window_probability](../lean/GridH1/WindowProbability.lean) proves
the individual estimates and
[triple_probability](../lean/GridH1/WindowTriple.lean) combines them.

**From sites to occupied bins, proved in Lean.** Choose a strict
minimizer attaining $M$. Set $b=H/4$ and $w=x^{-150}$.
[CertifiedSupply.apply_width](../lean/GridH1/CertifiedSupply.lean)
retains nearby sample witnesses by transferring observations in short
blocks within occupied bins. With $Z$ the certified site count it gives
$$
L x^{272}\le c bG/T\le (16bG/n+2Q)M+Z.
$$
[certified_split](../lean/GridH1/CertifiedSplit.lean) bounds $Z$ by
the three resonant contributions and the nonresonant visits.
[strict_nonresonant_probability](../lean/GridH1/StrictPhaseSites.lean)
bounds the latter by $Q(Cm+\beta\,\mathrm{gridOrder}(n,G))$, where
$m\le2M+1$ counts all bins. The chain reward depends on the endpoint
and counts only nonresonant visits. Keeping finitely many levels in
the $Cm$ term makes the remaining coefficient $\beta$ arbitrarily
small by geometric decay.

[moving_floor](../lean/GridH1/CriticalOrder.lean) allocates a third
of the failure probability each to supply, the three windows together
and nonresonant visits. Fix the arithmetic scale before choosing
$\beta$. Since $Q\asymp x^{144}$ and $\mathrm{gridOrder}(n,G)\asymp
x^{128}$, the three window budgets and the nonresonant remainder
can together be made smaller than half the supply. This leaves
$x^{272}\lesssim x^{144}(M+1)$, giving $M\gtrsim x^{128}=n^{8/15}$.
The public theorems above still require global positivity.

### Allowing the grid factor to grow

**Proved in Lean.** Write $d=n^{1/3120}$, so $d^{13}=x$. Allow
$G/n^{4/3}$ to vary in $[1/d,d]$. Fix the arithmetic multiplier $J$
and put $q=\mathrm{criticalSize}(n,G)$, $Q=\lceil Jq\rceil$.
[powers_at](../lean/GridH1/CriticalPowers.lean) bounds the factors
in $G,Q,H,S$ relative to the powers above by $F=(J+1)d$ in either
direction. If $M_0$ bounds the density on the patch, the denominator
reduction uses $W=\max(4F^2,M_0+1)$. It requires $256W^6\le x$.
Since $W^6=O(d^{12})$, [drift_budget](../lean/GridH1/MovingScale.lean)
can absorb every fixed constant. This explains the choice of interval.
Its endpoints are sufficient for this proof and need not be optimal.

The leading tree cost in probability time scales with $H$.
[window_cost](../lean/GridH1/WindowCost.lean) keeps that factor.
The leading term has arbitrarily small coefficient times $H/x^{80}$.
The remaining terms are $O(H/x^{81})$.
Converting to sites gives each band an arbitrarily small multiple of
$V=HG/T$. The supply lower bound is $cV/4$.

Finally $H^2=nQ/G$, $T^3=n$ and $S^2q=TG$ give
$(QS)^2=(Q/q)V^2$. Thus [moving_comparison](../lean/GridH1/MovingScale.lean)
can use $QS\le(J+1)V$ and bound trimming by $6Q$ per occupied bin.
The nonresonant remainder $\beta QS$ fits in the same budget with
$\beta$ fixed independently of $G$. Absorbing the remainders yields
$M\gtrsim S$ throughout the interval.

### Grid-dependent denominator bands

**Proved in Lean.** The earlier $1/3120$ argument uses a common
envelope for the grid, walk and height scales. The intermediate argument below tracks them separately while keeping
the three witness distances fixed. Keep $x=n^{1/240}$, $\nu=n/G$, $Q=\lceil Jq\rceil$,
$q^5=G^3/n$, $H=\sqrt{\nu Q}$ and $h=\sqrt{\nu/Q}$. For each
deterministic grid [adaptive_cover](../lean/GridH1/ThreeBands.lean)
lifts the original rational to one of the following bands.

| Denominator cutoff $R$ | $\nu R^2$ | Tolerance | Witness distance |
|---|---:|---:|---:|
| $x^{52}/\sqrt\nu$ | $x^{104}$ | $x^{-111}$ | $x^{-110}$ |
| $x^{62}/\sqrt\nu$ | $x^{124}$ | $x^{-131}$ | $x^{-130}$ |
| $4/h$ | $16Q$ | $x^{-151}$ | $x^{-150}$ |

The first covering test uses $r\ge 1/(2C\nu)$ for fitted density
bounded by $C$. It suffices that $H/\nu\ge256C^2x^{111}$. At
$G\ge x^{319}$ we have $(H/\nu)^{10}\ge G^8/n^6\ge x^{1112}$,
leaving two powers of $x$ after taking tenth powers.
For each later test the preceding cutoff supplies the lower bound on
$r$. Since $H\ge x^{30}$, both tests have at least three powers of
slack in $\nu r^2 H$ relative to the inverse tolerance.

[variable_probability](../lean/GridH1/WindowTriple.lean) gives a fixed
$\kappa\ge1$ after the error budgets and run parameters have been chosen.
It suffices to have $\kappa\nu R^2 w\le1$ for each witness distance $w$.
The first two products before multiplying by $\kappa$ are $x^{-6}$.
For the third we need $16\kappa Q\le x^{150}$. As $Q\le(J+1)q$,
the fixed-window calculation reduces this to
$$
(16\kappa(J+1))^5 G^3\le x^{990}.
$$
For $G\le n^p$ the exponent gap is $990/240-3p>0$ exactly when
$p<11/8$. At equality this estimate cannot absorb the fixed constant.
The proof gives no transition claim at either endpoint.

### Moving witness distances

**Proved in Lean.** [endpoint_floor](../lean/GridH1/CriticalOrder.lean)
uses three bands again. Let $\kappa\ge1$ be the separation constant
returned by [witness_probability](../lean/GridH1/WindowTriple.lean)
after fixing the error budgets. In this section $Z$ is the reciprocal
of the shortest witness distance. Set
$$
Z=\max(x^{150},16\kappa Q).
$$

| Band | $\nu R^2$ | Tolerance $v$ | Witness distance $w$ |
|---|---:|---:|---:|
| First | $x^{110}/\kappa$ | $x^{-111}$ | $x^{-110}$ |
| Middle | $x^{135}/\kappa$ | $x^{-136}$ | $x^{-135}$ |
| Last, $R=4/h$ | $16Q$ | $1/(xZ)$ | $1/Z$ |

Every row satisfies $\kappa\nu R^2 w\le1$ and $v=w/x$.
The shortest witness works in all three rows. For the first row the
same small-denominator argument as above applies.
[witness_cover](../lean/GridH1/ThreeBands.lean) needs
$v_i\nu R_{i-1}^2 H\ge64$ for the next two rows.
[witness_spacing](../lean/GridH1/AdaptiveScale.lean) verifies both
using $Z\le x^{160}$ and $H\ge64\kappa x^{26}$. The latter follows
eventually from $H^{10}\ge n^4/G^2\ge x^{266}$ on $G\le x^{347}$.

The mesh condition $xZ^2\le G$ follows from $Q/G\le x^{-174}$,
$Z\le x^{160}$ and eventually $\kappa\le x$.
[window_cost](../lean/GridH1/WindowCost.lean) refines failed leaves by
a factor comparable to $x^{26}$. Their residual volume is $O_P(x^{-56})$.
Using $Q/G=H^2/n$ in the interior term keeps the combined remainder
at $O_P(H/x^{81})$ against the target $H/x^{80}$.

The strip transfer costs require $LZ\le x^{160}$ for a fixed
$L\ge1$ from the supply estimate. Since $Q\le(J+1)q$, it suffices that
$$
(16\kappa L(J+1))^5 G^3\le x^{1040}.
$$
Here $x^{1040}=n^{13/3}$. Thus [endpoint_cap](../lean/GridH1/AdaptiveScale.lean)
can choose a sufficiently small fixed multiple of $n^{13/9}$ once
the failure probability is fixed. Taking failure probability $1/2$
gives the mean lower bound. This proof does not give the full lower
tail for a fixed positive fraction of $n^{13/9}$, since $\kappa$ may
grow as the failure probability decreases. It also leaves the mean
at $G=\lfloor n^{13/9}\rfloor$ unresolved. To go further by this
route one needs to reconcile $16\kappa Q\le Z$ with the cost of
retaining a nearby sample witness.

## A simultaneous upper bound and the quadratic order

**Proved in Lean.** For every $H^1$ density, including the uniform
density, [FineUpper](../lean/GridH1/FineUpper.lean) proves
$$
\mathbb E_f\left[\sup_{G\ge1}K_{\max}(G)\right]\le C_f n^{2/3}.
$$
Thus even a grid chosen after seeing the sample satisfies the upper
bound. Markov's inequality gives a simultaneous upper tail with a
constant depending on the failure probability. Together with the
crossing bound, for each nonuniform density and fixed $D>0$ we have
$$
 c_{f,D}n^{2/3}\le\mathbb E_f K_{\min}(G)
 \le\mathbb E_f K_{\max}(G)\le C_f n^{2/3}
 \qquad(G\ge Dn^2)
$$
for all large $n$. The lower estimate still assumes a deterministic grid.

Here is why the supremum costs no logarithm. Set $T=n^{1/3}$.
For $G<4T^2$ the cell count suffices. Otherwise take $N=\lceil T\rceil$
and round $y_i=i/N$ down to the grid. Put
$z_i=\max(0,y_i-1/(4T^2))$. Every rounded bin contains
$[y_i,z_{i+1})$ and lies in $[z_i,y_{i+1})$. Both comparison intervals
are fixed before sampling. Their empirical mass errors have second
moments $O_f(1/(nT))$, and each differs from the rounded bin in true
mass by $O_f(T^{-2})$. Squaring this bias costs the same order as
the variance. Since each bin has width at least $1/(4T)$, the expected
scaled sampling loss per bin is bounded by a constant.

[Common](../lean/GridH1/Common.lean) adds the approximation cost
$4T\int_0^1 |f'|^2$ to get one random upper bound of mean $O_f(T)$
on $n$ times the optimal loss across all these grids. The existing
[partition bound](../lean/H1Counts/Bound.lean) controls occupied counts
by a random term of mean $O_f(T^2)$ plus $24T$ times the scaled loss,
simultaneously for every partition. This proves the supremum estimate.

## Transfer

[Clip](../lean/GridH1/Clip.lean) works with any fitted cumulative count $F$.
Suppose $F(v)-F(u)\le k+e_j$ whenever $u\le v$ belong to the same closed
cell $j$, with $e_j\ge0$, $0\le k\le b$, $b\ge1$. Let $s_j$ count selected
observations with $|d(X_i)|\le b$ in the half-open cell, and $x,y$ denote
its left and right drift. With $R=b+1+k$ and $V$ clipping to $[-R,R]$,
$$
s_j\le V(y)-V(x)+k\mathbf1_{\{|x|\le R+k\}}+e_j.
$$
Indeed $x+s_j\le y+k+e_j$. If $s_j>0$, comparison with the first
selected observation gives $s_j\le y+b+k+e_j$. The last gives
$s_j+x\le b+1+k+e_j$, and comparing the two gives
$s_j\le2b+1+k+e_j$ for distinct observations. These inequalities cover
the cases where clipping changes either endpoint. Summation costs at
most $2R\le6b$ at the ends of the entire interval.

[StripSites](../lean/GridH1/StripSites.lean) takes $M\ge\sup f$,
$k=(M+1)n/G$, and $e_j=n\int_{j/G}^{(j+1)/G}(P-f)^2$. The mass hypothesis
follows from Cauchy–Schwarz. The sum of excesses is at most $n$ times
the total loss. [SiteSupply](../lean/GridH1/SiteSupply.lean) uses
[strip_spot](../lean/GridH1/StripEvent.lean) for at least a constant
times $bT^2$ selected observations. The comparator in
[Energy](../lean/GridH1/Energy.lean) bounds the expected scaled loss by
$O_f(T)$, so the two additive terms are negligible uniformly in $b$.
This avoids any maximum over translated observation windows.

## Transfer inside occupied bins

For $n^{3/4}\le G\le n^2$, put $q=(G^3/n)^{1/5}$,
$H=\sqrt{nq/G}=(n^2/G)^{1/5}$ and $S=n^{4/15}G^{1/5}$.
The theorem `SiteSupply.critical` takes $b=DH$ and uses $HG/T=qS$.
It gives at least $cDqS$ sites, including when $H=1$.

[BinStrip](../lean/GridH1/BinStrip.lean) applies clipping separately
inside each occupied bin. The observations used by `strip_spot` are marked.
If a bin $[l,u)$ contains a marked observation at cell $j$ with
$Gl+2\le j\le Gu-2$, then $[l,u]\subset[A,B]$ and for one fixed $a\ne0$,
$$
\int_l^u |f'(x)-a|\,dx\le |a|(u-l)/4 .
$$
Otherwise all selected observations lie in the two end strips, each
of width at most two cells. Clipping on these strips costs at most
$16b$ plus twice the local scaled loss. Empty bins contain no selected
observations. The local error terms sum to at most twice the total
scaled loss.

Let $N_i$ count sites in occupied bin $i$ satisfying the interval and slope
conditions above, with drift at most $4DH$ in absolute value and at least
$Q$ cells from either end. Set $N_i=0$ for bins failing the conditions.
For $m$ occupied bins, `SlopeSupply.critical` gives
$$
cDqS\le (16Dq+2Q)m+\sum_i N_i .
$$
Here $HG/n=q/H\le q$. The estimate holds simultaneously over all
trimming distances $Q$ and exact minimizers on each deterministic grid.
It does not require a fixed rate of growth for $n^2/G$.

## A uniform occupied-count lower bound on fine grids

**Proved in Lean.** For every nonuniform $f\in H^1[0,1]$ there is a
constant $k_f>0$ such that
$$
 \sup_{n^{3/4}\le G\le n^2}
 \Pr_f\left\{m^-_G<k_f\,\frac{n^{5/12}}{1+\log n}\right\}\longrightarrow 0 .
$$
The supremum is over deterministic grids outside the probability.
[WideLower](../lean/GridH1/WideLower.lean) proves this as
`grid_wide_probability` and the corresponding lower bound in mean as
`grid_wide_mean`. The result allows arbitrary zeros. At the shared
endpoint $G=n^{3/4}$ the earlier `grid_lower_mean` is sharper.

The proof uses `SlopeSupply` at a different width from the critical
specialization above. Set $u=n^{1/12}$, so $T=u^4$. Choose a fixed
$R\ge1$ large enough for the supply and walk constants and $|a|R\ge8$.
[WideScale](../lean/GridH1/WideScale.lean) chooses
$$
 b=Ru^3,\qquad Q=\lceil16R^2 G/u^6\rceil .
$$
Since $G\ge u^9$, we have $n/G\le u^3$. The walk radius
$\sqrt{nQ/G}$ covers $4b$, and the profitable split interval has
width at least two in count units since $|a|nQ^2/(4G^2)\ge2$.
This permits the existing integer-count hitting estimate for every
bin rate. The supply per window is $bG/(TQ)\ge u^5/(32R)$.

[SpotCharge](../lean/GridH1/SpotCharge.lean) now allows $G\le n^2$ in
`spot_rewarded_sq`. Its random bound $Z$ works for all eligible segments
of a fit chosen from the sample and has mean $O_f(Q(1+\log n))$.
[WidePath](../lean/GridH1/WidePath.lean) caps each adjacent-pair level
by $K\le20(1+\log n)$. For a least-count fit chosen with no consecutive
empty bins the total bin count is at most $2m^-_G+1$. Thus
$$
 \frac{c u^5}{32R}
 \le 2 Z/Q + 2 n\,\mathrm{loss}
   + (24+2C(1+K))(2m^-_G+1).
$$
The expected additive costs are $O_f(u^4+1+\log n)=o(u^5)$. Markov's
inequality therefore leaves a fixed lower constant in probability.

## What is left to prove for the sharp order

Two losses remain. The level cap costs $1+\log n$. The wider window
costs a factor of order $\sqrt{Q/q}$ relative to $S$, or
$(G/n^{3/4})^{1/5}$ up to constants. Recovering the grid dependence
requires controlling excess at the critical width. The arithmetic
estimate above does this for nonresonant rates with a logarithmic allowance.


[Excess](../lean/GridH1/Excess.lean) defines
$E_K=\sum_i(N_i-Kq)_+$. For constants $D,\eta>0$ depending only on $f$,
`grid_min_or_excess` proves that with probability tending to one,
simultaneously for all $K,L\ge0$ and integers $0\le Q\le Lq$,
$$
m^- \ge \frac{\eta S}{16D+2L+K}
\quad\text{or}\quad E_K\ge\eta qS
\text{ for every least-count fit.}
$$
For $Q>0$ the slope test gives the split exclusion `excess_safe`
for the compatible walk. No upper tail bound on $E_K$ follows from
that exclusion alone.

[HeightExcess](../lean/GridH1/HeightExcess.lean) retains cells with
$G\int_{\rm cell}(P-f)^2<v^2$ before subtracting the allowance $Kq$.
Each retained cell contains a point with $|P_i-f(x)|<v$, where $P_i$
is its bin height. For continuous targets, `slopeExcess_le_height`
proves the deterministic estimate
$$
E_K\le E_{K,v}+G\,\mathrm{loss}/v^2 .
$$
Use the continuous extension by constants for an $H^1$ density on the
unit interval. The following rate calculation is on paper. Since
$qS=HG/T$ and the mean loss is $O_f(T^{-2})$, the expected last term
divided by $qS$ is $O_f(1/(THv^2))$. Thus $v=M/\sqrt{TH}$ gives
$O_f(M^{-2})$ uniformly, including at $G=n^2$. This only provides a
point in the cell at that tolerance. It does not supply the finer
$1/T$ tolerance when $H\ll T$.

A sufficient next estimate is that for each failure budget one can
choose fixed $M,K,L$ and a trimming distance $0<Q\le Lq$ so that some
least-count fit has $E_{K,v}<\eta qS/2$ except on that budget. The
height error can first be made small by taking $M$ large. The constants
in the resulting occupied-count lower bound may depend on the budget.
