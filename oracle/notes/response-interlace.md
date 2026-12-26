# Interlacing and finite Brownian counts

This paper lemma concerns only the [homogeneous Brownian experiment](response-dilation.md).
Use its notation. For a deterministic horizon $m$ let $C_m(\tau)$
be the number of bins of an exact optimiser with spacings in
$[1/2,2]$. For any active limiting tuple at $\tau>0$ write $N(\tau)$
for its count per length.

**Boundary estimate.** There are absolute $c,C>0$ such that for
all large $m$ and small $\tau>0$,
$$
 \left|\mathbb E C_m(\tau)/m-N(\tau)\right|
 \le C/m+C m e^{-c/\tau^2}.                                      \tag{1}
$$
This controls the count itself. Differencing finite-horizon values
of accuracy $O(1/m)$ at two nearby prices would lose precision.

The [Lean comparisons](../lean/Penalised/FastResponseProfile.lean)
include the supporting-line implication, the strict uncrossing
inequality and the count identity. The path argument and stochastic
estimates remain paper drafts.

The [Lean interlacing lemmas](../lean/Penalised/FastInterlace.lean)
use path optimality inequalities to rule out two nested pairs
and bound discrepancies under explicit gap hypotheses.
[The count criterion](../lean/Penalised/FastCountCriterion.lean)
formalises the limiting equivalence assuming the boundary and
active-tuple estimates.

## The path comparison

Set $Y(t)=\sqrt6\,t^2/2+\tau W(t)$. Up to terms additive in the
underlying interval, the edge cost for $[a,b]$ is
$$
 1-(Y(b)-Y(a))^2/(b-a).
$$
This follows by expanding the square. Changing the origin of a
block only adds an affine function to the translated $Y$ and
therefore leaves every optimiser unchanged.

On a prescribed block of length $m$, assume oscillations of
$\tau W$ on unit cells are below a sufficiently small absolute
constant, also on a fixed enlargement wherever the motion is
defined. Failure has probability $O((m+1)e^{-c/\tau^2})$.
In the block away from fixed end buffers **all** lengths of
a minimising chain are in $[0.95,1.05]$. Indeed replace a run
of fixed large $k$ consecutive edges containing any offending
edge by equally spaced edges with count nearest the run length.
The deterministic excess above $3/2$ times length is at least
$0.05^2$ before replacement and $O(1/k)$ afterwards. Random
terms in the two chains together cost at most $Ck(\epsilon+
\epsilon^2)$ for oscillation cap $\epsilon$ by integration by
parts. Fix $k$ first and then the cap. This works both for a
whole-block optimiser and a longer optimiser passing through.


At an interior cut $c$ let $l,r$ be the chord slopes of $Y$
on its two neighbouring bins. They satisfy $l<r$, and their
mean differs from $\sqrt6 c$ by at most $0.04\sqrt6+C\epsilon$.
Moving the cut anywhere within distance $0.11$ is feasible.
Keep the fitted heights $l,r$ fixed in the equivalent maximisation
of $\sum (2h_i\Delta_iY-h_i^2 |I_i|-1)$ over heights and cuts.
The gain at $x$ from the move is
$2(l-r)[Y(x)-Y(c)-(l+r)(x-c)/2]$. Thus
$$
 Y(x)\ge Y(c)+(l+r)(x-c)/2 \quad (|x-c|\le0.11).
$$

Consider two chains optimal on their respective horizons with
a common interior region as above. Suppose an edge $[a,b]$ of
the first contains an edge $[c,d]$ of the second strictly inside.
Both overhangs are at most $0.10$. The chord slopes $u,v,w$
on $[a,c],[c,d],[d,b]$ satisfy $u<v<w$ by the supporting
inequalities at $c,d$ and the regular-length bounds. The two
edges can be uncrossed to $[a,d],[c,b]$ with a **strict** total
cost decrease. To see this, write $x,y,z$ for the three lengths
and $A=v-u$, $B=w-v$. After removing the affine slope $v$,
the gain in squared score is
$$
 \frac{x^2A^2}{x+y}+\frac{z^2 B^2}{y+z}
       -\frac{(zB-xA)^2}{x+y+z}>0.
$$
All new lengths lie between the old lengths. One swap exchanges
the two tails. Two nested pairs of this same orientation, on
distinct outer edges in order, would allow two swaps, restoring
both terminal endpoints and decreasing the total cost. This is
impossible. Adjacent outer edges sharing their separating cut
also permit both swaps.


For shared cuts we use an almost sure fact for the deterministic
block only. All exact maximisers there have the same fitted
step function almost everywhere. Indeed for a fixed rational
subinterval indicator $g$ of the block decompose the white noise
into its projection onto $g$ and the independent orthogonal
remainder. Conditional on the remainder the optimal value is a
finite convex function of a Gaussian scalar, as a supremum of
affine functions over cuts and heights. At a differentiability
point all active functions give the same integral of fitted height
against $g$ (the slope up to a fixed nonzero factor). Use a
countable dense family in $L^2$ and the scalar Gaussian density.
In particular all interior cuts with different heights on the two
sides are forced.

Two common cuts in the interior therefore enclose identical
chains: interchange their interiors, which preserves total cost,
and apply this uniqueness on the deterministic block. In the
portions without shared cuts to the left and right, count cuts
of the second chain in the gaps of the first. Each complete gap
contains at most two, and only one gap can contain two by the
double swap. Partial end gaps contribute a bounded number. Reverse
the roles for the other direction. Thus the interior counts
differ by at most an absolute constant, and the fixed end buffers
increase this by only a constant.

## Passage to arbitrary active tuples

For clarity, the local argument persists when the passing chain
has vanishing available improvement inside the block. For a fixed
good block path satisfying the uniqueness property, define its
available improvement to be the largest gain from replacing a
consecutive run of complete edges inside the block with the same
endpoints (use a supremum). Below some path-dependent positive
threshold the count discrepancy is bounded by the same constant
with fixed extra end buffers. Otherwise take a sequence with
improvement tending to zero and pass to a convergent subsequence
of the lists of complete edges, using the length bounds. The
regularity comparison has fixed positive gain on a violation,
so regularity holds throughout the trimmed interior. Every
interior cut move used above, and every replacement with strictly
interior lengths, passes to the limit: adjust the first and last
lengths for small displacements of the outer endpoints. Thus
the supporting inequalities hold and any strictly improving
double swap is ruled out by applying the second path's improvement
test and the block's exact optimality. The same applies to the
shared-cut exchange since its lengths are regular. Counting in
the limit changes at most a bounded number of cuts at the trim
points. The threshold can be taken measurable in the completion
by projecting the finite-dimensional path comparisons (for fixed
count the feasible replacement simplex admits a continuous
parametrisation by clipping and filling lengths to the required
total, so its optimum is measurable).


Take selectors on diverging horizons approaching the active
tuple, by independent concatenation if necessary. Tile by
deterministic $m$-blocks. Available improvements sum to at most
the full suboptimality because complete runs on different blocks
can be replaced together. At fixed $m$ the improvement on a
uniformly chosen full block tends to zero in mean since total
expected suboptimality is sublinear. The marginal block path
has the same law at every horizon. First restrict its threshold
to exceed a small constant, then send that constant to zero.
The discrepancy in expected counts is bounded by an absolute
constant plus $O(m^2 e^{-c/\tau^2})$ using the trivial bound
on failed blocks. Dividing by $m$ proves (1). Any choice among
block optimisers works.

## Remaining finite experiment

The dilation identity in the homogeneous proof implies for an
active tuple with slope $p_*=-X-2\tau Q$,
$$
 N=\tfrac23 F(\tau)-\tfrac12\tau p_*+O(e^{-c/\tau^2}).
$$
Indeed substitute $F=B+N+\tau p_*+\tau^2Q$ into
$2B-N+\tau p_*/2+2\tau^2 Q=O(e^{-c/\tau^2})$.
The left derivative is attained by an active tuple, by compactness
and taking limits of optimisers from the left. In particular (1)
bounds the ambiguity of active counts by an exponentially small
quantity upon choosing $m=e^{c/(2\tau^2)}$.

Take $m=\lceil p\log p\rceil$ at **both** prices. Bounded slopes
and $p^{-1/2}-(p+1)^{-1/2}=O(p^{-3/2})$ now give
$$
 \frac p m\left(\mathbb E C_m(p^{-1/2})-
                   \mathbb E C_m((p+1)^{-1/2})\right)
 =\tfrac12\sqrt p\,[j(p+1)-j(p)]+o(1).
$$
Thus the [exact obstruction](response-profile.md#the-exact-obstruction)
is equivalent to an expected count difference $o(\log p)$ on
this common finite horizon. Equivalently, for each fixed large
$K$ use $m=Kp$ and ask that the limsup absolute expected count
difference be bounded by a constant independent of $K$. The
boundary error there is $O(1)$ counts, so sending $K\to\infty$
gives the converse. The counts refer to the normalised model
with **unit** per-bin price and varying noise. A pathwise bound
on the absolute difference would suffice but is stronger than needed.


## Removing coarse noise from the comparison

One part of the finite experiment can be resolved. For
$m=\lceil p\log p\rceil$, $\tau=p^{-1/2}$ and
$k=p^{1/3}/\log p$,
$$
 \operatorname{Var} C_m(\tau)=O(m/k).                             \tag{2}
$$
To see this, the expected sum of $(z-1)^2$ over the optimal
partition is $O(m/k^2)$. Indeed its deterministic excess per
length is bounded by $2F_m(\tau)-F_m(2\tau)-3/2$ by testing
the same fit at double noise and dropping a nonnegative quadratic
term. Use the finite horizon estimate and the
[quantitative bound](response-profile.md#a-narrower-upper-window-without-excluding-prices)
on $F$.

Split the motion into independent increment paths on deterministic
tiles of lengths between $k$ and $2k$. Resample one tile. On each
unchanged side the two exact solutions have counts differing by
$O(1)$ by the same double swap and uniqueness proof on the
original deterministic horizon. Indeed on the right the paths
differ only by a constant, which has no effect on the edge costs.
Short sides within the fixed buffer size have bounded count anyway.
The failure contribution to squared count differences is negligible
even after summing over tiles, by the exponential bound and
polynomial horizon. Inside a tile, the difference between its
number of starts and its length is bounded by a constant plus
the sum of $|z-1|$ over bins starting there, by the length
bounds. The squared discrepancy is at most $C+Ck\sum(z-1)^2$
for those starts. Sum the squared resampling bounds in expectation
using the identical marginal laws. Efron–Stein now gives (2).

Fix a mesh with $D$ equal subintervals of the full horizon,
$D\asymp m p^\beta$, $0\le\beta<1/3$. Decompose the motion into
linear interpolation and independent residual bridges. Change
only the interpolation amplitude from $p^{-1/2}$ to $(p+1)^{-1/2}$
in $Y$, keeping the bridges at the original amplitude. The
expected optimal count then changes by **$o(\log p)$**.
Indeed under the original law the likelihood ratio for this
change has variance
$$
 [1-(1/(p+1))^2]^{-D/2}-1=O(D/p^2)
$$
by the elementary Gaussian density integral. Cauchy–Schwarz
with (2) bounds the absolute change by
$O(\sqrt{mD/k}/p)=o(\log p)$.
Thus it suffices to handle the residual bridges after this change.
The same argument does not cover the natural mesh size $p^{-1/3}$
of the cut displacements, since the likelihood estimate then loses
the small factor. The [fine-noise argument](response-tubes.md) instead treats the
full scale score, using a longer discretised horizon. It needs
only the path comparison in this note.
