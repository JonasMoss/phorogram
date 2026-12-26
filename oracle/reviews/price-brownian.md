# Referee check of the homogeneous Brownian step

**Verdict.** I did not find a blocking error in the proposed proof of
$\sqrt p\,[j(p+1)-j(p)]\to0$ in [the cut prediction draft](../notes/response-tubes.md).
I checked the deterministic swaps, translated-grid bound, phase
prediction, score conditioning, pruning, finite horizon comparison
and dilation. This is an internal mathematical review. It does not
establish the rare-event, empirical transfer or first-order inputs
to [the histogram conclusion](../notes/critical-optimum.md).

## What must stay fixed

Take a fixed $p$ and keep the horizon, mesh and all block endpoints
fixed for the entire interval $q\in[p-1,p+2]$. The unscaled input
to the count rule is the drift plus the Gaussian increments with
standard deviation $\tau\sqrt d$, $\tau=q^{-1/2}$. The rule in those
input coordinates does not depend on $\tau$. Its absolute value is
at most $2m$. For each finite mesh, in a compact positive neighbourhood
of a fixed $\tau$, the derivative of the input density is dominated
by a polynomial times a Gaussian density with enlarged variance.
This justifies the scale derivative before introducing any random
tests. No bound uniform in dimension is needed for this interchange.
The subsequent estimates are uniform in $q$ at the level of expectations.
They do not require simultaneous uniqueness over the continuum of $q$.

## Interlacing and energy

On the fine grid, uniqueness holds almost surely because distinct
partitions have different spaces of step functions, and hence
different quadratic score matrices on the vector of independent
increments. A finite union of zero sets of nonzero polynomials is
null. The grid can be extremely large without costing any probability
here.

For two solutions agreeing in observed increments on a side of a
block, the two supporting-line tests are needed only at grid cuts
on that same side. For nested $a<c<d<b$ the two overhangs sum to at
most $0.10$ under the regular length cap. The means of the adjacent
slopes at $c,d$ straddle the chord slope of $[c,d]$ strictly. This
gives the strict gain in [the path comparison](../notes/response-interlace.md).
If two such pairs occur with $b=a'$ at the second outer start,
the swapped chain simply joins $[c,b]$ to $[b,d']$ without inserting
a zero-length edge. The opposite chain follows the intervening inner
path. Interchanging two subchains between shared cuts preserves
total score, so exact uniqueness forces identical subchains.
Thus an unchanged side contributes bounded count discrepancy. The
global event can be imposed on both paths by a marginal union bound,
including when the second path uses a random subset of refreshed cells.

In the translated-grid argument the deterministic rounded comparator
depends only on the mesh span endpoints. Its cross sum has variance
$O(k)$ by disjointness of the integrands. A polynomial union over
endpoint pairs suffices. The selected chain needs the recursive
translation estimate instead, since a union over partitions would
fail. Its node shifts are at most $j\sqrt{E_{\rm node}}$ at size $j$,
so the Gaussian modulus bound costs at most
$C\sqrt{\log p}\,jE_{\rm node}^{1/4}$. Jensen at each depth and
$O(\log p)$ depths give the claimed bound. With $\tau\asymp k^{-3/2}$,
Young's inequality absorbs the selected cross term at cost
$O(k^{-2}\log^2 p)$ per bin. A block can have slightly more than
$k$ bin starts. Cover its list by at most three runs of $k$ bins,
padding towards the interior at the ends of the horizon. This
justifies the $O(\log p)$ count bound without assuming exactly $k$
observations of the spacing process.

## Prediction and resampling

* The conditional maximisations must use deterministic classes.
  The height restriction around the bin midpoint has this property.
  It keeps every coefficient at an interior cut bounded and of
  fixed sign, even though levels themselves grow with the horizon.
  The bridge coordinates at the two block ends vanish. Each
  participating cell contains at most one interior cut, giving
  squared Lipschitz constant $O(\tau^2 k A)$ for the conditional
  Gaussian concentration bound.
* For an explicit comb, let the taper start at zero at the **inner**
  ends of the first and last intersected coarse cells and rise to
  one over a full unit of inward distance. Multiply the circle
  plateau by this taper at the coarse nodes, then interpolate.
  This avoids any jump of order one over a single coarse mesh
  step. Since $A=o(b)$, the interpolant has the required plateaux,
  vanishes on the competing class and has energy $O(r/b)$.
  Along the normalised coordinate the score gap increases by at
  least $c t\tau\sqrt{rb}$ for every displacement $t>0$.
  This last assertion for arbitrarily small $t$ follows by testing
  the old maximiser at the new coordinate. It is the assertion
  needed by the bounded-density argument.
* The conditional means are genuine functions of the revealed data,
  obtained by integrating the same deterministic classes over the
  product bridge law. Hence the exceptional set for the means is
  common to all paths with those data. The probability bound after
  the union over segment and label pairs is
  $O(p^{-11/240}\sqrt{\log p})$. For resampling, take a pilot
  independent of the original bridges given the data. Conditional
  on those data and the pilot, replacing only unselected cells
  still gives the correct product law. Both fits see the same
  scores on every partition using only selected cells and fixed
  endpoints. If both optimisers belong to that class, uniqueness
  gives the same count.

## Pruning and cancellation

For a parent interval $[x,x+h]$ the endpoints and all values on
the $h$ grid are independent of that midpoint innovation. The
test is unchanged on resampling just that innovation. The Gaussian
interpolation rule leaves values outside the parent unchanged
even if all standardised descendant variables are reused. Thus
failure of the test on two paths satisfying the support bounds
excludes both optimal cuts from the interior. The resulting error
per discarded coordinate can be bounded by $O(m p^{-100})$ by
Cauchy–Schwarz. Even summing $O(p^{39})$ such errors is harmless.

The one-sided test can be checked up to a time comparable with
$R/\log p$. The omitted interpolation fluctuations are
$O(\sqrt{h\log p})$ by a bridge maximum bound. The drift contribution
to the survival probability is bounded by
$C\log p\sqrt{h/a}\le C\log p\sqrt{h/R}$. For a pair of nodes
the four test intervals have disjoint interiors after truncating
the two inner ones at a third of the separation. Only the
one-sided tests at a fixed level are multiplied here. No assumption
of independence across levels is needed.

The conditional expectation used for the unselected score must
retain the **original** unselected variables as independent
unrevealed coordinates. Condition on the pilot, coarse data,
original selected variables and fresh unselected variables, and
reveal original unselected variables from coarse to fine. At each
step the test uses only previously known mesh points, even if
they lie on neighbouring cells. The refreshed count is fixed
under this conditioning. This proves the cancellation without
conditioning on prediction success. For the selected score use a
fresh copy of the entire block bridge family. For the coarse
score replace the whole block, keeping exterior increments fixed.
These are three different auxiliary experiments.

The deterministic cardinality bound and the second moment of
the number of retained nodes per cell lead to the $b^{1/4}$
gain after the two square roots. The resulting log derivative
per length is $O(p^{-1/800}(\log p)^{C})$, since the other errors
have strictly larger power savings. This supports the weaker
$p^{-1/1000}$ power stated in the draft.

## Rounding, dilation and slope order

Rounding down both ends of a bin preserves the width constraints
because both permitted extremes are mesh multiples. Rounding
errors must be estimated in the centred $B,X,Q$ representation.
In that representation the absolute levels of the parabolic trend
disappear, so the expected modulus estimate is uniform per length.
It costs less than $p^{-8}$. The $O(1/m)$ mean boundary cost follows
by repairing at prescribed points before taking the infinite
horizon limit. The alternative boundary lemma for *counts* is
not required for this proof.

In [the dilation argument](../notes/response-dilation.md),
the derivative at $d=1$ of
$d^2B+N/d-\tau\sqrt d X-\tau^2Q/d$ is
$2B-N-\tau X/2+\tau^2Q$. The comparison with the widened spacing
class bounds the negative variation by the optimum gap plus
an exponentially small error. One may take $d=1\pm p^{-4}$
because the second derivative is uniformly bounded on a fixed
neighbourhood of one. Writing $P=-X-2\tau Q$ gives
$N=2F/3-\tau P/2+O(p^{-4})$.
At $q=p-1$ the noise is larger than at $p$, so a comparison to
the left gives an **upper** bound by $j(p)+O(p^{-13/2})$.
At $q=p+2$ the comparison to the right gives the corresponding
**lower** bound by $j(p+1)-O(p^{-13/2})$. These inequalities
have the right directions to upper-bound the unit jump.

## Formalisation boundary

The [Lean score file](../lean/Penalised/FastBridgeScore.lean)
establishes comparisons once the cancellation and approximate
support hypotheses are supplied. Neither this review nor those
lemmas instantiate the Gaussian construction in Lean. The
[convex-hull route](../notes/response-hull.md) is optional. The
verdict here uses the predictable tests and does not rely on the
separate band reduction.
