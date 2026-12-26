# Second review of the middle-grid proof

**Verdict.** I accept [grid-middle](../notes/grid-middle.md) and
[tube-drift](../notes/tube-drift.md) as paper arguments conditional
on the cited inputs. I found no error invalidating the stated bounds.
I wrote the supporting [tube estimates](../notes/tube-arithmetic.md),
so my check of that particular input is a self-check. I examined the
interface with [the chain test](../notes/tube-chain.md) and the
arithmetic lemma it invokes. I did not independently reprove the
background crossing law or the CV concentration theorem.

## Replacement and grid sites

1. The two proposed new counts are $P(t)-P(l)-z$ and $P(r)-P(t)+z$.
   They are integers by empirical mass conservation at $l,r$ and
   $P(t)-z=N(t)$. The first is positive since $z/A\le 2\lambda A/n$
   tends to zero. If $t$ were already a knot, $z$ would vanish.
2. On the left side subtract the first height. The resulting function
   is supported on length at most $A$, with absolute value at most
   $\Delta$. Subtracting its average costs at most another $\Delta A$
   in $L^1$. The right side uses the last height in the same way.
   This verifies use of $A$ even if an outer bin is much longer.
3. The sign of the tent is essential. The target cross term after
   integration by parts is $+(2/n)\int E g'$, so the tent saves at
   least $c_1zL/n$. The internal jump contribution is bounded using
   $\int_{(l,r)}da\le\Delta$ and $E(l)=E(r)=0$. Division by $zL/n$
   gives the displayed bound uniformly for $L\ge2A$, hence the
   choices of $\lambda$ and then $\epsilon$ are valid. Only the
   original fit needs a monotone height bound.

## The common exceptional set

The oscillation event must allow the fall below $-4h$ **at any time
after the rise**, possibly before $U/2$. A requirement that the fall
occur in $[U/2,U]$ would fail to have probability tending to one.
The event as stated has the correct interpretation. Brownian motion
has both signs arbitrarily near zero, hence almost surely some
strictly positive value before a strictly negative one, both before
time $1/2$. This is stable under uniform perturbations and the
scaled threshold $4h/\sqrt U$ vanishes. The test uses only future
increments of $N-y$. Its failure can be removed once for all classes
before selecting the rational neighborhoods.

The drift error relative to $h$ is $O(n^{-.31}h)=o(1)$. The fitted
residual $P-N$ increases by at most $C\nu$ across one grid cell,
including any observation jumps. The two opposite values must be
separated by at least $2h/C$ in $u$ by the bounded fitted height.
Thus the indicated first and last grid sites occur in the required
order. The first site with residual at least $d$ after the negative
one has residual below $d+C\nu<2d$. No event controlling the
largest local observation count is needed.

## Simultaneous bounds and exponents

* A relevant positive numerator implies $\nu Q\gtrsim1$ by multiplying
  the original neighborhood inequality by $r$. The count of centers
  follows by summing $O(\nu r)$ numerators over $r$ or by separation.
  The wide-class union costs $O(\log n)(1/h+n^{-.01})$ as a fraction
  of the deterministic domain. The shrinkage applies to the union
  before the small-set estimate, so there is no rate requirement on
  the random smoothing error.
* The candidate displacement is large enough because
  $d/\nu\gtrsim n^{.01}$. At the two ends of the range,
  $n^{.01}h^4/n\le n^{.01-1/9}$ and
  $n^{.38}/h^3\le n^{-.025}$. Also
  $A/U\gtrsim h^{1/2}n^{-.005}\to\infty$. For $L=S$,
  $A/L=O(n^{.005}h^{-1/2}+h^{-1})=O(n^{-.0625})$.
  For $L=n^{.63}$, $A=O(n^{.561})$ suffices.
* The PI buffer has size comparable with $T^2$ in $u$, so the entire
  active block lies on the retained span with the stated height
  cutoff. A complete-bin run is chosen inside the block. A boundary
  bin is taken in full, since a bin meeting the interior of a retained
  span cannot cross its endpoint knots. Its constant height is
  controlled by the value inside the block. Therefore the drift lemma
  and local affine approximation are legitimate even at boundaries.
* Poisson occupation moments in $u$ use a nonconstant intensity
  bounded above and below. For ordered times the conditional mass
  bound follows from the positive lower bound on the mean increment,
  with the trivial bound if the increment is short. Integrating the
  product of inverse square roots over positive spacings bounded by
  $O(A)$ gives the asserted moment bound. Rounding slope and intercept
  costs $O(n^{-2})$ vertically. The approximating line need only
  approximate on the selected portion. Its occupation can be bounded
  on the whole rounded interval, so clipping to a data-dependent run
  creates no extra choices.
* The global tube bound uses one common tight envelope over the
  classes. The summed relative loss is therefore
  $O_P(n^{-.03}\log^3 n)=o_P(1)$. Applying the chain implication uses
  the complete retained spans, even though only surviving cells
  supplied the tube lower bound. This avoids conditioning on the
  selected test times. The claimed mean order follows from the
  probability lower bound and the cited upper bound.

The two endpoints of the middle range match $h=n^{2/9}$ and
$h=n^{.135}$. For the final joint statement the overlap down to
$h=n^{.0995}$ corresponds to $G=n^{1.5025}$, eventually exceeding
$n^{3/2}(\log n)^{18}$. Thus the other cited ranges leave no gap.
