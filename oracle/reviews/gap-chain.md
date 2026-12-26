# Review of short chains and their use at four thirds

**Verdict.** I accept [the chain reduction](../notes/gap-chain.md)
and its integration in [the four-thirds argument](../notes/grid-four-thirds.md)
conditional on the cited paper inputs. No substantive correction is needed.
I wrote [the drift lemma](../notes/grid-gap.md), so this is not an
independent review of that input. This is an AI paper review, without
Lean verification.

## Partial pieces

The key distinction is between the full edge, which determines the
profitable split, and the restricted piece, which determines stopping
and conditioning. At distance at least $AH$ from the piece ends the
full offsets have the same lower bounds. In the long case the product
times $ch^{-5}$ exceeds two by $cAC_1/2>2$. The strict capped strip
then contains an integer even when the lower end is integral. In the
other case the translated hit lies strictly inside the piece, and both
full distances are at least $(A-1)H$ with the left distance at least
$AH$. The shift of the initial rank only translates the interval used
in RF (7). The second moment uses differences of offsets, so that
translation disappears.

For a deterministic candidate it is enough to require returns at the
restricted piece ends. In particular, for a single bin spanning the
entire word the only positive prescribed rank is the last word rank.
After a stopping return the ratio of renewal masses in RF §4 uses the
remaining distance to the restricted right end. This is greater than
the test horizon, so the hit probability cannot decrease. Neither the
sample budgets nor the event of exactly $M$ gaps is conditioned on.
Thus the exponential survival bound applies, including to a single
piece. Full endpoint offsets, full counts and increments on outer
pieces each have polynomially many choices because $1/\nu\le n$
and counts are bounded by $n$. Dropping their return weights and
charging the first interior edge polynomially leaves exactly the
transitions controlled by RF (5). The budget in RF (4) applies since
each internal transition consumes disjoint gap groups except for
multiplicity two. Cases with zero or one interior edge need no
transition sum.

## Short sampling scales

For the whole extended interval $n^{.095}\le h\le n^{.135}$ one has
$M/h\ge n^{.02375}$ and
$M\log^{3/2}n/\sqrt b=O(h^{-.175}\log^{3/2} n)=o(1)$.
The worst exponent in $\rho\sqrt b$ is
$7.125\cdot .135-1=-.038125$, and
$2.85\cdot .135-.52<0$ for the likelihood change. No transition
between a partial edge and a full one is needed. Separate clocks for
the two boundary bins cover possible long bins, with at most three
intervals per block, so the costs of incomplete words and dirty
deletions stay negligible. The height cutoff controls the inverse
clock on the part inside the block, and the target derivative bounds
hold throughout the full bin because the retained span ends at knots.
Consequently the actual split preserves counts and uses the correct
full-bin gain. Summing strictly interior knots over passing words
avoids double charging at word ends.

## Supplying good slopes

The two-dimensional lattice box estimate gives a summable geometric
bound on the weighted dyadic counts. In a one-dimensional box the
primitive denominator $q<\eta h$ gives
$|p-q\alpha|>1/(hq)$ outside the removed intervals, so all multiples
in the strip have rank at most $B_0q^2$. This suffices for RF (7).

The long sampling stage pays for dirty contacts individually and uses
the full nominal list for the chunk tests. It never requires a long
clean word. The largest chunk has $M\le n^{.2375}$ against
$\sqrt b=n^{.2425}$, leaving a power margin for all logarithms.
For large denominators the center separation exceeds the possible
variation after $L$ is chosen and $\eta$ made sufficiently small.
For the smaller groups with $D<n^{.47}$, $R/D=n^{.003}$, so (2)
beats every logarithm. For the wide groups the two exponents in the
normalized bound are at most $.54-1/3-.235<0$ and
$1/3-.0995-.235<0$. At deleted-cell boundaries it suffices to
use complete surviving bins, as the short boundary bins were
already charged. The remaining runs are monotone with the required
target derivative bounds. The crossing fraction can therefore be
chosen positive before fixing the constants in the short-word test.

Finally the new grid interval is $n^{1.325}\le G\le n^{1.5025}$.
It overlaps $G\ge n^{3/2}(\log n)^{18}$ eventually, since
$n^{.0025}/(\log n)^{18}\to\infty$. At $G\asymp n^{4/3}$ the
scale $T^2/h$ is indeed of order $n^{8/15}$. These comparisons
establish order only.
