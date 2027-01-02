# Review of the two phase transfers and equal-height cuts

**Verdict.** I accept [grid-ratio-upper](../notes/grid-ratio-upper.md)
and [grid-ties](../notes/grid-ties.md) as paper deductions conditional
on their cited crossing, local convergence, block and renewal inputs.
I also accept the paper bounds in
[grid-subdivisions](../notes/grid-subdivisions.md), including the
extension to slope orders below 13. I checked the uses of
[MC](../notes/mean-constant.md), [BL](../notes/borel-law.md),
[GP](../notes/grid-phase.md), [RF](../notes/renewal-fifth.md) and
[renewal transfer](../notes/renewal-transfer.md). My review takes the
Brownian uniqueness and tube estimates as inputs. The asymptotic
conclusions of these three new notes remain on paper.

I reviewed the drafts at `4de4561` and checked the subsequent wording
changes. In particular the revised ratio §3 gives the correct quantifiers
$\sup_z\Pr(\text{failure at }z)=o(1/h)$, with all starting tilts covered
on the good event for each deterministic $z$. The quadratic note now
restricts its pointwise assertions to irrational resolutions. The
subdivision note specifies the two limits on $G$, the finite sample size
needed for the tree input and the separate schedules for each end and
the deep cuts. These clarifications resolve my concerns.

## Different crossing sets

The key comparison in ratio §1 works for two optimizers selected on the
same sample. The grid condition in MC Proposition 6(ii) holds throughout.
MC Theorem 2 sums absolute errors on leaves contained in deterministic
roots, so multiplying each root by a uniformly bounded mark preserves
that bound up to the uniform constant. The common comparator controls
both energies. Alternation costs $O(T)$ because after the possible
initial flat part the fitted cumulative count increases strictly, and
ties at jumps have probability zero on the finite grid.

At fixed smoothing width the expected absolute difference of the
weighted integrals, normalized by $T$, is bounded by a constant times
the expected absolute difference of the two kernel values at **one
shared uniform place**. In any joint limit the two fits share the same
location and driving process. Their fitted curves are the same
measurable function of these by MC Proposition 6 and Theorem 3.
Tightness and bounded continuity therefore suffice even for marks
changing with $n$. One can then send the smoothing width to zero.

For $r$ deleted roots the fourth moment sum at depth $j$ is
$O(r2^j)$. On a fixed energy cutoff the contribution of low-energy
leaves in mean is bounded by
$CT2^{-j/2}T^{3/4}(r2^j)^{1/4}$, summable in $j$. The final high-energy
leaves cost $O_P(T^{3/2})$ by the global bound. With $M$ as in the
ratio note, $r/T\lesssim h^5M^{-.03}+M^{.02}/T$. Even after taking
the fourth root and multiplying by $h=M^{o(1)}$ this tends to zero.
No rate in the Brownian weak convergence is required.

## A growing word

For a fresh word the probability its rank exceeds $M^3$ is bounded by
$M\mathbb E(K\wedge M^3)/M^3=O(M^{-1/2})$. The chance of no gap of
size $M^{3/2}$ or more in the middle half is at most
$\exp(-cM^{1/4})$. The complete-cycle count is the number of forcing
gaps. The size-weighted geometric tail is
$(1-p)^{L+1}(1+(L+1)p)$, so the stated $O(h^{-10})$ is available.
The type count and all retained short-run candidate lists cost only
$\exp(O(L\log(2+h)))=M^{o(1)}$.

For each retained resolution and frequency the two consecutive
one-gap cycles imply
$1-|r_k|^2\gtrsim D^{-3}\|kz\|_{\mathbb Z}^2$. A centered type
indicator times the start character is a martingale difference, since
the start is known before sampling that cycle. The union after Chebyshev
costs $M^{1.1-1.8+.1+.01+o(1)}$. Interpolating prefixes costs
$O(M^{.9})$, and the interval discrepancy is bounded by
$O(M^{.99}+M^{.9}\log M)$, within the stated $O(M^{.995})$.
Translations and singleton phases are covered. A total change on a
partition either already occurs at its rounded minimum or entails a
non-nearest increment. In the second case the first step away from a
nearest integer lower bounds that increment's cost increase. Including
both neighbors and the intersections just outside the phase interval
therefore enforces the stated $M^{-.1}$ penalty.

The physical estimates can be applied on this growing list. With
$K\le M^3$ and $B\asymp n/h^5$, the deviation in $y$ from interpolation
is at most $O(M^6(h^5+1)/n)=o(\rho)$. The two objective errors are
bounded in sum by $O(M^{18}h^5/n+M^9(\rho+1/T+h^5/n))=o(M^{-10})$.
The single-edge comparison gives the required $O(K^2)$ bound by
weighted Cauchy–Schwarz. The rounded competitor corrected on a largest
gap also satisfies it directly since the total absolute ideal increment
is $O(K+zK^2)$ and the rounding and correction each cost $O(M)$ in
absolute increments. Its extra primary cost is $O(M^{1/2})$, hence
at most $O(M^{.6})$ unmarked retained runs can have a wrong total.

At a correct short-run total the integer shift leaves physical widths
unchanged. In translated coordinates the target total is polynomial
in $h$, and the local single-edge comparison bounds both optimizers
polynomially in $h$. Bounded replacements remain inside the clean
windows. A nonzero primary difference either has a rational zero of
denominator $M^{o(1)}$ or is itself a nonzero rational of such
denominator. The excluded resolutions give enough separation in both
cases. For a persistent primary tie the coefficient of $z_{B'}$
cancels exactly. Clearing the positive denominators gives integer
coefficients of size $M^{o(1)}$. If their maximum magnitude is $H_0$,
$B'>1+H_0$ suffices for the leading nonzero term to determine the sign
by a geometric sum. Identical rational functions give equality of all
moments. This justifies the secondary rule without a bound on the
order of the first separating moment.

## Sampling after selection

Only the observed part of the final unfinished cycle enters a word
test. At each deterministic block and level, extend the unconditioned
Poisson process beyond the sample if needed and start the disjoint
words at the first zero. The indicators are iid there. Apply Hoeffding
to all prefixes before conditioning on the total, choosing the level,
or discarding dirty words. The polynomial union and $O(\sqrt n)$
conditioning penalty are absorbed by the choice of Hoeffding constant.
Each dirty rank spoils at most two closed word spans, including when
the rank is absent from both lists. Charge occupied bins at their
right ranks on left-open spans, paying the boundary allowance only
on blocks containing crossings.

For $b=M^{40}$ the four sample errors divided by $J$ have the following
upper orders, with the low failure probability term handled separately.

| Source | Order in probability |
| --- | --- |
| Excess oscillation | $hM^{160}/T$ |
| Dirty indices and incomplete words | $hM^{-19}(\log n)^{3/2}$ |
| Tall bins | $hM/T$ |
| Prefix fluctuations | $hM^{-9}(\log n)^{3/4}$ |

All vanish, as does the failed fraction $h\,o(1/h)$. The fixed-$d$
version instead takes $n$ to infinity at fixed word length first.
GP's word law then applies to finite lists, with the count per gap
bounded by one after capping the upper estimate. Both the countable
word tail and the removal of neighborhoods of finitely many rational
comparison values are justified by convergence of total crossing mass
and absolute continuity of its spatial limit.

## The two rewards

At fixed total and irrational resolution the primary equality gives
equality of second moments. The remaining comparisons identify the
finite slope measure by polynomial interpolation. The adjacent merge
test orders those slopes, so the measure recovers the path at every
rank. Each available return at integer interpolated displacement splits
this path without changing any width per observation. All such cuts
can coexist. A merger erasing a forcing boundary would contradict
the strict split test. This argument applies to any selected optimum,
including one chosen to maximize the sum of deviations in ties (1).
Collapsing and refining preserve the crossing list, and MC's bound
on the upcrossings supplies uniform integrability even for the refined
count.

The two-unit cycle has probability $e^{-2}p$, and division by mean
size contributes a further factor $p$. The favorable phase interval
has length $\min(1/2,1-z)$. For a merged odd increment the best split
at that total changes primary cost by $1/2-z$. For $z<1/2$ near
$t=1/2$ the rounded split also has this odd total. These tests give
the strict thresholds $d_*$ and $d_*/2$. The iterated limit uses
$E=\max_H(r(H)-v(H))$ and the supremum in ties (1), so passing to
the mean in the subdivision estimate is valid.

## Independent subdivision checks

I checked the Lean statements of [Energy](../lean/GridH1/Energy.lean),
[NearNodes](../lean/GridH1/NearNodes.lean),
[MarkedLeaves](../lean/GridH1/MarkedLeaves.lean),
[StrictLattice](../lean/GridH1/StrictLattice.lean),
[FineUpper](../lean/GridH1/FineUpper.lean),
[EqualRun](../lean/GridH1/EqualRun.lean) and
[FullCount](../lean/GridH1/FullCount.lean).
The deterministic transformation $F$ turns the local Poisson marks
into functions of the uniform-time cells. At positive-location knots
the drift is zero. The tree bounds permit arbitrary subsets selected
after seeing the sample. EqualRun uses the stronger local slope
hypothesis stated in the note. The direct splitting argument covers
the one-sided lower slope assumption on paper.

* A pair longer than $L_j$ changes cells somewhere among its three
  knots at the chosen resolution. Each change is charged at most twice.
  After collapse, empty bins are at most one more than occupied bins.
  The signed nonzero determinant sum times the Poisson atom bound is
  $O_f(L_j^{5/2}/h^5)$. At zero determinant the sum for retained
  equal transitions is $O_f(\sqrt{L_j}/q)$. The powers of $\epsilon$
  make the tilted row sum contract even after multiplying by
  $h^{1/8}$ at equality. Conditioning on total $n$ costs only a
  polynomial factor in the resulting exponential tail.
* For an end sublist the horizon in step indices is at most $2MA/q$
  with $M=\sup f$ here. The sum of atom bounds is $O_f(\sqrt A/Q)$.
  In the rounded schedule argument, each independent window count
  occurs in at most two neighboring gap factors. Its bounded second
  moment suffices after summing over sublists. For deep cuts the
  likelihood comparison bounds a joint event with its specified total,
  so there is no inverse bridge probability. On very fine grids every
  deep cut except the last needs an observation in its next cell in
  the increasing orientation. Reverse the orientation on decreasing
  pieces. The enlarged schedule has bounded total Poisson mean.
* The marked-leaf additive $O(1+\log n)$ is absorbed since
  $S_Q\lesssim_f n$ and $T^2/\sqrt n=n^{1/6}$. The shell factors
  $b^{1/2}$ and $b^{1/4}$ absorb the extra logarithm. In the center,
  writing $h=n^\tau$, the power of the second fraction is
  $\tau+(\alpha+5\tau)/(4+2\alpha)-2/3-(5\tau-1)_+$.
  It peaks at $\tau=1/5$ with value
  $1/30-1/(2(2+\alpha))$, strictly negative precisely for $\alpha<13$.

These results cover the stated subclasses of the greatest-count
question in [issue 1](https://github.com/JonasMoss/phorogram/issues/1)
and [issue 5](https://github.com/JonasMoss/phorogram/issues/5).
The general positive nonuniform $H^1$ question and the full intermediate
visible-count comparison remain open.

## Finite checks

I reran `phase_check.py`, `ratio_check.py`, `tie_check.py` and
`subdivision_check.py` in [sim/transition](../sim/transition).
All passed, including the ramp value $1.0084424682573432$ at $d=2$.
I also independently enumerated all three-gap words of total rank
$3\le K\le8$, residues $0\le A<K$, $z=z_B=\sqrt2/20$ and $B=10^{14}$,
using exact comparisons in $\mathbb Q(\sqrt2)$. For either objective
the single-edge bound gives
$S^2/(2K)\le .15KS+K+.075K^2$ for $S=\sum|m|$, so enumeration through
$S\le\lceil .3K^2\rceil+2K$ suffices. I used moments through degree
$K$, which determine the multiset of $K$ slopes with repetitions by
Newton's identities. Among 292,568 candidates in 378 cases the exact
and moment-selected minimizer sets agreed, with
105 cases admitting more than one count. These are checks of local
identities only.
