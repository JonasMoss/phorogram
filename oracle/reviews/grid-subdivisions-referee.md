# Referee report on equal-height cuts in grid histograms

**Verdict.** I accept [the subdivision estimate](../notes/grid-subdivisions.md)
as a paper proof, including the extension to $0<\alpha<13$. I also accept
[the two quadratic counts](../notes/grid-ties.md) conditional on the
crossing and word transfer in [GP](../notes/grid-phase.md). I checked how
these arguments enter [the joint limit](../notes/grid-ratio-upper.md).
I found no unresolved gap in those deductions.

I reread the revisions to all three notes. They now give the two vanishing
grid ratios explicitly, impose the sample size needed by the tree bound,
treat the end and deep sublists separately, and specify the irrational
resolution convention. The joint argument now explicitly takes a supremum
of failure probabilities over resolutions and allows every initial phase
on the event for a given resolution. These changes resolve the scope and
bookkeeping concerns from my first reading.

The result answers the greatest-count part of
[issue 5, item 4](https://github.com/JonasMoss/phorogram/issues/5)
for the indicated class of densities. General strictly positive $H^1$
densities and the sharp middle constant remain open. This report checks
the applications of the cited probability results. It takes the Brownian
and tube theorems as inputs.

## Lean inputs and quantifiers

I checked the Lean source statements. I did not rebuild the library.
[GridFit](../lean/SharpRisk/FewBins.lean) compares the integrated
squared error against every grid partition.
[The extrema](../lean/GridGeneral/Basic.lean) count
[positive empirical masses](../lean/Count/Grid.lean).
Almost surely there are no observations on deterministic grid or dyadic
boundaries. Finite enumeration with deterministic tie breaking makes the
required choices measurable.

* Lipschitz continuity supplies $H^1$ and compact positivity supplies
  [the constant extension](../lean/GridH1/CountOrder.lean) required by
  `PosDens`. [Energy](../lean/GridH1/Energy.lean) gives a comparator
  with integrable bound on $nL$. Optimality transfers it to every fit.
* [NearNodes](../lean/GridH1/NearNodes.lean) requires $T\ge2$, $G\ge T$
  and $nw\ge2$. The same random variable bounds the number of leaves and
  the tree size for every fit and every finite subset of contacts at that
  level. Knots in $(0,1]$ have zero drift. Omit zero and charge its first
  transition separately. [MarkedLeaves](../lean/GridH1/MarkedLeaves.lean)
  takes local marks on the uniform probability scale. Map sites by $F$,
  using the right-closed cells of `treeCell`. A count difference between
  two sites in a cell uses only observations in that cell. The maximum
  defining $Z$ is a finite test on these increments. One may set the marks
  to zero on unused indices. The estimate is simultaneous over leaf
  subsets, so no independence from the selected partition is required.
* [FineUpper](../lean/GridH1/FineUpper.lean) puts the grid supremum
  inside the expectation. [FullCount](../lean/GridH1/FullCount.lean)
  bounds the least count in mean and both tails for deterministic grids,
  with constants chosen before the grid. Its scale equals $J$ on the
  interval in question. Sloped pieces imply nonuniformity.
* [EqualRun](../lean/GridH1/EqualRun.lean) has a `NearSlope` hypothesis
  for the one-sided test. The paper gives its own split argument under
  a lower derivative bound. Its log likelihood inequality matches
  `equal_run_log_likelihood` exactly. The new
  [SubdivisionWeight](../lean/GridH1/SubdivisionWeight.lean) gives a
  related continuation estimate with an additional energy condition in
  the level and a factor $h^{1/4}$ on ties. The length-only argument
  below works directly with [StrictLattice](../lean/GridH1/StrictLattice.lean).
  The full asymptotic deductions here are paper arguments.

## Subdivisions, §§1–2

For fixed positive heights, collapsing adjacent equals preserves all other
knots and heights. After collapsing consecutive empty bins the total bin
count is at most twice the occupied count plus one. An occupied bin outside the allowed
positive height range costs at least
$k\,\mathrm{dist}(a,[\lambda,M])^2/a\gtrsim_f k$ in $nL$.
This pays for all exceptional equal cuts even in a maximizing partition.

At a fixed level a long consecutive pair has endpoints in different
probability cells, with the possible exception of the initial point.
The knot cell indices are nondecreasing. Each change is used at most
twice, regardless of the number of cells jumped. Summing
$O_f(T^2/\sqrt{L_j})$ gives $O_f(J)$ also for $L_j=\epsilon 2^j h^2$.
Only boundedly many levels can be too short to use the tree estimate,
and then $h$ is bounded in terms of $f,\epsilon$.

For an unequal pair double the determinant strip width to include a
zero-gain merge. The signed lattice estimate applies to cumulative
integer endpoints, including zero bin counts. If $D<1$ the possible
continuations are empty. Otherwise
$$
 W D^{3/2}/\sqrt{\nu}\lesssim_f L_j^{5/2}/(n\nu)
 = L_j^{5/2}/h^5 .
$$
For equal heights the continuation is $(ip,iq)$ in cells and counts.
The sum of atom bounds is $O_f(\sqrt{L_j}/q)$.
After multiplying by the proposed weights the two sums over $j$ are
bounded by a constant times $\epsilon^{5/2}+\sqrt\epsilon h^{-1/8}$.
Choose $\epsilon$ once. This contracts for every $h\ge1$.

A path in this sum prescribes deterministic disjoint bins. Their
Poisson atom probabilities multiply even though the final optimizer
is selected retrospectively. For chains with first count at most $n$,
the sum of weighted probabilities is at most $2G(n+1)$.
Conditioning on total $n$ multiplies this by at most $C\sqrt n$.
The expectation of the positive part of the maximal log weight is
therefore $O(1+\log n)$. Combining with the level bound proves (3).
In particular the $1/(1+\log h)$ improvement follows using $b\le m$
as well as the term $b\log h$.

## Subdivisions, §§3–5

For distinct admissible fractions the height separation is
$\nu aa'|p/q-p'/q'|\gtrsim_f \nu/Q^2$. On complete bins of a monotone
interval the true adjacent mean differences telescope, and the fit is
ordered by the merge inequality. Bins crossing an interval edge and
turning points add only boundedly many exceptions. This gives a bound
on portions for each optimizer separately. The same local maximum $Z$
then bounds every portion, including those selected by an optimizer.

For a rising piece the exact split improves the fit whenever
$0<-D<2lr(\bar f_R-\bar f_L)/(l+r)$. The right side is at least
$clr/n$, greater than $2M\nu$ in the stated interior. The first negative
site after a deep zero would have to fall in this forbidden range because
a single downward step is at most $2M\nu$. Reflection gives the falling
case. The argument uses only grid sites between the two deep contacts.
One pays separately for each end of the list.

For the end test, summing the atom bound over step differences
$d\le 2MA/q$ costs $O_f(\sqrt A/q)$. Counting ordered subsets gives
binomial moments, with no extra factorial. For the deep test the
nonnegative bridge residuals multiply the nonpositive backward log-mean
differences in summation by parts. Thus the likelihood comparison is for
the joint event of the specified total and the one-sided path. Dividing
by the probability of the total would lose the uniform estimate.
Under the constant law the successive returns are stopping times and
the chance of a negative next step is uniformly positive. This gives
the claimed geometric bound, also for very small means.

The fine mesh case is essential for arbitrarily slow $h\to\infty$.
Round the two endpoints of each tested sublist on the local mesh.
For $d$ steps apart, the true spacing is $dq/a$, and interpolation
changes each time by at most $\delta$. Thus the gaps between their
windows have lengths $\gtrsim_f dq$. For a fixed schedule and chosen
indices, condition only on the counts in the chosen windows. The
intervening gaps are independent and there are at most $1+X_i+X_{i+1}$
admissible counts in each. Bounding this by $(1+X_i)(1+X_{i+1})$
explains why second moments suffice. If $K$ is the largest realizable
number of further hits for this schedule and $D_j$ counts the feasible
index subsets, then for $a_0=(2C_f B_Q)^{-1}$
$$
 \mathbb E(1+a_0)^K
 \le \sum_{j\ge0}a_0^j\mathbb E D_j\le2 .
$$
All subsets of one witnessing list remain feasible. They need no
independent choices of the first time. For deep cuts use the next
grid cell after each contact except the last. These cells lie between
the deep endpoints, so the enlarged windows can be clipped to the
deterministic block. Distinct windows are disjoint for sufficiently
large $2+h$, and the union has bounded mean count. The schedule count
is polynomial in $2+h$ since the span is $O_f(S_Q)$ and $q\ge1$.
These arguments establish (5) with the required logarithm after
taking the maximum.

For the assembly, $Q\gtrsim_f\max(1,\nu)$ gives $S_Q\lesssim_f n$.
Consequently $T^2/\sqrt{S_Q}\gtrsim_f n^{1/6}$ absorbs the additive
tree penalty $1+\log n$. The normalized per-class factor before
logarithms is $B_Q h/\sqrt{S_Q}=O_f(Q/h^{3/2}+h^{-1/4})$.
Its dyadic sum proves (6). In the strict middle range
$$
 0\le R-m^-\le m^+-m^-\le R-m^-+E .
$$
Markov's inequality and the two probability tails for $m^-/J$
give both directions of (1). For separated rational fits $R=m^-$,
and the lower mean bound gives the ratio of means. For the exponential
example equal losses would make the polynomial in $e^{1/G}$ with
coefficients $d_j$ minus a common rational vanish. Transcendence and
equal mass give identical functions. The same argument applies to
nonzero algebraic exponents. Small mixtures preserve the original
uniform slope bounds, and each pair excludes at most one mixing weight.

## Finite-order zeros, §6

On an outer shell $S_Q/b\le nr$ and the variation is $O_f(S_Q/n)$.
Replacing $A$ by $A_b$ multiplies its square root by $b^{-1/4}$,
while the node count gains $\sqrt b$. Both parts therefore sum over
shells even with the extra $\log(2+h+1/b)$. The schedule argument
still works since the block length is $O_f((2+h+1/b)^6)$.

In the central interval the outer quarters in the two averages have
a fixed relative mass and are separated by order $(l+r)/n$.
Integrating $x^\alpha$ between them gives the asserted contrast
even when one side is very short. The split threshold is at least
$c_f lr(l+r)^\alpha/n^{1+\alpha}$, giving $A_*$ as stated.
A polynomial union over the whole grid and Poisson conditioning
cost only $O(\log(2n))$ on the tail scale. In the sum over $Q$,
$\sum 1/Q\lesssim_f 1/\max(1,h^5/n)$. The second term increases
up to $h=n^{1/5}$ and decreases thereafter. Its power at the maximum
is $1/30-1/(4+2\alpha)$, negative exactly for $\alpha<13$.
The extra central term is uniformly $o(1)$ after normalization.
This calculation does not decide sharpness at 13.

## Quadratic ties and the joint argument

At a fixed total and irrational $z$, primary equality fixes the second
moment of the rank-weighted slope distribution. The lexicographic rule
fixes all higher moments. Interpolating the indicator of each atom on
the union of two finite supports determines its mass. The weak merge
inequality orders these slopes, so both paths have the same ordered
runs. Constant-slope subdivision preserves the linear part of the primary
score by $\sum k(i+j)=j_{\rm end}^2-i_{\rm start}^2$ on the run.
The integer interpolation condition is exactly the physical grid
condition after adding the integer baseline $B$ per rank.

The [renewal](../notes/renewal-fifth.md) split test forces both ends
of a long gap even at prescribed total. Merging across such a boundary
would contradict strict improvement on reinsertion. The largest-gap
correction in GP controls primary excess for either reward. On a short
run with the correct total, a secondary improvement is a valid local
replacement because the first differing moment adds. On a clean physical word
every bounded replacement is realized within the observation-free
windows, by GP §7. Full refinement and collapse have the same cumulative
curve, hence the same crossings and retained words. GP §8 can be applied
to the two endpoint envelopes separately. A bounded boundary allowance
per word disappears as the word length increases. Selecting the optimizer
maximizing the displayed error is legitimate by finiteness. The common
crossing bound gives uniform integrability for this choice as well.

The isolated pair event has probability $e^{-2}p$ per cycle. Dividing
by mean cycle length $1/p$ and multiplying by the phase length yields
(3). The odd split costs $1/2-z$ more than the merged increment near
$t=1/2$. Above $1/2$ any skipped return is between two unit gaps,
and an even merge can be undone without changing any comparison.
This confirms both saturation thresholds and the ramp value. For
fixed $d<1$, the supremum conclusion gives the limit of
$\mathbb E E/n^{2/3}$ by maximizing $r(H)-v(H)$.
Applying (6) first at fixed $d$ and then sending $d$ down to zero
uses no exchange of limits.

For the joint argument, [MC](../notes/mean-constant.md) Theorem 2
sums absolute leaf errors, so deterministic bounded root weights are
allowed. Proposition 6(ii) identifies both limiting curves from the
same location and Brownian path, which suffices at fixed smoothing
width. In the word argument the rational exclusions control nonzero
primary differences on retained short runs. At a persistent tie the
cleared polynomial has coefficient bound $\exp(O(L\log(2+h)))=M^{o(1)}$.
Its sign at $B'\asymp n/h^5$ agrees with its first nonzero moment
comparison. An identically zero difference invokes exactly the common
run argument above. [BL](../notes/borel-law.md) §§5–7 supply the
deterministic-level prefix construction. One event per word at its
assigned resolution suffices before conditioning. Finally (6) applies
to the two selected fits simultaneously, and `grid_count_full_probability`
controls the random denominator. The argument leaves the full middle
range for linear targets open.

## Finite checks

I reran `subdivision_check.py`, `tie_check.py` and `ratio_check.py` in
[the transition directory](../sim/transition/). All passed, including
24,258 ramp samples, 3,495 likelihood comparisons and 712 groups of
return paths. The ramp ratio at $d=2$ was $1.0084424682573432$.

As a separate check I enumerated all grid cut masks and count vectors
for $2\le n,G\le7$ and $f(x)=1+c(x^2-x+1/6)$ with $c=-5,10$.
Using the exact bin score $G^2k^2/l-2nGk\bar f$ gave 19,625 optimal
partitions on 12,786 sample and target pairs. Collapse, full refinement
and the merge inequality held throughout. At the 36,556 sites where
the exact threshold $2lr|\bar f_R-\bar f_L|/(l+r)$ in sample units
exceeded one cell of fitted mass, there was no forbidden residual.
These checks concern finite identities only.
