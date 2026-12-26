# Lean plan for the middle grid count

**Planning document.** The [paper argument](grid-middle.md) and
[referee reports](../reviews/middle-fresh-one.md) motivate these targets.
Stages 1–4 are implemented for the linear law $f(x)=1/2+x$.
[Main](../lean/GridMiddle/Main.lean) proves the lower tail and two-sided
mean order on $n^{3/4}\le G\le n^2/(\log n)^{21}$ for large $n$.
[Join](../lean/GridMiddle/Join.lean) extends the bounds through $n^2$
with a loss confined to the lower estimate. The sharp range includes the original
$[n^{8/9},n^{53/40}]$ target and the rounded four-thirds and three-halves grids.

## Public results

For the least occupied count [gridMinCount](../lean/Count/GridRange.lean),
[gridOrder](../lean/GridCounts/Order.lean) is $n^{4/15}G^{1/5}$.
The interface in `OracleCount.GridMiddle` uses `Room n G` for
$G\le n^2$ and $(\log n)^{21}G\le n^2$.

~~~lean
theorem grid_min_lower_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      n^3 ≤ G^4 → Room n G →
      (iidLaw linearLaw n).real
        {X | gridMinCount G X < c * gridOrder n G} ≤ δ
~~~

`grid_order_log` combines the half-probability instance with
[mean_of_half](../lean/GridFine/FineOrder.lean) and
[grid_min_upper_fine](../lean/GridFine/UpperFine.lean).
`grid_min_lower_four_thirds` and `grid_order_four_thirds` specialize
both conclusions to $G=\lfloor n^{4/3}\rfloor$ with scale $n^{8/15}$.
The corresponding `three_halves` results give $n^{17/30}$.
`grid_min_lower_below` and `grid_order_below` use common constants
for $G=\lfloor n^\alpha\rfloor$, $1\le\alpha\le b$ for each fixed $b<2$.
[GridMiddleCheck](../lean/GridMiddleCheck.lean) tests $b=1.99$ at the
scale $n^{997/1500}$ as well as the earlier $b=1.9$ interface.
The lower-tail probability
is evaluated separately for each deterministic grid.

Track the stronger paper target separately. For fixed positive $c$,
independent of $\delta$, require the failure probability to tend to
zero for every deterministic sequence with $G/n^{1/3}\to\infty$ and
$G/n^2\to0$. An expectation bound followed by Markov can give the
first interface while losing this quantifier. Keep a ledger of each
such use. Neither interface takes a supremum over data-chosen grids.
The eventual general result also needs each fixed $0<s<2$ and the
least count for the reflected same-sample Gaussian pilot, including CV.
Equality of leading constants is outside this target.

## Where the existing proof stops

* [FineScale](../lean/GridFine/FineScale.lean) bundles $4G\le n$,
  a cell-error budget and a deterministic bound on bad cells. Do not
  try to instantiate this record beyond its range.
* [fine_path](../lean/GridFine/FineLower.lean) uses
  [fine_cells](../lean/GridFine/FineActive.lean) to turn observations
  into active grid sites. Its additive error sums over all $G$ cells.
  For $G>n$ even a single observation in a cell can be exceptional.
  Start the new downstream argument at **okActive**, after this loss.
* [off_strip](../lean/GridFine/OffStrip.lean) excludes a deterministic
  small set and counts observations at small drift. It cannot simply
  take the random set where fitted heights are resonant. Use it only
  for the deterministic wide-spacing deletion, before treating the
  remaining slope classes.
* The paper's $h=(n^2/G)^{1/5}$ is a count radius. The field d.h of
  WalkData is the much smaller fractional strip $\beta$. Use names
  radius, strip, Q (window in cells), nu and T. In the middle band
  choose $Q\asymp Lh^2/\nu$, $\nu=n/G$, $\beta=D\nu/h$ with fixed
  large $L,D$. Prove rounding once, including
  $\sqrt{\nu Q}\asymp h$, $\sqrt{TG/Q}\asymp J$, $4G\le nQ$,
  $\beta Q\ge64$ and the curvature and entropy hypotheses of
  [fine_reward_mean](../lean/GridFine/FineReward.lean) and
  [fineStep_bounded](../lean/GridFine/FineCharged.lean).
  Use $n^2=Gh^5$ and $T^3=n$ before real-power algebra.

## Implementation order and acceptance tests

### 1. First patch — widen the charged bound

[FineCharged](../lean/GridFine/FineCharged.lean) now contains
`fine_charged_bound_sq` for $G\le n^2$. The original `fine_charged_bound`
is a wrapper. The state count $M=(G+1)(n+1)$ is at most $4n^3$, so
$D\sqrt n M\le4Dn^4$. The original coefficient $4+\log(4D)$ already
absorbs $1+\log(4D)+4\log n$ after multiplication by $1+\log n$.
[GridFineCheck](../lean/GridFineCheck.lean) checks the axioms of both
versions alongside the existing count theorems.

### 2. Prove the reduction before the supply estimate

[GridMiddle](../lean/GridMiddle.lean) works on the larger interval
$n^3\le G^4$, $G(\log n)^{21}\le n^2$. All probability statements are per
deterministic grid. Fix $l\ge6$ and $\kappa>0$.

* [Scale](../lean/GridMiddle/Scale.lean) uses
  $Q=\lceil l^2(G^3/n)^{1/5}\rceil$ and
  $\beta=\min(nQ^2/G^2,1/4)$. The window mass bound $4G\le nQ$
  lets [visited_grid_fine](../lean/GridFine/VisitedFine.lean) apply
  at every $Q2^k$. With $q=(G^3/n)^{1/5}$ and $\nu=n/G$, the identity
  $(\nu q)^5=(n^2/G)^2$ gives
  $H=\sqrt{\nu Q}\ge l(n^2/G)^{1/5}\ge(\log n)^2$ for large $n$.
  This suffices for
  [log_slack](../lean/GridMiddle/Parameters.lean). The proof uses $K=6\lceil T\rceil$ levels, absorbing
  the additive cost via $T=o(\sqrt{TG/Q})$.
* [Active](../lean/GridMiddle/Active.lean) proves the deterministic
  inequality from the active count, loss, charges and visited sites.
* [Conditional](../lean/GridMiddle/Conditional.lean) defines
  `ActiveSupply`. On a measurable event of probability at least
  $1-\delta/2$, every strict least-count minimizer must have at least
  $\kappa Q\sqrt{TG/Q}$ active sites with nonexceptional heights.
  Under this hypothesis `grid_min_lower_of_active` bounds the lower
  tail by $\delta$. The count constant may depend on $\delta$ through
  the level cutoff. Stage 4 supplies the event on the middle range.
* [Order](../lean/GridMiddle/Order.lean) takes $\delta=1/2$, so supply
  with probability at least $3/4$ suffices for the mean lower bound.
  The mean upper bound is unconditional.

[GridMiddleCheck](../lean/GridMiddleCheck.lean) checks axioms and
specializes the conditional theorem to $(n,G)=(k^a,k^b)$ for
$(a,b)=(9,8),(40,53),(3,4),(2,3)$. These tests cover exact powers.
The general reduction accepts any integer pair satisfying its inequalities.

### 3. Deterministic replacement and scale checks

[Replacement](../lean/GridMiddle/Replacement.lean) proves `tube_drift`
for the slope-one oracle with $\lambda=1/16$ and $\epsilon=1/128$.
The comparison uses `NearFit.replace_loss` directly. The normalized
distance is $a=A/n$ and the normalized mass discrepancy is
$z=(P-N)/n$. Empirical left counts fix both competing masses even
at an observation or an old cut. On each side the old height differs
from its outer value only within distance $a$ of the cut, giving
integrated absolute error at most $a^2/128$. Linearizing squared loss
at the competing height gives the contradiction for
$a^2/16\le z\le a^2/8$. No upper bound on the outer widths is needed.
Use `boundary_tube` on a full bin at a block boundary.

[GridHit](../lean/GridMiddle/GridHit.lean) uses $-\mathrm{drift}=P-N$.
Only increases are bounded by $C\nu$. The first site reaching $d$
therefore lies in $[d,2d]$ when $C\nu\le d$. The theorem
`no_upcrossing` combines this with the replacement comparison.

[Spacing](../lean/GridMiddle/Spacing.lean) proves the determinant
bound for distinct centers, the telescoping adjacent merge estimate
`block_variation`, and all six rational margins from the
[exact check](../sim/transition/middle_check.py). The theorem
`middle_powers` absorbs any fixed prefactor in the five power comparisons
for $A/L_b,d/h,U/A,\nu/d,\sqrt{L_b}n^{-0.32}$ uniformly over
$27/200\le x\le2/9$ and $3x\le y\le69/100$, where $x,y$ are the
exponents of $h,S$. Stage 4 uses direct logarithmic estimates for the rounded blocks.

### 4. Supply the active sites

**Proved for the linear oracle.** Write $T=n^{1/3}$, $\nu=n/G$,
$H=\sqrt{\nu Q}$, $R=\sqrt{TG/Q}$ and $a=H/16$. The fixed constants
$\kappa,K,L$ in [site_supply](../lean/GridMiddle/Residual.lean) work
for every fixed $l\ge32$. The sample size threshold may depend on $l$.
For $n^3\le G^4$ and $G(\log n)^{21}\le n^2$, with arbitrarily high probability
every minimizer with $m<\kappa R$ bins has at least $2\kappa QR$ sites
in the combined good and residual counts.

1. [WindowCount](../lean/GridMiddle/WindowCount.lean) bounds the chance
   that any translated $b$-cell window exceeds $u$ observations by
   $G\exp(4\nu b-u)$ under the fixed sample law. This includes windows
   reaching past the last grid site.
2. [Transfer](../lean/GridMiddle/Transfer.lean) sends observation $i$
   to the $b$ indices starting at $\lfloor GX_i\rfloor$. At a given
   index all preimages lie in one window. If a candidate leaves the bin,
   charge it to one of the $b$ indices starting at that bin's right end.
   Thus $b|S|\le u(\#\mathrm{nearSites}+mb)$. The site filter retains
   the drift bound and a local height cutoff. There is no conversion
   between sample count and Lebesgue time in this step.
3. [Cover](../lean/GridMiddle/Cover.lean) keeps the harmonic sum over
   denominators in [badCells_sum](../lean/GridFine/BadCells.lean).
   [StripSupply](../lean/GridMiddle/StripSupply.lean) applies off_strip
   outside this deterministic cover and uses $u=8a$.
   [Parameters](../lean/GridMiddle/Parameters.lean) takes
   $b=\lceil a/(2\nu)\rceil$, so $a/2\le\nu b\le a$ and
   $QR\le32T^2 b$. The auxiliary width is $\beta=\sqrt{K\nu/T}$,
   with $W=\lfloor\mathrm{strip}\, Q/\beta\rfloor$. The cover includes
   both the $M/T$ widening and rounding at cell endpoints.
4. [Residual](../lean/GridMiddle/Residual.lean) splits the surviving
   sites using the original BadHeight tolerance. A residual denominator
   satisfies $K\nu r^2>16T$, hence $G/r^2<K n/(16T)$. The site has
   drift at most $H$ in absolute value and fitted height within $L/T$
   of the density at that site. [Visits](../lean/GridMiddle/Visits.lean)
   reduces the lower tail at failure probability $\delta$ to
   `FewVisits` at $\delta/4$, and the mean lower bound to `FewVisits`
   at $1/8$. This reduction requires the visit bound only for strict
   least-count fits with $m<\kappa R$.
5. [Overlap](../lean/GridMiddle/Overlap.lean) proves the unconditional
   lower tail and two-sided mean order for $n^3\le G^4$ and
   $G^9\le C n^8$ for every fixed integer $C\ge1$. Choose $l$ large
   enough after fixing $K,C$. Then $K\nu\le T\,\mathrm{strip}^2$,
   so $r\le4/\mathrm{strip}$ precludes a residual denominator.
   This does not raise the upper exponent. The separate regression at
   $n=k^3,G=k^4$ checks the conditional scale $k^{8/5}$.

**Discrete occupation and oscillation in Lean.** The following route
works directly on the grid for the linear oracle. Write $H=\sqrt{\nu Q}$,
$\nu=n/G$, and $T=n^{1/3}$. Here $R$ denotes a denominator scale.

6. [HitTail](../lean/GridMiddle/HitTail.lean) and
   [Occupation](../lean/GridMiddle/Occupation.lean) stop at a specified
   hit. Independent increments bound the expected number of subsequent
   hits. Iteration gives a geometric tail.
   [Affine](../lean/GridMiddle/Affine.lean) anchors a line at an observed
   count and rounds its slope. The finite union bound survives conditioning
   on the sample size.
7. [Trials](../lean/GridMiddle/Trials.lean) allows overlapping probes.
   [Swings](../lean/GridMiddle/Swings.lean) uses adjacent windows of $Q$
   cells with centered counts in $(20H,22H)$ and $(-50H,-48H)$.
   [ForceSwing](../lean/GridMiddle/ForceSwing.lean) controls intervals
   without a successful probe, simultaneously over the candidate lines.
   [Interior](../lean/GridMiddle/Interior.lean) converts success in the
   interior of a nearly flat run to a forbidden upcrossing.
8. [RunOccupation](../lean/GridMiddle/RunOccupation.lean) controls the
   ends. [RunBound](../lean/GridMiddle/RunBound.lean) combines both ends
   with the interior. In a single bin the selected sites have diameter
   at most twice the height tolerance because the density has slope one.
   Thus the bound also applies to arbitrarily long individual bins.
9. [Band](../lean/GridMiddle/Band.lean) assigns each site to the block of
   $J$ cells containing its bin's left knot. At most one bin starting in
   that block reaches the next block. For the remaining bins the merge
   bound and rational separation force the extreme selected bins to share
   a center. Monotonicity controls the run between them. On one event of
   probability at least $1-\varepsilon$, every fit and every band satisfying
   `BandScale` has at most $2\,\mathrm{visited}(g,m,J)\,\mathrm{runBudget}$
   selected sites. The grid and window are fixed before sampling.
10. [BandSum](../lean/GridMiddle/BandSum.lean) proves `residual_dyadic`
    and `fewVisits_of_cover`. The latter sums integrable bounds from
    `visited_grid_fine` before applying Markov's inequality. The finite
    family costs no extra probability union bound. At a selected site
    the fitted height $u/\nu$ is at most $3/2+L/T\le2$. The numerator
    $p\ge1$ and $\mathrm{strip}\,Q\ge64$ give $ur>1/2$ from
    $|ur-p|<32/(r\,\mathrm{strip}\,Q)$. Thus $r<2R$ implies
    $1\le 8\nu R$. The cover only needs heights satisfying the
    selection bound. An unrestricted cover would lose this cutoff.

**Deterministic cover in Lean.** The following estimates include the
fixed constants and rounding. Put $N=\log n$, $x=(2N-\log G)/5$ and
$y=\log G-2\log R$. These are natural logarithms.

11. [LogScale](../lean/GridMiddle/LogScale.lean) fixes $l=32$ and derives
    $3x-100\le y\le\min(.6668N,5x+14)$ for retained dyadic levels.
    The second upper bound uses the positive numerator cutoff. It bounds
    $v=64/(\nu R^2\,\mathrm{strip}\,Q)$ using the actual rounded window.
12. [Rounded](../lean/GridMiddle/Rounded.lean) chooses
    $A=\exp(\max(5x/2+100,y-x+300))$,
    $D=\lceil 2A/\nu\rceil$, $J=\lceil A e^{.491x}/\nu\rceil$.
    It proves every `BandScale` condition, $4G\le nJ$, and
    $e^{.49x}\max(D,Q)\le J\le G$.
13. [Charge](../lean/GridMiddle/Charge.lean) bounds each band's expected
    charge by $\kappa Q\sqrt{TG/Q}(\varepsilon/2)e^{-x/1000}$.
    Since $x\ge(21/5)\log\log n$, each logarithmic probability budget
    plus one is eventually at most $e^{.24x}$. The square root of the
    block ratio in step 12 supplies $e^{.245x}$.
    [Dyadic](../lean/GridMiddle/Dyadic.lean) counts the span between
    the first and last retained levels. Their $y$ values differ by at
    most $2x+114$, so at most $2x+115\le e^{x/1000}$ levels contribute
    for sufficiently large $x$.
    `middle_visits` discharges `FewVisits` on the entire stated range.

### 5. Quadratic grids and the remaining joins

[Quadratic](../lean/GridMiddle/Quadratic.lean) supplies the fixed-constant
lower bound for all grids $G\ge Dn^2$ at once for any fixed $D>0$.
See the [multiplicity argument](grid-quadratic.md).

[Join](../lean/GridMiddle/Join.lean) uses the crossing estimate with its
explicit grid dependence. Put $r=n^2/G$ and $S=n^{4/15}G^{1/5}$.
For $n^{3/4}\le G\le n^2$, `grid_order_join` proves
$$
 cS/P\le \mathbb E[\mathrm{gridMinCount}]\le CS,\qquad
 P=\begin{cases}1&r\ge(\log n)^{21},\\r^{3/10}&1\le r<(\log n)^{21}.\end{cases}
$$
The lower tail in `grid_min_lower_join` uses $c_\delta S/P$.
Since $P\le(\log n)^{63/10}$, `grid_order_subpower` allows $n^\varepsilon$
in place of $P$ for every fixed $\varepsilon>0$ eventually.

The constant-factor question remains for $r\to\infty$ below the cutoff.
For example, $G=\lfloor n^2/\log n\rfloor$ loses $(\log n)^{3/10}$
asymptotically in the lower estimate. The conjectured scale remains $S$.
Counting the bands more carefully alone cannot finish the argument.
Stage 3's window estimate still pays for every possible starting site,
and stage 4's probability budgets still grow with $\log n$. For a proof
uniform in slowly diverging $r$, both costs need new bounds.

* **Upper join.** The reviewed paper route uses [intermediate transfer](intermediate-transfer.md)
  from $n^{3/2}\log^{18}n$ and [renewal transfer](renewal-transfer.md)
  from $n^{1.99}$ to $o(n^2)$. Track the exact overlap lemmas. Audit
  [BorelCounts](../lean/BorelCounts.lean) against the needed uniform
  word estimates before treating any return theorem as available.
* **Pilots and slopes.** Move from linearLaw to the density family and
  [gridMinOf](../lean/GridGeneral/Basic.lean). Replace whole-chain
  strictness by disjoint retained runs and a common empirical fit.
  Carry a local derivative interval for the target through the patch
  and charge lemmas. Prove selection-uniform bounds before allowing
  data-chosen bandwidths. The lower join uses
  [pilot_upper_all](../lean/PilotFine/Main.lean) and the Bernstein
  envelope in grid-middle. The upper range needs the shell theorem
  for measurable choices. Inspect [PilotCv](../lean/PilotCv.lean)
  separately for probability localization versus the stronger tail
  needed for means. Do not silently upgrade the failure-dependent
  constants of [PilotLower](../lean/PilotLower/Main.lean).
* **Fixed lower constant.** Replace each loss depending on $\delta$
  by concentration or a vanishing remainder. In particular revisit
  the visited-level tail and energy comparator. Check the quantifier
  order in the final theorem before advertising the paper conclusion.

## Verification

Use the repository's pinned Lean toolchain from the repository root.
First run the baseline, then the new targets once registered.

~~~sh
lake build GridFine
lake env lean oracle/lean/GridFineCheck.lean
lake build GridMiddle
lake env lean oracle/lean/GridMiddleCheck.lean
python3 oracle/sim/transition/middle_check.py
~~~

In GridMiddleCheck print the signatures and axioms of the widened
charge lemma, the conditional reduction, and each unconditional public
theorem. Require no sorryAx, no new axioms, no unproved inputs in final
signatures, and unchanged GridFine checks. The Python checks are
regressions for the paper scales and arithmetic only.
