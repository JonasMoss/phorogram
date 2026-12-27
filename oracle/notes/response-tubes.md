# Localising the Gaussian scale score near selected cuts

The [finite Gaussian score bound](#finite-gaussian-score-bound) is **Lean**.
It proves (1) uniformly for a family of grids including the one below.
The passage to the [unit-increment condition](response-profile.md#the-exact-obstruction)
for the [compact Wiener pool](response-dilation.md#the-compact-wiener-pool)
is also **Lean**, including the left derivative convention. The
[AI referee check](../reviews/price-brownian.md) covers the paper argument.
No human has read these proofs.
The paper argument uses the translated-grid estimate of [the long calculation](critical-long.md)
and the [homogeneous pressure and dilation estimates](response-dilation.md).

There are two routes for controlling the fine scale score. The
proof below uses predictable tests. The [convex hull proof](response-hull.md)
instead projects the score onto the observed contact points.
Both use the phase prediction and count comparison below.
The [band reduction](response-fine.md) is optional.

The [Lean score comparisons](../lean/Penalised/FastBridgeScore.lean)
prove the refresh bound assuming cancellation and the exterior
slope sandwich assuming approximate supports. The [Lean path
comparison](../lean/Penalised/FastInterlace.lean) gives the
combinatorial part of the count discrepancy.
[PressureScore.identity](../lean/Penalised/FastPressureScore.lean)
proves the finite Gaussian derivative formula, including for the
[winning count](../lean/Penalised/FastPressureGrid.lean).
[PressureCount.jump](../lean/Penalised/FastPressureCount.lean)
gives the final four-price comparison from approximate tuples.
The [refresh calculation](#gaussian-redraw) proves (1)
from local hypotheses, including the weighted retention estimate.
The [Lean pruning proof](#pruning-estimates) verifies
(3) for winning cuts on the full menu and proves (4) for the dyadic
cells. It uses a fixed-window length margin that suffices for pruning.
The [Lean rigidity proof](#grid-rigidity) establishes (2)
and the winning phase classes. The [Gaussian prediction proof](#prediction-for-coupled-gaussian-grids)
gives the sparse pilot. The [total count comparison](#total-count-comparison)
and [dyadic rotation](#dyadic-rotation) verify the count and support
estimates for one joint plan. The [remaining comparisons](#outstanding-steps)
concern the empirical histogram.

[Additional Lean lemmas](../lean/Penalised/FastPhasePrediction.lean)
bound label disagreement under the conditional concentration
and comb gain hypotheses. [Predictable pruning](../lean/Penalised/FastPrunedScore.lean)
gives the second-moment identity and a deterministic selected-cell
bound. See the [audit](../reviews/price-brownian.md) for their scope.

## The finite experiment

Take $p\to\infty$, $k=\lceil p^{1/3}\rceil$, $m=k\lceil p^8/k\rceil$,
and dyadic mesh $d$ between $p^{-30}/2$ and $p^{-30}$. Use cuts
on that mesh, lengths in $[1/2,2]$, on $[0,m]$. Let $C$ be the
optimal count in the unit-price experiment at noise
$\tau=q^{-1/2}$, $p-1\le q\le p+2$. As before, maximise
$$
 \sum_{[x,y]}\left(\frac{(Y(y)-Y(x))^2}{y-x}-1\right),\qquad
 Y(x)=\sqrt6\,x^2/2+\tau W(x).
$$
Ties between distinct partitions have probability zero by the
finite Gaussian density and distinct quadratic forms (their
step-function projection spaces differ). For the count arguments
in Lean we use [the fewest bins among maximisers](../lean/Penalised/FastPressureGrid.lean).
This gives [count stability](../lean/Penalised/FastRefreshTies.lean)
even on ties when the two winning scores transfer. All comparisons below
are at one noise level at a time, with uniform constants.

**Finite experiment (Lean).** The [score bound](#finite-gaussian-score-bound) gives
$$
 |\partial_{\log\tau}\mathbb E C|=o(m).                           \tag{1}
$$
The finite-dimensional Gaussian scale derivative is
$\mathbb E[C\sum_i(Z_i^2-1)]$ for independent standardised
Gaussian coordinates of the mesh increments, in any fixed
orthonormal basis. This follows by differentiating the density
with the optimiser evaluated on the scaled increments. Differentiate
this full density first. The pilot, classes and tests below are
introduced only to estimate that derivative at a fixed $q$.
No derivative passes through the classification.

Split into blocks of length $k$. We will bound the contribution
of each interior block by $o(k)$ uniformly. Throughout, high
confidence means failure $O(p^{-200})$, with constants increased
as needed for polynomial union bounds. Such failures are negligible
even against $2m$ times any score sum used below by Cauchy–Schwarz,
since there are $O(p^{39})$ coordinates.

## Local rigidity

With high confidence every consecutive run of $k$ bins has
$$
 \sum (z_i-1)^2\le C(\log p)^2/k .                               \tag{2}
$$
Here $z_i$ are lengths. Indeed compare with equally spaced bins
of count nearest the span, rounding their interior cuts to the
mesh. Their squared deviations sum to $O(1/k)$.

Use the translated regular-grid estimate with $q$ there set to 1.
For a run with mean squared deviation $E$, the absolute cross sum
per bin is at most $C\sqrt{\log p}(k^{-1/2}+\log p\,E^{1/4})$.
The same proof works at this length: start with the translated
regular chain of $k$ terms and halve recursively, using the
Gaussian bounds at all starts on the polynomial size mesh
(unit translations preserve the mesh). Extend the motion beyond
the horizon for auxiliary chains if needed. For the comparator
the entire cross sum is a single centred Gaussian of variance
$O(k)$ for each fixed pair of mesh endpoints. A polynomial
union bound over pairs gives $O(\sqrt{k\log p})$ simultaneously.
The single noise
squares are $O(\log p)$ uniformly. The cubic identity and
optimality therefore give
$$
 E\le C[k^{-2}+\tau\sqrt{\log p}(k^{-1/2}+\log p\,E^{1/4})
                   +\tau^2\log p].
$$
Absorption proves (2).

[RigidityTheorem.run_bound](../lean/Penalised/FastRigidityTheorem.lean)
proves (2) for all runs of up to $k$ bins at once, uniformly over the
comparison interval, with failure at most $p^{-226}$. Its proof uses
a discrete primitive and constant continuation past the horizon.
The translated-chain estimate controls the comparator on the same event.

In particular lengths are in $[0.95,1.05]$ eventually, and counts
in every block differ from $k$ by $O(\log p)$ by Cauchy–Schwarz.
For any two realisations with the correct marginal laws agreeing
in increments off a block, the **total** counts differ by
$O(\log p)$ with high confidence. On each unchanged side the two partitions share the outer
endpoint. The [single exchange](#total-count-comparison) uses that
endpoint and handles ties. A vertical shift on the right preserves
all the relevant increments.

## Predicting the phase from coarse observations

Fix one block. Use dyadic coarse cells of length $A\asymp p^{-1/6}$
inside it. Reveal exterior increments and the increments on these
cells. The remaining variables are independent standard normals
giving the midpoint innovations in each cell, recursively down to
$d$. A pilot path uses fresh independent innovations conditional
on the revealed data. The coarse part of the scale score on this
block contributes at most $O(\log p\sqrt{k/A})=o(k)$ to (1):
subtract the count after independent replacement of the whole
block, then use the total count bound and Cauchy–Schwarz.

Divide the block into $J=\lceil p^{1/60}\rceil$ segments of
length $r=k/J$, and put $b=p^{-1/200}$. By (2) the cuts of
the optimum within each segment have phases modulo one in a
single arc of radius $C\log p/\sqrt J=o(b)$, by summing the
length deviations. Each segment contains many cuts. Choose a
deterministic circle grid of spacing between $b/2$ and $b$.
Assign to each segment the label nearest its first cut phase.
All its cuts then have phases within $b$ of that label.

**Prediction claim.** For two paths with the same revealed data,
each having the correct marginal including those data, the labels
agree to within $10b$ simultaneously in all segments except with
probability $O(p^{-c})$ for some absolute $c>0$. No conditional
independence between these two paths is needed.

For each segment and label take the maximum score constrained
to lengths in $[0.95,1.05]$ globally and phases within $b$ of
that label on this segment. Ignore empty classes. In the
height representation $2h\Delta Y-h^2 z-1$ require each height
within $1/4$ of $\sqrt6$ times its bin midpoint. Actual optima
still qualify for their own classes at high confidence by the
uniform Gaussian increment bound. Adjacent heights now increase
by an amount between two positive absolute constants for every
candidate. The constrained score as a function of the unrevealed
normals is Lipschitz with constant $C\tau\sqrt{kA}$. Indeed a
fixed choice uses the bridge values only at cuts, with coefficients
$2\tau(h_{\rm left}-h_{\rm right})$. At most one cut is inside
each cell and its bridge variance is at most $A$. Take the
supremum of these affine functions. Gaussian concentration and
a polynomial union bound show that each score is within
$D=C\tau\sqrt{kA\log p}$ of its conditional mean at high
confidence.

Two labels separated by more than $10b$ cannot both win on
the two paths unless their conditional means are within $2D$.
To bound this probability take a nonnegative piecewise linear
comb on the coarse grid, zero off the segment. On grid points
of phase within $2b$ of the first label it takes value one,
falling linearly to zero by distance $4b$. Set the first and
last intersected coarse cells to zero. Starting at their inner
ends, multiply the plateau by a taper increasing from zero
to one over one unit inward at either end. Interpolate on the coarse mesh.
It is one at every admissible first-class cut more than two units
from the ends and zero at all second-class cuts. Its derivative
has $L^2$ norm at most $C\sqrt{r/b}$, by the support length and
slope bounds. Translate $W$ **down** along this comb normalised
to unit derivative norm. This varies one standard Gaussian
coordinate in the revealed space and leaves all bridges fixed.

For every increase $t>0$ of this coordinate the first score gains
at least $ct\tau\sqrt{rb}$, uniformly over all choices and all
bridges, and the other score is fixed. The same lower slope holds
for the difference of conditional means. By the bounded Gaussian
density the near-tie probability is $O(D/(\tau\sqrt{rb}))$.
Summing over pairs and segments costs
$$
 O(J b^{-2}\sqrt{JA\log p/b})=O(p^{-c}),
$$
as claimed.

**Alternative verified reduction.** The [conditional Lean proof](#a-conditional-prediction-theorem)
only needs a second moment for the prediction miss. Clip the standard
bridge inputs at $\pm\sqrt{700\log p}$ before computing the centers.
The same comparison in the revealed coordinate holds for these centers.
One-sided Efron–Stein bounds the clipped variance by
$O(\tau^2 k A\log p)$. With $g$ the lower gain per unit of the
revealed normal, take $D=gp^{-9/200}$. Chebyshev, the clipping error
and the normal near-tie bound together cost $O(p^{-9/200})$ per pair,
leaving an eventual $p^{-1/60}$ after the union bound. The
[coupling argument](#prediction-for-coupled-gaussian-grids) verifies
the comb and bridge hypotheses and includes the two rigidity failures
in this bound. The separate total count comparison needs its own
high-confidence estimate.

Select all coarse cells meeting phases within $12b$ of the pilot
label on their segment, including cells across a segment edge
when either segment selects them. There are $O(kb/A)$ such cells.
The genuine optimum uses only selected cells for its block cuts
except with polynomially small probability. The same holds for
the optimum after independently refreshing **only unselected**
bridges: conditional on the pilot and the revealed data, the
refreshed bridges still have the original product law. Thus the
two counts are identical outside a polynomially small event.
Indeed both optimisers then use only unchanged values. Choosing
the fewest bins on ties gives the same count even at a tie.

## Pruning the fine score

It is essential to reduce the dimension **before** paying for
prediction failures. Put $a\asymp p^{-1/3}$ dyadic. For dyadic
parent lengths $h=A,A/2,\dots,2d$, use a predictable test for
the midpoint innovation on $[x,x+h]$ based on all values on
the $h$ grid. Outside the block these are already revealed.
Retain all nodes with $h\ge a$. Discard nodes within distance
$1/4$ of a global horizon endpoint, where there are no interior
cuts on the regular event (this exception is needed only for
$h<a$). Otherwise for $h<a$ require in **both** directions
$$
 W(x\pm jh)-W(x)\ge
 -C\sqrt{\log p}\left(\sqrt h+jh/\sqrt a\right),
 \qquad 1\le j\le a/h.                                           \tag{3}
$$
A node failing the test cannot contain a selected interior cut
at high confidence. To see this, at such a cut $t$ use the
supporting line for $Y$ from the double-swap argument at $t\pm a$.
Its slope differs from $\sqrt6\,t$ by at most
$C(a+\tau\sqrt{\log p/a})$, by the simultaneous increment
bound at distance $a$. At $x\pm jh$ the same supporting inequality,
after subtracting the parabola and dividing by $\tau$, gives
(3), using $|x-t|\le h$, $a^{3/2}\asymp\tau$ and the simultaneous
bound $|W(x)-W(t)|\le C\sqrt{h\log p}$. All these tests use
feasible grid moves. The Gaussian bounds follow by a union bound
over a polynomial number of grid points.

In the expectation against $C$, discarding the corresponding
score terms costs $o(1)$ per block. For each failed test resample
that one innovation, leaving descendants' *standardised* innovations
unchanged. The test is unchanged and the replacement count is
independent of this coordinate jointly with the test. Both
optimisers avoid the node interior except on a high-confidence
failure, so their counts coincide as the perturbation is supported
there. Cauchy–Schwarz and summation over the polynomially many
nodes give the assertion.

For a coarse cell $I$ let $M_I$ count retained innovations.
Uniformly over cells,
$$
 \mathbb E M_I^2\le C(A/a)^2(\log p)^{C_1}.                      \tag{4}
$$
Indeed the probability of the one-sided test truncated at
$h\le R\le a$ is at most $C\log p\sqrt{h/R}$. For
$R<2h\log p$ this is trivial. Otherwise use just the first
$\lfloor R/(h\log p)\rfloor$ grid steps, with total duration
comparable to $R/\log p$. Between grid points pay an additional
$C\sqrt{h\log p}$ by reflection and a union bound, at failure
$O(p^{-200})$. Thus a Brownian motion with positive drift
$\mu=C\sqrt{\log p/a}$ must stay above $-u$, $u=C'\sqrt{h\log p}$,
up to that duration $T$. The reflection formula gives probability
$\Phi((u+\mu T)/\sqrt T)-e^{-2\mu u}\Phi((-u+\mu T)/\sqrt T)$,
bounded by $C u/\sqrt T+2\mu u$ as required.

There is also a [direct grid proof](../lean/Penalised/FastSurvivalMoment.lean).
Write $X(s)=W(s)+\mu s$, take $D$ an integer multiple of $h$ with
$\sqrt D\ge u$ and $D\asymp h\log p$, and put $k'=\lfloor R/D\rfloor$.
If $k'=0$ use the trivial bound. At each $iD$ for $0\le i<k'$, ask
for a Brownian increment of at least $2\sqrt D$ over the next block,
followed by a fresh copy of the one-sided grid test from $(i+1)D$.
Use an auxiliary path long enough to run each test in full. Each
success has probability $\Pr(Z\ge2)$ times the desired probability
for $Z$ standard normal. It forces $X(jD)\ge X(iD)+\sqrt D$ for
every $i<j\le k'$. Thus the number of successes times $\sqrt D$ is
bounded by the range of $X$ up to $k'D$. Its expectation is
$O(\sqrt{k'D}+\mu k'D)$, giving the same one-sided estimate.
The trials need no mutual independence.

For one node multiply the two independent side bounds at $R=a$.
For two nodes at separation $v\ge 3h$, use the outer sides at
$R=a$ and the two inner sides at $R=\min(a,v/3)$, all on disjoint
increments. This gives joint probability at most
$C(\log p)^4 h^2/(a\min(a,v))$. For closer pairs use the single
bound $C(\log p)^2h/a$. Summing over $O(A/h)$ nodes at the level,
and separations $v=jh$ within the cell, costs at most
$C(\log p)^5[(A/a)^2+A/a]$. Sum levels by Cauchy–Schwarz,
including the deterministic $O(A/a)$ coarser nodes, to get (4).

## Combining prediction and pruning

Write $S_{\rm in}$ and $S_{\rm out}$ for the sums of retained
$Z_i^2-1$ on pilot-selected and unselected cells in this block.
Reveal the pilot before generating block bridges, then generate
the genuine innovations level by level. Selection is known and
retention is predictable. Orthogonality gives the second moment
of either sum as twice the expected retained count in that group.
In particular
$$
 \|S_{\rm out}\|_2\le C\sqrt{k/a}(\log p)^{C_2},\qquad
 \|S_{\rm in}\|_2\le C b^{1/4}\sqrt{k/a}(\log p)^{C_2}.
$$
For the second bound use
$\sum_{I\ {\rm selected}}M_I\le
 (Ckb/A)^{1/2}(\sum_I M_I^2)^{1/2}$ and (4). This avoids
assuming that pilot selection is independent of local geometry.

Against $S_{\rm in}$ subtract the count with the entire block's
bridges independently refreshed. Against $S_{\rm out}$ subtract
the count with only the unselected bridges independently refreshed.
Both subtracted expectations vanish. In the latter case condition
on revealed data, pilot, selected bridges and fresh unselected
bridges. The original unselected innovations still have product
law and each retained score has conditional mean zero by revealing
these innovations in order. This remains true for tests using
neighbouring cells.

By the count discrepancy bound the first count difference has
$L^2$ norm $O(\log p)$. The second vanishes except with probability
$O(p^{-c})$ by prediction, and is bounded by $O(\log p)$ except
on high-confidence failures. Its norm is $O(p^{-c/2}\log p)$
after decreasing $c$ if needed. Cauchy–Schwarz bounds the two
contributions together by
$$
 C\sqrt{k/a}(\log p)^{C_3}(b^{1/4}+p^{-c/2})=o(k),
$$
since $\sqrt{k/a}\asymp k$. In particular the union bound in the
prediction step costs $O(p^{-11/240}\sqrt{\log p})$, and
$b^{1/4}=p^{-1/800}$ absorbs any fixed power of $\log p$.
Together with the coarse contribution
and discarded terms this proves (1). The argument works also on
the two terminal blocks, with fixed end buffers for interlacing.

## From the derivative to the pressure

**Endpoint counts (Lean).** Under the [finite Gaussian score hypotheses](#finite-gaussian-score-bound)
write $g$ for the mean winning count per length on the fixed grid.
By the mean value theorem [FlankTheorem.counts](../lean/Penalised/FastFlankTheorem.lean)
gives, uniformly for all sufficiently large $p$,
$$
 p\left|g((p-1)^{-1/2})-g((p+2)^{-1/2})\right|\le180p^{-1/2500}.
$$
Thus the expected counts per length differ by $o(1/p)$ before
introducing the limiting Brownian model.

**Brownian pressure (Lean).** Use $F$ and $K$ from the
[compact Wiener pool](response-dilation.md#the-compact-wiener-pool).
Take the supporting slope $j(p)=-X-2p^{-1/2}Q$ of the fixed
[active tuple](../lean/Penalised/FastPressureTuple.lean) at $p^{-1/2}$,
$p\ge1$. For all sufficiently large real $p$,
[WienerTheorem.jump](../lean/Penalised/FastWienerTheorem.lean) gives
$$
 0\le \sqrt p\,[j(p+1)-j(p)]\le720p^{-1/2500}+184K/\sqrt p .
$$
The limit in [condition (3)](response-profile.md#the-exact-obstruction)
holds for **every** choice of supporting slopes, including
$j(p)=F'_-(p^{-1/2})$. See [WienerSlope.any_support and left_increment](../lean/Penalised/FastWienerSlope.lean).
The slopes at the two inner prices lie between the chosen slopes
at $p-1$ and $p+2$. Thus three unit steps suffice even at a corner.

**Endpoint trials (Lean).** For a grid satisfying the
[finite score hypotheses](#finite-gaussian-score-bound) with $H\ge p^8$
and $d\le p^{-30}$, take the expected tuple per length of its winner.
For all sufficiently large $p$, uniformly for $t$ in the stated amplitude
window, [WienerTheorem.trial](../lean/Penalised/FastWienerTheorem.lean)
verifies the [two cost tests](response-profile.md#from-a-finite-gaussian-count-to-supporting-slopes)
and exact count identity. The [explicit grid family](../lean/Penalised/FastFlankExample.lean)
satisfies these assumptions. The proof uses three facts.

* Sampling Wiener increments gives the prescribed Gaussian law.
  A [telescoping potential](../lean/Penalised/FastWienerCost.lean) converts
  the maximised grid score into the minimised Brownian cost on every path.
  [WienerAverage.counts](../lean/Penalised/FastWienerAverage.lean) preserves
  the mean count with the original tie rule.
* [Round down](../lean/Penalised/FastWienerFloor.lean) all endpoints of
  a continuous competitor. Both width limits are mesh multiples.
  Put $\delta=p^{-6}$. Sum the eighth powers of the maximum displacement
  from the left endpoint of each mesh cell, including one extra cell.
  The [expected sum](../lean/Penalised/FastWienerGrid.lean) is
  $(m+1)d^4\,\mathbb E\sup_{0\le x\le1}|W(x)-W(0)|^8\le\delta^{10}$
  eventually. If the sum is at most $\delta^8$, every moved endpoint
  changes the path value by at most $\delta$. The [per-bin comparison](../lean/Penalised/FastWienerMove.lean)
  then costs at most $\delta$ times the corresponding slot bound.
  On the other paths [Young's inequality](../lean/Penalised/FastWienerError.lean)
  controls both absolute costs. The resulting cost error per length is at
  most $(2K+4)\delta+C_{\rm cut}/H$, eventually at most $p^{-4}$
  by [WienerNear.near](../lean/Penalised/FastWienerNear.lean).
* For dilations $(1\pm p^{-2})^2$ the [narrow widths](#what-holds-for-the-full-menu)
  remain legal. Replace the winner on the rigidity failure by a fixed
  narrow partition taken from a good path. This modified rule is measurable.
  Apply [Brownian scaling](../lean/Penalised/FastWienerStretch.lean) and
  compare its expected cost with $F(t)$. The [rare-event bound](../lean/Penalised/FastWienerRare.lean)
  controls the cost of the substitution on a set of probability at most
  $p^{-226}$. [WienerWide.eventual](../lean/Penalised/FastWienerWide.lean)
  gives both tests for the original winner with tolerance $p^{-4}$.

**Brownian comparison (Paper).** See the [AI referee check](../reviews/price-brownian.md).
We spell out the passage to limiting slopes, since differentiating
a value approximation directly would be invalid.

Each mesh optimiser gives a tuple $(B,N,X,Q)$ of expected sums
per length in the continuous model within $O(p^{-8})$ of $F(\tau)$.
Indeed the finite-horizon error is $O(1/m)$. Round the continuous
optimiser's cumulative endpoints down to grid points. Length
bounds are preserved as both bounds are mesh multiples. The
uniform cost difference per length is $O(\sqrt{d\log p})$
in expectation: use integration by parts for $X$, unit oscillations
and the modulus over distance $d$, whose maxima over this
polynomial horizon have second moments $O(\log p)$ and
$O(d\log p)$ respectively (the quadratic term carries $\tau^2$).
The dilation comparison of the homogeneous note thus gives
$$
 N=\tfrac23 F(\tau)-\tfrac12\tau P_\tau+O(p^{-4}),
 \qquad P_\tau=-X-2\tau Q.
$$
All $P_\tau$ are bounded. They are approximate supporting slopes
from above with additive error $O(p^{-8})$ by testing this tuple
at any other parameter and dropping the nonpositive quadratic
remainder. Hence the two values of $P_\tau$ differ by
$o(p^{-1/2})$ by the count comparison, Lipschitz continuity of
$F$ and the $O(p^{-3/2})$ change in $\tau$.

Put $j(q)=F'_-(q^{-1/2})$. At $q=p-1$ the approximate slope
is at most $j(p)+O(p^{-13/2})$, by testing at $p^{-1/2}$ a
distance comparable to $p^{-3/2}$ to the left. At $q=p+2$
it is at least $j(p+1)-O(p^{-13/2})$ by testing to the right.
Therefore
$$
 0\le\sqrt p\,[j(p+1)-j(p)]\longrightarrow0 .
$$
In fact tracking the powers above gives an $O(p^{-1/1000})$
upper bound on this scaled increment: the log-scale count
derivative divided by $m$ has this bound, and all grid, dilation
and parameter-change errors here decay faster.
This proves the proposed Brownian estimate on paper. Conditional
on the earlier histogram reductions in the [profile argument](response-profile.md),
the universal offset then follows for every admissible width
sequence. The finite horizon here was chosen long enough to
make rounding and boundary errors negligible directly. The
active-tuple boundary estimate from the interlacing note is
unnecessary for this route.

## Gaussian redraw

[RefreshCriterion.optimal](../lean/Penalised/FastRefreshCriterion.lean)
connects the following estimates to the [optimal price criterion](response-profile.md#pressure-comparison).
[FlankTheorem.experiments](../lean/Penalised/FastFlankTheorem.lean) verifies
them for every family of [eligible grids](#finite-gaussian-score-bound)
at sufficiently large prices.

### The finite bound

Use $m$ independent standardised Gaussian increments $Z$ at mesh $\delta$
and horizon $H=m\delta$. Here $m$ counts increments, while in the
[tube draft](#the-finite-experiment) it denotes the horizon.
Let $G(tZ)$ be the number of bins per unit length in the winning
partition at noise amplitude $t$. Assume a nonempty finite menu with
all widths at least $1/2$ and total length at most $H$ per partition.
Then $0\le G\le2$. For $t>0$ the [Gaussian identity](../lean/Penalised/FastPressureScore.lean) gives
$$
 \rho(t)=t\frac{d}{dt}\mathbb E G(tZ)
 =\mathbb E\left[G(tZ)\sum_i(Z_i^2-1)\right].
$$
Fix any orthogonal coordinates and assign each original score coordinate
to exactly one group $j$ under the rules below. Write

* $w_j$ for the expected number of coordinates assigned to $j$,
* $p_j$ for the probability of a bad sample for that group,
* $q_j$ for the probability of a prediction miss,
* $D_j$ for the bound on the absolute change of **count per unit length**
  on good samples.

[RefreshGrid.bound](../lean/Penalised/FastRefreshGrid.lean) proves
$$
 \boxed{\rho(t)^2 \le
 8\left[16m\sum_j p_j+
 \left(\sum_j D_j^2\right)\left(\sum_j q_j w_j\right)\right].}
$$
This allows different failure rates and retention budgets across blocks.
The product $q_jw_j$ comes from two separate second moments. It requires
no independence of the miss event and the retained count.

### Which decisions are allowed?

[RefreshFrame.frame](../lean/Penalised/FastRefreshFrame.lean) preserves both
the Gaussian law and the scale score under any orthogonal transform.
[RefreshPilot](../lean/Penalised/FastRefreshPilot.lean) uses three independent
arrays for original, replacement and pilot coordinates. Each group has
a deterministic set of coordinates it can replace. The choice of a subset
may depend on the pilot and on original and replacement coordinates
outside that set. Swapping the chosen entries preserves the product law.
The more general [shuffle lemma](../lean/Penalised/FastRefreshSwap.lean)
only asks that each decision event be invariant under its own permutation.

The [assignment](../lean/Penalised/FastRefreshPlan.lean) must be measurable.
For group $j$, each assigned coordinate must be among the redrawn ones.
Within its possible redraw set, the decision to assign $i$ to $j$ must
ignore changes to any original coordinate of index at least $i$.
For a dyadic construction one would order the innovations from coarse
to fine. Decisions can depend on exterior coordinates, including values
in other blocks.

For the [cut test](../lean/Penalised/FastRefreshSupport.lean), form the
union $U_j$ of the supports of the cumulative sums of the redrawn
columns. This set of positions is unchanged by the redraw. Outside
$U_j$ the two paths agree exactly. On a good sample with no miss, all
endpoints of the winner must avoid $U_j$. When a miss occurs in either
sample, and both are good, one needs the change bound $D_j$ whenever
the original group is nonempty. The good and miss events are evaluated
under the original law.

The [finite menu](../lean/Penalised/FastPressureGrid.lean) resolves score
ties by taking a winner with the fewest bins. If both winners avoid the
changed region their scores transfer exactly between samples. Each
winner then has minimal count among the other sample's maximisers,
so the counts agree. [RefreshTies.exchange](../lean/Penalised/FastRefreshTies.lean)
also handles total-score-preserving exchanges of two subchains with
unchanged combined count. This convention is confined to the auxiliary
Gaussian experiment. The empirical estimator retains its original
observable one-unit near-maximiser assumption.

### Why the bound holds

Write $S_j$ for the sum of the original $Z_i^2-1$ assigned to $j$.
Each term has mean zero and second moment two by
[the Gaussian moment calculation](../lean/Penalised/FastRefreshNormal.lean).
[Coordinate independence](../lean/Penalised/FastRefreshBlind.lean) gives
cancellation against any measurable statistic that ignores the coordinate,
including when multiplied by its retention indicator. For two distinct
terms in a group, the earlier decision ignores the later coordinate.
This gives [exact orthogonality](../lean/Penalised/FastRefreshMask.lean) and
$\mathbb E S_j^2=2w_j$.

Let $C=G(tZ)$ and let $R$ be the count per length after the group's
swap, set equal to $C$ if the group is empty. On each retained event
the swapped count ignores the corresponding original coordinate, so
$\mathbb E RS_j=0$. By the union bound and invariance of the law,
$$
 \mathbb E(C-R)^2\le2(16p_j+D_j^2q_j).
$$
[RefreshBound.Control.bound](../lean/Penalised/FastRefreshBound.lean)
now bounds $|\mathbb E CS_j|$ by $2\sqrt{(16p_j+D_j^2q_j)w_j}$.
[Summing](../lean/Penalised/FastRefreshSum.lean) uses Cauchy–Schwarz twice
and $\sum_jw_j=m$.

### Local estimates sufficient for decay

Take $p\to\infty$ and $t\in[(p+2)^{-1/2},(p-1)^{-1/2}]$.
The plan may change with $t$, while the grid and menu stay fixed.
Let $0<a\le1$ and $u=K(\log p)^d$ for fixed constants.
[RefreshPowers.Local](../lean/Penalised/FastRefreshPowers.lean) asks for
$m$ and the number of groups each at most $p^{40}$, and $p_j\le p^{-120}$.
For some collection $I$ of at most $3H/k$ groups where $k$ is block length,
require
$$
 D_j\le u/H,\qquad q_jw_j\le k^2 u p^{-a}\quad(j\in I).
$$
All remaining groups must have zero cap and empty miss event.
Then for all sufficiently large $p$, uniformly on this interval,
$$
 |\rho(t)|\le 15p^{-a/5}.
$$
Indeed $r=p^{-a/5}$ eventually satisfies $u\le1/r$.
The first error $m\sum_jp_j$ is at most $r^2$ and the product of
the two sums in the second error is at most $9r^2$.
[RefreshRate.small_corr](../lean/Penalised/FastRefreshRate.lean) checks
the constants. [RefreshPowers.Experiments.correlation](../lean/Penalised/FastRefreshPowers.lean)
then supplies the uniform smallness needed for the slope bound.

The [joint plan](#dyadic-rotation) implements these four types.
Here $k\asymp p^{1/3}$, coarse cell size $A\asymp p^{-1/6}$, fine test
radius $\ell\asymp p^{-1/3}$ and pilot tolerance $b=p^{-1/200}$.

| Group | Control of $q_jw_j/k^2$ up to logarithms |
|---|---|
| Coarse increments | Take the miss event to be certain. There are $O(k/A)$ coordinates, giving $O(p^{-1/6})$. |
| Pilot-selected retained innovations | Take the miss event to be certain. A second-moment bound on retained counts gives $O(\sqrt b)=O(p^{-1/400})$. |
| Other retained innovations | Prediction gives $q_j=O(p^{-c})$ and the retention estimate gives $w_j=O(k/\ell)$ up to logarithms. |
| Discarded innovation, one group per coordinate | Redraw it only on a failed test. Use the empty miss event and zero cap. |

For the middle rows, [RefreshRetention.cells](../lean/Penalised/FastRefreshRetention.lean)
proves $w_j^2\le B n V$ if at most $B$ of $n$ cells contribute and
each cell count has second moment at most $V$. Selection can depend on
the counts. [SurvivalScale.cell](../lean/Penalised/FastSurvivalScale.lean)
gives $V=C(A/\ell)^2(\log p)^7$ for the aligned dyadic cells, and
[SurvivalSaving.saving](../lean/Penalised/FastSurvivalSaving.lean) applies
this estimate to any plan covered by the selected cell counts.

### The deterministic pruning test

For $Y(s)=\sqrt6\,s^2/2+tW(s)$, let $c$ be a winning cut with neighbours
$l,r$. Suppose both adjacent lengths are at least $1/2$ and the absolute
increments of $tW$ on those bins are at most $1/8$. The two chord
slopes are then strictly increasing. Keeping both chord slopes as trial
heights gives a [supporting line](../lean/Penalised/FastRefreshCut.lean)
at every feasible location for the moved cut.

Suppose $0<h\le\ell$, $|x-c|\le h$ and $|y-x|\le\ell$.
Require feasible moves to $c-\ell,c+\ell,y$ with all other bins fixed.
Assume $M\ge0$, $\sqrt6\,\ell^2/2\le tM\sqrt\ell$ and
$$
 W(c\pm\ell)-W(c)\le M\sqrt\ell,\qquad W(x)-W(c)\le M\sqrt h .
$$
[RefreshPrune.test](../lean/Penalised/FastRefreshPrune.lean) gives
$$
 W(y)-W(x)\ge -7M\left(\sqrt h+\frac{|y-x|}{\sqrt\ell}\right).
$$
A failed test therefore excludes such a cut in the node.
The [full-menu result](#pruning-estimates) verifies the
simultaneous increment and length bounds, proves move feasibility,
and controls the second moment of the number of passing nodes.

### Verification of gaussian redraw

    lake build Penalised
    lake env lean oracle/lean/PenalisedRefreshAudit.lean
    lake env lean oracle/lean/PenalisedPressureAudit.lean

The refresh audit checks 94 declarations and the pressure audit checks
111. Both report only propext, Classical.choice and Quot.sound.

## Pruning estimates

The [dyadic rotation](#dyadic-rotation) uses two estimates for the
finite grid. A failed test allows a midpoint innovation to be discarded.
A second-moment bound controls how many innovations pass.

Here $m$ counts mesh increments, $d$ is the mesh, $H=md$ is the horizon
and $t$ is the noise amplitude. The draft uses $m$ for the horizon.
Write $q=A/a$ for the integer number of test radii per coarse cell in
this note. The pressure variable is $p$.

### Two theorem statements

**Cell second moment.** Take $p\ge2$, $1\le q$, $q2^J\le m\le p^{40}$,
$a=2^Jd$, $A=qa$ and $M=\sqrt{500\log p}$. For each level
$i=0,\ldots,J-1$ take $h=2^id$ and the $A/h$ nodes in a cell starting
at a nonnegative mesh vertex. Count a node at $x$ only when both
directions fit inside the horizon and
$$
 W(x\pm jh)-W(x)\ge-7M\left(\sqrt h+jh/\sqrt a\right),
 \qquad 0\le j\le a/h .
$$
Let $N_I$ be the sum of these counts plus $2q$ for the coarser levels.
[SurvivalScale.cell](../lean/Penalised/FastSurvivalScale.lean) proves
$$
 \mathbb E N_I^2\le C q^2(\log p)^7
$$
with an absolute constant. The law is that of the finite independent
standard normals used in the pressure calculation. Extra pruning, such
as removing all fine nodes near a global endpoint, only decreases the
count. Safety of a separate boundary rule requires checking which cuts
can occur there.

**Discard safety.** Use the [full menu](../lean/Penalised/FastSurvivalMenu.lean)
of all grid partitions of $[0,H]$ with lengths in $[1/2,2]$, with
$H\ge2050$, $1/1024$ a multiple of $d$ and $m\le p^{40}$. For all
sufficiently large $p$ and every $t$ in
$[(p+2)^{-1/2},(p-1)^{-1/2}]$,
[SurvivalScale.simultaneous](../lean/Penalised/FastSurvivalScale.lean)
gives a measurable exceptional set of probability at most $p^{-168}$.
Off this set every winning bin has length in $[3/4,3/2]$.
For any [admissible test](../lean/Penalised/FastSurvivalReject.lean)
that rejects a node, any change to a second good input that leaves
the noise unchanged outside the open node preserves the selected count.
The tie rule takes the least count among maximisers.

The test requires aligned start, width and radius, a parent within the
horizon, $0<h\le nh\le a\le1/8$ and
$\sqrt6\,a^2/2\le tM\sqrt a$. It checks the same inequalities through
step $n$ and rejects if either side overflows the horizon. The curvature
condition holds, for example, if $(p+2)a^3\le1$. The noise condition
$tM\sqrt{3/2}\le1/8$ follows from the large-price estimate.
The same exceptional set works for all the tests. The second input
may be dependent on the original.

### Counting successful starts

[SurvivalTail.tail](../lean/Penalised/FastSurvivalTail.lean) handles the
more general event
$$
 E=\{W(jh)-W(0)\ge-u-bjh,\ 0\le j\le n\}
$$
for $h>0$, $b\ge0$, $u\le A_0\sqrt h$ with $A_0\ge0$ and
$b\sqrt{nh}\le B_0$. Write $V=\mathbb E\sup_{0\le s\le1}|W(s)-W(0)|$
and $\gamma=\Pr(Z\ge2)$ for a standard normal $Z$. Then
$$
 \sqrt n\Pr(E)\le 2(1+A_0)\left(1+\frac{2V+B_0}{\gamma}\right).
$$

Choose $\ell=\lceil(1+A_0)^2\rceil$, $D=\ell h$, $k=\lfloor n/\ell\rfloor$.
When $k=0$ use probability at most one. Otherwise, at each $iD$,
$0\le i<k$, require an upward Brownian increment at least $2\sqrt D$
on the next block and a fresh copy of $E$ starting at $(i+1)D$.
Each trial has probability $\gamma\Pr(E)$ by independent increments.
The trials can overlap. Work on an auxiliary Wiener path long enough to
run the tests in full.

For the drifted path $Y(s)=W(s)-W(0)+bs$, every success guarantees
$Y(jD)\ge Y(iD)+\sqrt D$ for every $i<j\le k$.
Indeed the later test can lose at most $u\le\sqrt D$ in drifted height.
Thus the [total charge](../lean/Penalised/FastSurvivalRecords.lean)
of $\sqrt D$ per success is bounded by twice the absolute Brownian
oscillation from the origin up to $kD$, plus $bkD$.
[Taking expectations](../lean/Penalised/FastSurvivalMoment.lean) gives
$$
 k\sqrt D\,\gamma\Pr(E)\le 2\sqrt{kD}\,V+bkD .
$$
The claimed estimate follows by rounding. This argument needs no
interpolation between sampled points.

For the fine test one may take $A_0=B_0=7M$ even for truncated
directions. [Reversal](../lean/Penalised/FastSurvivalLaw.lean) and
[independence](../lean/Penalised/FastSurvivalEvents.lean) apply on
disjoint increment spans, including spans sharing a single endpoint.
For a pair $j$ steps apart, use full outer directions and inner
directions of $\min(n,\lfloor j/2\rfloor)$ steps. For $j<2$ use one
node. The [pair bound](../lean/Penalised/FastSurvivalKernel.lean) is
$$
 \frac{K^4}{n}\left(\frac1n+\frac4{j+1}\right),
 \qquad K=2(1+7M)\left(1+\frac{2V+7M}{\gamma}\right).
$$
The harmonic sum costs one logarithm. Cauchy–Schwarz across levels
costs two more. The other four come from $K^4$. The
[Wiener sampling identity](../lean/Penalised/FastSurvivalSample.lean)
holds pointwise at the vertices, and the standardised increments have
exactly the product Gaussian law.

### Why a rejected node is safe

[SurvivalConfidence.simultaneous](../lean/Penalised/FastSurvivalConfidence.lean)
bounds the probability of any increment exceeding $M$ standard deviations
over the ordered vertex pairs by $(m+1)^2 e^{-M^2/2}$.
This includes both signs. With $M^2=500\log p$ the resulting
$p^{-168}$ bound suffices for the Lean budget $p^{-120}$. The draft's
stronger $p^{-200}$ convention can use $M^2=600\log p$ in the same
finite bound.

The [fixed-window comparison](../lean/Penalised/FastSurvivalMargin.lean)
uses $tM\sqrt{1026}\le10^{-6}$, which holds eventually uniformly in $t$.
Every selected bin belongs to a contiguous [window](../lean/Penalised/FastSurvivalWindow.lean)
with endpoints at cuts and length $S\in[1024,1026]$. The winning
partition restricted to that window beats every feasible replacement.
There is a [competitor](../lean/Penalised/FastSurvivalRound.lean) with
all lengths in $[1,1+1/1024]$.

Center $X(s)=t(W(s)-W(l))$ at the window start $l$. Subtract the
increment of $2s^3-3s/2+2\sqrt6\,sX(s)$ from each edge score.
For an edge of length $d'$ with centered noise endpoints $u,v$, the
[remainder after centering](../lean/Penalised/FastSurvivalPenalty.lean) is
$$
 -\frac{d'+2}{2}(d'-1)^2+
 \frac{(v-u)^2}{d'}-\sqrt6\,d'(v+u).
$$
The last two terms together have magnitude at most $d'/10^5$.
The competitor's length penalty is also at most $d'/10^5$.
After telescoping, the [sum of squared deviations](../lean/Penalised/FastSurvivalCompare.lean)
of the winner is at most $3S/10^5<1/16$. This gives the fixed
margin. The [run theorem](#grid-rigidity) gives the
sharper vanishing error for runs of $k\asymp p^{1/3}$ bins using
translated Gaussian sums.

With this margin all test moves are [feasible](../lean/Penalised/FastSurvivalFeasible.lean).
A cut in the open parent therefore forces the deterministic inequalities,
and the test only uses vertices outside the open parent. A failed test
excludes all winning endpoints there. [SurvivalDiscard.pilot](../lean/Penalised/FastSurvivalDiscard.lean)
constructs the singleton pilot whenever the rotation column is supported
in that open parent. [SurvivalMargin.discard](../lean/Penalised/FastSurvivalMargin.lean)
verifies its refresh check, zero cap, empty miss event and failure budget
for a plan using that pilot.

### Combining retention and prediction

For a group covered by selected cell counts, a selected fraction at most
$\eta^2$ gives
$$
 \mathbb E\,\#\{\text{assigned coordinates}\}
 \le C\eta\,(\#\text{cells})\,q\,(\log p)^{7/2}.
$$
[SurvivalPilot.fraction](../lean/Penalised/FastSurvivalPilot.lean)
works in any Gaussian frame. [SurvivalSaving.saving](../lean/Penalised/FastSurvivalSaving.lean)
combines this with a miss probability. If the number of cells times $q$
is $O(k^2)$ and the product of $\eta$ and the miss probability is
at most $p^{-\alpha}$, this gives the weighted bound in
[RefreshPowers.Local](../lean/Penalised/FastRefreshPowers.lean).
The [pilot bound](#prediction-for-coupled-gaussian-grids) gives
$\eta=12p^{-1/400}$.

The [coding of the dyadic columns](#dyadic-rotation) supplies these covers
for both groups. The [total count comparison](#total-count-comparison)
controls the cost of a miss.

### Verification of pruning estimates

    lake build Penalised
    lake env lean oracle/lean/PenalisedSurvivalAudit.lean

The audit checks 164 declarations in 28 modules. Only propext,
Classical.choice and Quot.sound occur.

## Grid rigidity

The [tube argument](#the-finite-experiment) needs to control the cuts
chosen by the optimiser and to predict roughly where those cuts land
after the fine noise is refreshed. Both results are proved in Lean for
the finite Gaussian grid. The [prediction theorem](#prediction-for-coupled-gaussian-grids)
allows arbitrary dependence between the two paths sharing coarse data.

### What holds for the full menu

Use $m$ independent standard normals $Z$, mesh $d$, horizon $H=md$
and the partial sum path $W$ with increments $\sqrt d\,Z_i$.
The draft uses $m$ for the horizon. For $p\ge125$ put
$k=\lceil p^{1/3}\rceil$ and $M=\sqrt{700\log p}$. Assume

* $1/d$ is an integer, $d\le1/k$, $H\ge2k$ and $m\le p^{40}$,
* the nonempty menu consists of all grid partitions with widths in $[1/2,2]$.

For $t\in[(p+2)^{-1/2},(p-1)^{-1/2}]$ put
$Y_t(u)=\sqrt6\,u^2/2+tW(u)$. Use the [finite selector](../lean/Penalised/FastPressureGrid.lean)
maximising
$$
 \sum_{[u,v]}\left(\frac{(Y_t(v)-Y_t(u))^2}{v-u}-1\right)
$$
with the fewest bins among maximisers.

**Run theorem.** [RigidityTheorem.simultaneous and run_bound](../lean/Penalised/FastRigidityTheorem.lean)
give one measurable exceptional set of probability at most $p^{-226}$.
Off it, simultaneously in $t$, any subfamily $B$ of selected bins
contained in a window of length at most $2k$ satisfies
$$
 \sum_{e\in B}|s_e-1|\le10000 M^2,\qquad
 k\sum_{e\in B}(s_e-1)^2\le303000 M^4,\qquad s_e=e_2-e_1.
$$
In particular every run of at most $k$ bins satisfies (2) with
$C=303000\cdot700^2$. The constants are deliberately loose.
Gaps and contact with either endpoint are allowed in the window bound.

**Consequences.** For all sufficiently large $p$, uniformly in the
eligible grids, [RigidityWinner.eventual](../lean/Penalised/FastRigidityWinner.lean)
gives the following conclusions with the same exceptional set.

* Every selected width is in $[19/20,21/20]$. Every fitted chord slope
  differs from $\sqrt6$ times its bin midpoint by at most $1/4$.
* In a real interval of length $s\le2k$ inside the horizon, the number
  of complete bins differs from $s$ by at most $4+7000000\log p$.
  [Clamping the endpoint potential](../lean/Penalised/FastRigidityTrim.lean)
  charges at most two partial bins. The [total count comparison](#total-count-comparison)
  controls both exterior sides after refreshing a block.
* Put $J=\lceil p^{1/60}\rceil$, $r=k/J$ and $b=p^{-1/200}$.
  Every segment of length $r$ contains an interior cut. For any two
  cuts $u,v$ in a segment of length at most $r$, [the displacement bound](../lean/Penalised/FastRigidityPhase.lean)
  gives an integer $a$ with $J(v-u-a)^2\le606000 M^4$.
  This gives [phase error $o(b)$](../lean/Penalised/FastRigidityRates.lean).
  Round any anchor cut to the midpoint of its cell in a circle grid
  of $\lceil1/b\rceil$ equal cells. [Every cut](../lean/Penalised/FastRigidityLabels.lean)
  in that segment is within $b$ of the resulting label modulo one.

### How the proof controls a random partition

A union bound over the optimised partitions would be too expensive.
For $R_n(x)=\sum_{i<n}W(x+i)$, control the differences
$R_n(x+h)-R_n(x)$ at all mesh starts, mesh shifts $0\le h\le1$ and
$n\le m$. Continue $W$ constantly past the horizon. The mesh increments
in these $n$ strips are disjoint, so [the variance](../lean/Penalised/FastRigidityRows.lean)
is at most $nh$. The [Gaussian union bound](../lean/Penalised/FastRigidityUniform.lean)
costs $2(m+1)^3\exp(-M^2/2)$ for the threshold $M\sqrt{nh}$.

Write $F(x)=d\sum_{0\le i<x/d}W(id)$ at mesh points. After subtracting
an endpoint difference, the [exact score identity](../lean/Penalised/FastRigidityScore.lean)
has a negative cubic loss $(s+2)(s-1)^2/2$, noise squares and
$\sqrt6\,t$ times the cross term
$$
 X(u,v)=2(F(v)-F(u))-(v-u)(W(u)+W(v)).
$$
On an $n$-bin unit chain the cross sum is
$2(F(x+n)-F(x))-R_n(x)-R_n(x+1)$. Averaging rows over one unit
controls the primitive. The [unit chain bound](../lean/Penalised/FastRigidityTranslate.lean)
is $3M\sqrt n$, with translation cost at most $6M\sqrt{n|\delta|}$.

[Bisect a patch](../lean/Penalised/FastRigidityChain.lean) by bin count.
Only the right reference chain moves at a split. Its shift is at most
the total absolute deviation in the left half. If $U=\sum |s_e-1|$,
Cauchy–Schwarz bounds the sum of $\sqrt{n_i U_i}$ over disjoint
children by $\sqrt{n U}$. The cross sum for a patch of $n\le 2^j$
bins is bounded in absolute value by
$$
 3M\sqrt n + 6M(j+1)\sqrt{nU}.
$$
This estimate works on the same event for the selected patch and its
[aligned comparator](../lean/Penalised/FastRigidityRound.lean). On spans
in $[k/2,2k]$ the latter fills the exact endpoints with widths in
$[1,1+5/k]$. Optimality, $kt\sqrt k\le4$ and the scaled noise bounds
give $S=k\sum(s_e-1)^2\le3000M^3(1+\sqrt U)$ and $U^2\le4S$.
[Absorption](../lean/Penalised/FastRigidityAbsorb.lean) gives both stated
bounds. [Extension](../lean/Penalised/FastRigidityExtend.lean) encloses
short subfamilies in such a patch, extending inward at the boundary.

### A conditional prediction theorem

Fix a segment $[x,y]$ of length $r>8$ and a label $w$. Restrict
partitions to the narrow widths above, with all their cuts in this
segment within phase distance $b$ of $w$. Optimise also over heights
$h_e$ within $1/4$ of the prescribed midpoint value. The objective is
$$
 \sum_e(2h_e(Y(e_2)-Y(e_1))-h_e^2s_e-1).
$$
For every nonempty class the [maximum is attained and continuous](../lean/Penalised/FastRigidityClass.lean)
in $Y$. For each partition, clip the fitted heights to their permitted
intervals. The winning class from the run theorem attains the original
score.

Two deterministic estimates apply to all candidates. Under a shift from
$Y$ to $Y-U$ with $U$ vanishing at the horizon ends, [telescoping](../lean/Penalised/FastRigidityShift.lean)
rewrites the score change as
$$
 \sum_e \left[2(h_e-\sqrt6\,e_1)U(e_1)+2(\sqrt6\,e_2-h_e)U(e_2)\right].
$$
Both coefficients lie in $[1,4]$.

* **Directional gain.** Suppose $U$ is nonnegative, vanishes outside
  $(x,y)$ and is supported within phase distance $9b$ of $w$. Suppose
  $U\ge d_0\ge0$ on the $b$-band in $[x+2,y-2]$. Then the
  [target class gains at least $(r-8)d_0$](../lean/Penalised/FastRigidityComb.lean).
  Classes farther than $10b$ from $w$ are unchanged. Complete bins in
  the central interval cover at least $r-8$ units of length.
* **Bridge changes.** For a block of length $k$, suppose the noise paths
  agree off the open block and every grid vertex has a preceding or equal
  shared mesh point within distance $A\le1/2$. Each cut's squared noise
  change can be charged to the [increments since its shared point](../lean/Penalised/FastRigidityBridge.lean).
  These strips are disjoint for left endpoints, and separately for
  right endpoints. The [Lipschitz constant](../lean/Penalised/FastRigidityLipschitz.lean)
  in the Euclidean norm of standardised increments is at most
  $L=8|t|\sqrt{2(k+8)A}$. This passes to any affine bridge
  parametrisation with nonexpansive increment map.

#### Why a second moment suffices

Fix the other revealed data. Let $F$ be one constrained maximum as a
function of $n$ standard bridge coordinates. Its [attaining affine
candidate](../lean/Penalised/FastRigidityConcentration.lean) gives a supporting
slope $a$ with $\sum a_i^2\le L^2$, by testing a displacement along $a$.
Clip each input to $[-M,M]$ and call the resulting score $F_M$. At a
fixed input, changing coordinate $i$ decreases $F_M$ by at most
$2M|a_i|$. Summing squared decreases and applying the repository's
[one-sided Efron–Stein theorem](../lean/SampleMenu/Stein.lean) to $-F_M$
gives $\operatorname{Var} F_M\le4M^2 L^2$. The supporting slope need
never be chosen measurably. By [Chebyshev and a Gaussian tail bound](../lean/Penalised/FastRigidityStein.lean),
$$
 \Pr\{|F-\mathbb EF_M|\ge D\}\le
 R(D)=2n\exp(-M^2/2)+4M^2L^2/D^2.
$$
The center here is the **clipped** mean. The shift acts on the revealed
coordinate, so the gain and flatness apply at every clipped bridge input
and pass directly to these means.

[**RigidityConditional.disagreement**](../lean/Penalised/FastRigidityConditional.lean)
uses two nonempty classes separated by more than $10b$. Assume the
continuous family and affine bridge hypotheses in Pair and Frame.
Write $Z$ for the shared revealed standard normal. Each bridge vector
separately has product standard normal law jointly with $Z$. The two
vectors can depend on one another. Increasing $Z$ by $s\ge0$ must
give the downward shift above with $d_0=cs$, $c>0$. Write $g=(r-8)c$.
The probability that the first class beats or ties the second on path
one, with the reverse inequality on path two, is at most
$$
 4R(D)+\frac{4D}{g\sqrt{2\pi}} .
$$

[**RigiditySaving**](../lean/Penalised/FastRigiditySaving.lean) checks the
power saving. With $n\le p^{40}$, $A\le Bp^{-1/6}$ and
$|t|\sqrt{rb}\le K g$ for fixed $B,K$, the lemma normalized gives
$L/g\le8K\sqrt{12B}\,p^{-29/400}$. Choose $D=g p^{-9/200}$.
The variance term is $O(p^{-11/200}\log p)$. The lemmas room and
single bound each event by $(8+4/\sqrt{2\pi})p^{-9/200}$ eventually.
There are at most $8p^{2/75}$ segment and ordered label pair choices.
The lemmas final_budget and union give an eventual bound $p^{-1/60}$
on the union when those event bounds hold on the common probability
space. The high-confidence failures for the two original winners
are separate.

### Prediction for coupled Gaussian grids

**Phase prediction (Lean).** Use the [full-menu experiment](#what-holds-for-the-full-menu)
with a common fixed $t$ in the stated interval. Fix $B\ge0$. For all
sufficiently large $p$, take any block $[\ell,h]\subset[0,H]$ of
length $k$ and an integer $q>0$ with $A=qd\le Bp^{-1/6}$. Here $q$
counts mesh increments, whereas the pruning bound counts test radii.
Let $X,Y$ be measurable random vectors on a common probability space,
each with law $N(0,I_m)$. For every outcome assume

* $X_i=Y_i$ when $(i+1)d\notin(\ell,h]$, with indices starting at zero,
* the sum of $X_i-Y_i$ over each group $\lfloor i/q\rfloor=j$ is zero,
  including the last group if incomplete.

Take any $J=\lceil p^{1/60}\rceil$ deterministic segments of length
$r=k/J$ in the horizon. With $b=p^{-1/200}$, a compatible label is a
midpoint of one of the $\lceil1/b\rceil$ equal circle intervals within
distance $b$ modulo one of every winning cut in the segment.
[CombTheorem.prediction](../lean/Penalised/FastCombTheorem.lean)
gives a single measurable exceptional set of probability at most
$p^{-1/60}$. Outside it both winners satisfy the rigidity conclusions,
compatible labels exist, and **every** pair of compatible labels for
the same segment is within $10b$ modulo one. The threshold in $p$
is uniform in the experiment and the coupling. The exceptional set
can depend on $t$, the segments and the coupling.

**Sparse pilot (Lean).** For the same experiment use consecutive
segments partitioning the block. Take $N$ closed cells of length $A$
starting at $\ell$, with $NA\ge k$.
[CombCover.sparse](../lean/Penalised/FastCombCover.lean) fixes a rule
$S$ before choosing $X,Y$. Cell membership is measurable and
$$
  \#S(z)\le144bN\quad\text{for every pilot input }z.
$$
Except on a measurable event of probability at most $p^{-1/60}$,
every winning cut of $Y$ in the block lies in a cell, and **all**
cells containing such a cut belong to $S(X)$. This includes both
neighbors of a cut at a cell boundary. The rule uses one compatible
pilot label per segment, with a fixed fallback when none exists.
It keeps the cells meeting that segment within $12b$ of its label.
[The lattice count](../lean/Penalised/FastCombPilot.lean) charges
at most $144rb/A$ cells per segment even for the fallback label.

**Proof of prediction.** On $[x,y]$ use the [tent](../lean/Penalised/FastCombTent.lean)
with label $w$ and circle distance $\rho$,
$$
 F(u)=\max(0,\min(b,3b-\rho(u,w),u-x-b,y-u-b)).
$$
Interpolate between the coarse nodes and sample on the fine mesh.
Let $a_i$ be the interpolant's slope on increment $i$ times $\sqrt d$.
The [energy bound](../lean/Penalised/FastCombEnergy.lean) is
$0<\|a\|^2\le18rb$. Indeed the slopes have magnitude at most one,
and the active mesh points lie in strips of radius $4b$.
The plateau gives a [unit direction](../lean/Penalised/FastCombUnit.lean)
$v=-a/\|a\|$ with gain $g=(r-8)tb/\|a\|\ge t\sqrt{rb}/10$
for $r\ge16$.

Let $P$ be the [orthogonal projection](../lean/Penalised/FastCombSpace.lean)
onto the subspace of allowed differences $X-Y$. The direction $v$
is constant within each coarse group, so $Pv=0$. For independent
standard Gaussian vectors $a_0,Z_1,Z_2$ and an independent standard
normal $s$, use the two draws
$$
  a_0-Pa_0-\langle a_0,v\rangle v + sv + PZ_j,\qquad j=1,2.
$$
The [Gaussian redraw](../lean/Penalised/FastCombRedraw.lean) and
[one-dimensional replacement](../lean/Penalised/FastCombGaussian.lean)
preserve the standard law by characteristic functions. Fixing $a_0$
allows the [conditional estimate](#a-conditional-prediction-theorem).
[Integration](../lean/Penalised/FastCombMix.lean) gives the bound
for the pair $(X,X-PX+PZ)$ with $Z$ an independent standard vector.

For an arbitrary coupling, $W=X-PX+PZ=Y-PY+PZ$. If a class score
difference has opposite weak signs at $X,Y$, then it has opposite
weak signs at $X,W$ or at $W,Y$. This [comparison](../lean/Penalised/FastCombTransfer.lean)
costs a factor two and allows ties. Summing over segments and ordered
pairs and adding the two rigidity failures costs at most
$$
 2p^{-226}+8p^{2/75}\cdot2(8+4/\sqrt{2\pi})p^{-9/200}
 \le p^{-1/60}
$$
eventually. No conditional independence of $X,Y$ is needed.

**Redrawing unselected cells (Lean).** In the sparse
pilot setting, take an orthogonal rotation of the $m$ Gaussian
coordinates. For each coordinate in a fixed set $U$, require that
its rotation column is an allowed difference as above and that its
cumulative sum vanishes outside the intersection of the block and
its assigned closed cell. The [dyadic rotation](#dyadic-rotation)
satisfies both support hypotheses. [CombRefresh.unselected](../lean/Penalised/FastCombRefresh.lean)
uses three independent copies of the input. The pilot replaces the
original coordinates in $U$ by the third copy. Redraw only those
coordinates in $U$ assigned to cells outside the pilot selection,
using the second copy. The chance that a winning endpoint sees a
nonzero cumulative sum from any redrawn column is at most $p^{-1/60}$.
The chance that the **total count changes** is at most $2p^{-1/60}$.
Indeed the redraw preserves the law and its own decision. If both
winners avoid the affected points, their scores are unchanged on
both inputs and the least-count rule gives equal counts.

### Total count comparison

**Lean.** In the [full-menu setting](#what-holds-for-the-full-menu)
let $X,Y$ be measurable vectors on a common probability space, each
with law $N(0,I_m)$. Write $C_t(X)$ for the winning count at amplitude
$t$ with input $X$. For all sufficiently large $p$, outside one event
of probability at most $2p^{-226}$, the following holds simultaneously
for every allowed $t$ and $0\le l\le r\le H$ with $r-l+4\le2k$.
If $X_i=Y_i$ for every mesh increment whose right endpoint lies
outside $(l,r]$, then
$$
  |C_t(X)-C_t(Y)|\le D(p),\qquad D(p)=12+14\,000\,000\log p .
$$
[FlankGaussian.coupled](../lean/Penalised/FastFlankGaussian.lean)
allows arbitrary dependence and a data-dependent window. No agreement
on coarse sums inside the window is needed.

A redraw could move cuts all the way to the ends. What limits the
cost is that each unchanged side has a shared outer endpoint.
If one complete bin lies strictly inside another there, exchanging
the two prefixes or suffixes would improve the sum of the scores.
The [strict gain](../lean/Penalised/FastFlankGain.lean) follows by
testing the two endpoint moves of the inner bin. Narrow widths keep
the moves legal and the fitted slopes jump by at least one.
[FlankSwap.no_left and no_right](../lean/Penalised/FastFlankSwap.lean)
exclude this nesting with a single exchange.

At a common knot the counts back to the shared endpoint agree by
[local optimality with the least-count rule](../lean/Penalised/FastFlankLocal.lean).
Otherwise each complete bin with neither endpoint shared contains
a reference knot. Counting inwards from a reference cut costs at
most [one extra bin on each side](../lean/Penalised/FastFlankSide.lean).
Round $l$ down and $r$ up to knots of the reference winner. The
enlarged window has length at most $2k$. Charge two possible
straddling bins and the two local count errors from [rigidity](#what-holds-for-the-full-menu).
This gives $2+2+2(4+7\,000\,000\log p)$ in one direction.
[FlankTotal.count](../lean/Penalised/FastFlankTotal.lean) switches
the reference for the other direction.

### Dyadic rotation

**Lean.** In the same full-menu setting fix $B\ge0$ and $0<\xi<1/60$.
For all sufficiently large $p$, suppose $m=n2^K$ and $A=2^K d\le
Bp^{-1/6}$. One orthogonal rotation works for every block of $N>0$
consecutive cells of length $A$ with $NA=k$, and every allowed $t$.
For each block and $t$ there is a measurable pilot selecting at most
$144p^{-1/200}N$ cells on every input. For the [unselected redraw](#prediction-for-coupled-gaussian-grids)
the probability of missing a winning endpoint is at most $p^{-1/60}$,
and the change $\Delta C$ in **total count** satisfies
$$
  \mathbb E[(\Delta C)^2]\le p^{-\xi}.
$$
[FlankDyadic.unselected](../lean/Penalised/FastFlankDyadic.lean)
uses [FlankL2.moment](../lean/Penalised/FastFlankL2.lean). On the
exceptional event use the crude bound $2m$ on the count difference.
This gives $8p^{-146}+\Pr(\Delta C\ne0)D(p)^2$ for the second moment.

[FlankBasis.exists_system](../lean/Penalised/FastFlankBasis.lean)
uses the normalised mean and the Haar contrasts of each cell,
ordered from coarse to fine. Each contrast sums to zero in its
cell and its [partial sum](../lean/Penalised/FastFlankSupport.lean)
vanishes outside the open parent interval. This gives the
[block supports](../lean/Penalised/FastFlankBlock.lean) for prediction.
At all sites used to test a contrast, its own partial sum and
those of later contrasts vanish. Thus [the decision](../lean/Penalised/FastFlankTest.lean)
depends only on earlier coordinates.

The [joint plan](../lean/Penalised/FastFlankPlan.lean) has three large
groups per block and a singleton for each possible discard, as in
[the four types](#local-estimates-sufficient-for-decay). A redraw can
cover more coordinates than the score assigned to it. In particular
the redraw outside the pilot selection replaces **all** fine
innovations there, while its score includes only retained ones.
[FlankChecks.checked](../lean/Penalised/FastFlankChecks.lean) verifies
the change and failure bounds for every group. With test radius
$a=2^Jd\le A$ and $q=A/a$, the coarser nodes fit in the $2q$ untested
slots per cell. The finer ones map to the actual tested sites.
[Injectivity](../lean/Penalised/FastFlankCode.lean) gives the
[retained-count covers](../lean/Penalised/FastFlankCovers.lean)
for the selected cells and their complement.

### Finite Gaussian score bound

**Lean.** Let $k=\lceil p^{1/3}\rceil$, $d=2^{-D}$, $H=md=Lk$,
with $D,m,L$ nonnegative integers, $L\ge2$, $4kd\le1$ and
$4m\le p^{40}$. Use the [full nonempty menu, Gaussian path and
fewest-bin rule](#what-holds-for-the-full-menu). Hold this grid
fixed as $t$ varies and put $g(t)=\mathbb E[C_t(Z)/H]$.
For all sufficiently large $p$, uniformly over these grids and
$t\in[(p+2)^{-1/2},(p-1)^{-1/2}]$, $g$ is differentiable at $t$ and
$$
 \boxed{\left|t g'(t)\right|
 =\left|\mathbb E\left[\frac{C_t(Z)}{H}\sum_{i=1}^m(Z_i^2-1)\right]\right|
 \le 15p^{-1/2500}.}
$$
See [FlankTheorem.derivative and correlation](../lean/Penalised/FastFlankTheorem.lean)
and [PressureScore.identity](../lean/Penalised/FastPressureScore.lean).
This proves (1). Lean verifies the exponent $1/2500$. The
stronger exponent $1/1000$ above belongs to the paper argument.

**Example (Lean).** [FlankExample.family](../lean/Penalised/FastFlankExample.lean)
constructs a family satisfying these grid hypotheses for every $p\ge125$
with $L=\lceil p^8/k\rceil$ and $1/(2p^{30})\le d\le1/p^{30}$.
Unit bins witness nonemptiness. The threshold $125$ concerns grid
existence only.

**Proof.** [FlankScales.choose](../lean/Penalised/FastFlankScales.lean)
takes dyadic multiples $A,a$ of $d$ with
$p^{-1/6}/2\le A\le p^{-1/6}$ and $1/(4k)\le a\le1/(2k)$.
Each block has $N=k/A\le2kp^{1/6}$ cells and $Nq=k/a\le4k^2$.
For each large group the [weighted estimate](../lean/Penalised/FastFlankBudget.lean)
is $q_jw_j\le k^2 u p^{-1/500}$ in the [redraw notation](#the-finite-bound),
where $u$ is a fixed multiple of $(\log p)^{7/2}$. The saving comes
from the number of means, the square root of the selected fraction,
or the miss probability, respectively. The same $u$ bounds $D(p)$.
[FlankFinite.correlation](../lean/Penalised/FastFlankFinite.lean) sums
the groups and absorbs the logarithms. The normalisation by $H=Lk$
cancels the dependence on the number of blocks.

### Outstanding steps

[WienerCriterion.optimal](../lean/Penalised/FastWienerCriterion.lean)
is **Lean, conditional**. The [unrestricted empirical comparisons](response-profile.md#empirical-comparison)
must hold for both signs of the tilt in their respective price ranges.
The [tilted Brownian blocks](response-profile.md#tilted-brownian-blocks)
supply the homogeneous part. The [empirical repair](response-profile.md#repair-on-a-common-span)
covers regular patches of a slope. The [direct tests](response-profile.md#from-regular-tiles-to-the-proposed-price)
give the [sharp price](critical-optimum.md) via
[SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean) (**Lean**).
No human has read these proofs.

### Verification of grid rigidity

    lake build Penalised
    lake env lean oracle/lean/PenalisedRigidityAudit.lean
    lake env lean oracle/lean/PenalisedCombAudit.lean
    lake env lean oracle/lean/PenalisedFlankAudit.lean
    lake env lean oracle/lean/PenalisedWienerAudit.lean

The rigidity audit checks 167 declarations in 32 modules. The prediction
audit checks 107 in 20 modules. The total count, rotation and score
audit checks 162 in 34 modules. The Wiener audit checks 155 in 31 modules.
Only propext, Classical.choice and
Quot.sound occur.
