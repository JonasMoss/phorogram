# Localising the Gaussian scale score near selected cuts

Proposed proof of the [unit-increment condition](response-profile.md#the-exact-obstruction)
for the homogeneous Brownian pressure. This is a paper draft. It
uses the translated-grid estimate of [the long calculation](critical-long.md),
the [homogeneous pressure and dilation estimates](response-dilation.md)
and the double swap from [interlacing](response-interlace.md).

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
The [refresh calculation](../PENALISED-REFRESH-LEAN.md) proves (1)
from local hypotheses, including the weighted retention estimate.
The [Lean pruning proof](../PENALISED-SURVIVAL-LEAN.md) verifies
(3) for winning cuts on the full menu and proves (4) for the dyadic
cells. It uses a fixed-window length margin that suffices for pruning.
The [Lean rigidity proof](../PENALISED-RIGIDITY-LEAN.md) establishes (2)
and the winning phase classes. Its conditional prediction estimate
uses a clipped variance bound. The Gaussian frame and normalized comb,
the total count-change estimate for the joint plan, and the Brownian
comparisons for the tuples remain open.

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

**Target.** We prove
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
$O(\log p)$ with high confidence. Indeed on each unchanged side
the double swap applies on the grid: the supporting inequalities
are only needed at other grid cuts and all swapped lengths are
admissible. Between common cuts use exact uniqueness. The shifted
origin on the right does not affect the comparison.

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

**Alternative verified reduction.** The [conditional Lean proof](../PENALISED-RIGIDITY-LEAN.md#a-conditional-prediction-theorem)
only needs a second moment for the prediction miss. Clip the standard
bridge inputs at $\pm\sqrt{700\log p}$ before computing the centers.
The same comparison in the revealed coordinate holds for these centers.
One-sided Efron–Stein bounds the clipped variance by
$O(\tau^2 k A\log p)$. With $g$ the lower gain per unit of the
revealed normal, take $D=gp^{-9/200}$. Chebyshev, the clipping error
and the normal near-tie bound together cost $O(p^{-9/200})$ per pair,
leaving an eventual $p^{-1/60}$ after the union bound. This requires
the comb and bridge hypotheses of the conditional theorem. This
polynomial failure is charged to the prediction miss, separately
from high-confidence failures in the total count comparison.

Select all coarse cells meeting phases within $12b$ of the pilot
label on their segment, including cells across a segment edge
when either segment selects them. There are $O(kb/A)$ such cells.
The genuine optimum uses only selected cells for its block cuts
except with polynomially small probability. The same holds for
the optimum after independently refreshing **only unselected**
bridges: conditional on the pilot and the revealed data, the
refreshed bridges still have the original product law. Thus the
two counts are identical outside a polynomially small event.
Indeed both optimisers then use only unchanged values and ties
have probability zero.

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

Integration in $\log\tau$ proves that counts per length at
$q=p-1$ and $q=p+2$ differ by $o(1/p)$. We spell out the passage
to limiting slopes, since differentiating a value approximation
directly would be invalid.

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
