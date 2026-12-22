# Research tasks

## Histogram bin selection before and after sampling Â· `oracle/note/`

### Proof draft â€” How fast can the post-sample oracle's occupied bin count grow?

Start with $f(x)=1/2+x$ on $[0,1]$ to exclude tail effects. Let $m_n$
count bins containing at least one observation. How large can $\mathbb E m_n$
be for an irregular partition minimizing realized integrated squared error?
In particular, is there a bound $O(n^{1-\delta})$ for some fixed
$\delta>0$ uniformly over increasingly fine grids, or can the exponent
approach one? Can linear growth occur?

- [x] On a uniform grid of $G$ cells, let $m^-_{n,G}$ and $m^+_{n,G}$ be
  the smallest and largest occupied counts among exact minimizers.
  Bound $\sup_G \mathbb E m^+_{n,G}$ and check whether the same order
  holds for $m^-_{n,G}$. Identify how the count depends on $G$ at fixed $n$.
- [x] For unrestricted knots, check attainment. If needed, study the
  largest occupied count within a specified additive tolerance of the
  samplewise infimum. Distinguish taking the tolerance to zero at fixed
  $n$ from allowing $o(n^{-2/3})$ expected excess loss as $n$ grows.
- [x] Compare growth in expectation and in probability. Check whether
  rare samples drive the mean. Extend the paired grid experiment to
  look for saturation and track the widths of the additional bins.

**Draft result for the linear density.** The [upper and lower bound
argument](oracle/note/count-growth.pdf) gives $\mathbb E\sup_G m^+_{n,G}
=O(n^{2/3})$. With high probability all grid minimizers for $G\ge Dn^2$
have at least $c n^{2/3}$ occupied bins. The same order holds for the
two limiting counts as the unrestricted tolerance decreases to zero at
fixed sample size. Half-open bins can prevent attainment even at $n=2$.
The result allows much smaller counts when only the leading risk
constant is required.

- [x] Review the simultaneous Poisson tube and crossing estimates and
  the buffer argument. The [audit](oracle/note/count-audit.pdf) gives the
  discrete martingale reduction, the measurable envelope and the order
  of constants. The exponent survived this review. It remains a draft.
- [x] Inventory local Lean results and upstream probability libraries.
  See the [formalization plan](oracle/COUNT-LEAN.md) and [local signature checks](oracle/note/CountImports.lean).
- [x] Build the [Count library](oracle/lean/Count.lean) and [audit its axioms](oracle/lean/CountCheck.lean).
  Lean checks the grid extrema, loss and energy identities, deterministic
  crossing separation, fixed-list Poisson inequality and window maximum.
  See [verified results and remaining work](oracle/COUNT-LEAN.md).
- [x] Prove the [simultaneous dyadic estimates](oracle/lean/Count/Chain.lean) under
  the Poisson mesh laws, including the [shifted sign comparison](oracle/lean/Count/Shift.lean).
- [x] Construct [finite paths](oracle/lean/Count/Realize.lean) from jumps and rounded
  curves and verify the [joint tube envelope](oracle/lean/Count/JointTube.lean) for all
  eligible curves and radii. One envelope controls every integer moment.
  The [joint event](oracle/lean/Count/JointShift.lean) removes the time-peak assumption
  from the shifted comparison.
- [x] Prove the [mesh isometry](oracle/lean/Count/Isometry.lean), pass to the sign
  integral and verify [simultaneous robust crossings](oracle/lean/Count/Crossing.lean)
  for all small curves under the Poisson mesh laws.
- [x] Prove the [rescaled mesh laws](oracle/lean/Count/PoissonWindow.lean) and
  [independence of disjoint windows](oracle/lean/Count/Blocks.lean). Condition the
  Poisson mixture directly and verify the [fixed-sample envelope](oracle/lean/Count/FixedSample.lean)
  and [crossing frequency](oracle/lean/Count/FixedBlocks.lean).
- [x] Prove the [deterministic leaf charge](oracle/lean/Count/LeafCharge.lean) and
  [sum over selected leaves](oracle/lean/Count/LeafSum.lean). Construct the
  [common comparator](oracle/lean/Count/Comparator.lean) and prove [both upper
  bounds](oracle/lean/Count/Upper.lean), including the expected supremum over all
  grid sizes and tied minimizers.
- [x] Verify the [buffer construction](oracle/lean/Count/BufferTubes.lean) and
  [local replacement](oracle/lean/Count/FlatBlock.lean). Prove the [simultaneous
  lower bound given sufficiently many good blocks](oracle/lean/Count/Lower.lean).
- [x] Prove positive probability for the [flat buffers](oracle/lean/Count/TubeProb.lean)
  and [linear return](oracle/lean/Count/ReturnTube.lean), control exterior guards,
  and prove [block frequency and the simultaneous lower bound](oracle/lean/Count/BlockFrequency.lean).
- [x] Prove [matching expectation bounds for both grid extrema](oracle/lean/Count/GridCounts.lean).
- [x] Verify [stabilization at fixed sample size](oracle/lean/Count/FreeCounts.lean),
  [grid approximation and measurability](oracle/lean/Count/FreeMeas.lean), and
  [matching bounds for the unrestricted counts](oracle/lean/Count/FreeRisk.lean).
- [x] Prove [nonattainment for two observations](oracle/lean/Count/Nonattain.lean)
  on a [positive-probability event with both limiting counts equal to two](oracle/lean/Count/TwoLimits.lean).
- [ ] Review the earlier compact-count proof separately. Its sharp-risk
  tolerance is different from the one in the exact-count theorem.
- [ ] Determine the growth at intermediate resolutions, especially
  $G\asymp n^{5/12}$ on a fixed interval. Is $G$ of order $n^2$
  necessary for saturation? Study the limiting constant and tie effects.
- [ ] Extend beyond the linear model and quantify the transition as
  the allowed excess loss increases from $O(n^{-3})$ to $o(n^{-2/3})$.

[Proof source](oracle/note/count-growth.tex) Â· [Fine-grid study](oracle/sim/compact-fine.cpp) Â·
[Fine-grid results](oracle/sim/compact-fine-summary.csv) Â· [Plot](oracle/note/fine-grid.png)

**Starting point.** Always $m_n\le n$, and $m_{n,G}\le\min(n,G)$.
Counting empty bins would make the question unbounded even at fixed $n$.
The [compact-count argument](oracle/note/compact-count.pdf) gives a proposed
lower bound $m_n/n^{1/3}\to\infty$ in probability for sharp risk.
Arbitrarily slowly diverging $G/n^{1/3}$ suffices for that risk.
Neither result determines the largest count selected on very fine grids.

[Proof source](oracle/note/compact-count.tex) Â· [Paired experiment](oracle/sim/compact-resolution.cpp) Â· [Results](oracle/sim/compact-resolution-summary.csv)

## How many knots, and where? Â· `splines/paper/`

The separate [knot allocation and spline project](splines/paper/README.md) concerns
the choice of approximation family and knot intensity.

## Cantor histograms

See the [research notebook](cantor/notes/cantor-histograms.md).
