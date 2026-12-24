# Lean verification of sample-dependent histograms

This development concerns the [bin-count draft](note/count-growth.pdf) and its [proof audit](note/count-audit.pdf) for $f(x)=1/2+x$ on $[0,1]$. The [phorogram project](../splines/LEAN.md) keeps its default build and dependency pins.

**Status.** Lean verifies both parts of the main bin-count theorem for the linear density. [occupied_lower](lean/Count/BlockFrequency.lean) proves the simultaneous high-probability lower bound. [expected_grid_counts](lean/Count/GridCounts.lean) and [expected_gridSup_upper](lean/Count/Upper.lean) give matching orders in expectation for both grid extrema. [expected_free_counts](lean/Count/FreeRisk.lean) extends this conclusion to the two unrestricted limiting counts. [nonattainment_positive](lean/Count/TwoLimits.lean) gives a positive-probability example with no unrestricted optimizer.

## Reproduce

[Count.lean](lean/Count.lean) exports the library under `OracleCount`. Use the repository toolchain and mathlib v4.37.1. From the repository root in a fresh checkout run `lake update` and `lake exe cache get` to populate dependencies, then run

```sh
lake build Count
lake env lean oracle/lean/CountCheck.lean
```

The build was tested in an isolated copy with the same sources, Lake configuration and toolchain, using the matching cached dependency checkouts by local path. The path override causes a Lake manifest source-kind warning. [CountCheck.lean](lean/CountCheck.lean) checks all 565 public theorems and lemmas. All reported only `propext`, `Classical.choice`, and `Quot.sound`. No PaperLib or TauCeti imports are required.

## Verified results

### Expected number of occupied bins

[Upper](lean/Count/Upper.lean) proves part 1 of the main theorem in the [bin-count draft](note/count-growth.pdf) for iid observations from $f(x)=1/2+x$ on $[0,1]$. The count $m$ includes only bins with positive empirical mass. The loss $L$ is integrated squared error.

- **expected_occupied_upper** gives, for every $A\ge0$, a constant $C(A)$ valid for every sample size and every data-dependent partition with integrable loss and almost-everywhere measurable count. If $n^{2/3}\mathbb E L\le A$, then $\mathbb E m\le C(A)n^{2/3}$.
- **expected_gridSup_upper** proves $\mathbb E[\sup_{G\ge1}m^+_{n,G}]\le Cn^{2/3}$. [GridSup](lean/Count/GridSup.lean) takes the supremum over every grid partition attaining the minimum, including all ties. It proves measurability by countable enumeration and bounds the count by $n$ on every sample.
- **occupied_majorant** in [Majorant](lean/Count/Majorant.lean) gives one integrable bound for all partitions satisfying $nL\le D(X)$ on the same sample, provided $D$ is nonnegative and measurable with $\mathbb E D\le A n^{1/3}$. The conclusion holds almost surely and requires no measurable choice of a maximizing histogram. This intermediate result uses $n^{1/3}\ge2$.

**Charging a leaf.** [Starts](lean/Count/Starts.lean) assigns each occupied bin its first observation and remembers its left knot. [WindowKnot](lean/Count/WindowKnot.lean) subtracts the count at or before the window's left edge. [LeafCharge](lean/Count/LeafCharge.lean) uses the first time the absolute discrepancy reaches $\epsilon$ on a jump-free segment. This controls the charge even without a monotonicity assumption. [WindowCharge](lean/Count/WindowCharge.lean) allows one bin starting at or before the left edge. With the tube bound $Q$ the total is at most $(Q+2)/\epsilon$. A knot at the first observation has a zero-length gap and is counted by the jump term.

**Stopping.** Put $T=n^{1/3}$. [UpperScale](lean/Count/UpperScale.lean) starts with a power of two between $T$ and $2T$ and ends at a depth where the expected count per window is in $[1,2]$. [Stopping](lean/Count/Stopping.lean) bounds the number of failed parents by their total energy. The cover uses at most $2T+4nL$ windows at each level. [Terminal](lean/Count/Terminal.lean) uses the actual observation count at the final depth. [LeafBound](lean/Count/LeafBound.lean) and [Charges](lean/Count/Charges.lean) give a common family of random costs $K_{ji}$ with uniformly bounded fourth moments.

**Selection.** The summation in [LeafSum](lean/Count/LeafSum.lean) uses the elementary inequality

$$
\frac{x}{\sqrt{2^j}}\le (9/10)^j\left(1+\frac{x^4}{2^j}\right),\qquad x\ge0.
$$

For a selection of at most $R$ windows at depth $j$, sum the constant term over the selection and the fourth powers over all possible windows. If $\mathbb E R\le AT$ and $\mathbb E K_{ji}^4\le M$, summing over depths gives $(10A+20M)T^2$. The selection can depend arbitrarily on the data.

**All grids.** For $T\ge16$ and $G\ge4T$, [Snap](lean/Count/Snap.lean) rounds the $\lceil T\rceil$ equal-bin knots down to the grid. Each resulting bin lies in a fixed probability window of length $4/T$ independent of $G$. [WindowMax](lean/Count/WindowMax.lean) controls the squared maximum in each window, and [SnapCost](lean/Count/SnapCost.lean) bounds the bin loss. [Comparator](lean/Count/Comparator.lean) sums these bounds once to obtain the same $D(X)$ for every such grid. Coarser grids have $m\le G$ and small samples have $m\le n$.

[GridRange](lean/Count/GridRange.lean) proves measurability, integrability and attainment of the two extrema for positive grid sizes. [GridCounts](lean/Count/GridCounts.lean) gives, for all sufficiently large $n$ and all $G\ge Dn^2$,

$$
c n^{2/3}\le \mathbb E m^-_{n,G}\le\mathbb E m^+_{n,G}
\le \mathbb E\sup_{G'\ge1}m^+_{n,G'}\le C n^{2/3}.
$$

### Unrestricted limiting counts

Fix the sample first. Write $L_*$ for the infimum of integrated squared error over all finite partitions, and put

$$
S_\tau=\{m(B): L(B)<L_*+\tau\},\qquad S_*=\bigcap_{\tau>0}S_\tau .
$$

[FreeCounts](lean/Count/FreeCounts.lean) proves **nearCounts_stable**. For all sufficiently small positive $\tau$, the entire set $S_\tau$ equals $S_*$. Indeed, each excluded integer disappears below some positive tolerance and there are only finitely many integers to consider. The set is nonempty, and [FreeRange](lean/Count/FreeRange.lean) takes its minimum $m^-_*$ and maximum $m^+_*$. Both are measurable and integrable.

[ApproxGrid](lean/Count/ApproxGrid.lean) rounds each knot down to the nearest grid point. With finitely many observations, each strict comparison $X_i<t$ eventually survives rounding, and equality still places the observation to the right. On all sufficiently fine grids the occupied count is unchanged and the loss converges. [FreeMeas](lean/Count/FreeMeas.lean) uses this to test strict sublevels on a countable family. It also proves that every sufficiently fine grid minimizer has count in $S_*$, including every tie. This leaves open whether grid minimizers realize every member of $S_*$.

[FreeRisk](lean/Count/FreeRisk.lean) proves **free_counts_lower** and **expected_free_counts**. With probability tending to one $m^-_*\ge c n^{2/3}$. For all sufficiently large $n$ and suitable positive constants,

$$
c' n^{2/3}\le \mathbb E m^-_* \le \mathbb E m^+_* \le C n^{2/3}.
$$

The lower bound uses the tolerance $c/n^3$ in the simultaneous theorem. For the upper bound, a partition realizing $m^+_*$ exists within $1/n$ of $L_*$ for each positive $n$. Adding one unit to the common budget for $nL$ covers all such partitions. Neither argument requires choosing a measurable minimizer.

### A positive-probability failure of attainment

For $0.700<X_{(1)}<X_{(2)}<0.705$, [Nonattain](lean/Count/Nonattain.lean) proves the infimum formula for the ordered sample and proves that every partition has strictly larger loss. The proof subtracts the fixed integral of $f^2$ and compares just the occupied bins using [TwoCost](lean/Count/TwoCost.lean). A separating knot $t$ must satisfy $X_{(1)}<t\le X_{(2)}$. The two-bin objective is strictly increasing on this interval, so the infimum occurs in the limit from the right. [Merge](lean/Count/Merge.lean) also shows that in any exact optimum an occupied bin cannot be followed immediately by an empty one.

[TwoEvent](lean/Count/TwoEvent.lean) proves the ordered event has positive probability. [TwoLimits](lean/Count/TwoLimits.lean) handles either observation order and proves $S_*=\{2\}$ despite nonattainment. In the ordered example every sufficiently fine grid minimizer has exactly two occupied bins.

### Histogram and process foundations

| Files | Main declarations and scope |
|---|---|
| [Histogram](lean/Count/Histogram.lean), [Sample](lean/Count/Sample.lean) | `binLoss_eq_integral`, `split_gain`, `gain_robust`, `sampleMass_split`, `singleton_knot`. Empirical mass uses $[l,r)$, so a knot at an observation sends it to the right. The application assumes observations in $(0,1)$. |
| [Grid](lean/Count/Grid.lean) | `grid_extrema` attains both extreme occupied counts among all minimizers for each positive grid resolution. `NearFit.crossings_le_occupied` gives an injection from any finite set of certified robust crossings into occupied bins. Its hypotheses include low loss in those bins, the mesh and tolerance bounds, and the crossing margins. The allowed knots can include an entire fine grid, including when all knots are allowed. |
| [Energy](lean/Count/Energy.lean), [Fit](lean/Count/Fit.lean) | `PartitionOn.totalLoss_eq` proves the integrated squared error formula for the actual fitted histogram. `PartitionOn.fitCurve_energy` and its local version give the energy budget $2nL$ for the fitted discrepancy in time $TF(x)$, $T^3=n$. `HasEnergyOn.child_width` and `child_count` apply to disjoint failed parents. |
| [Knots](lean/Count/Knots.lean) | `PartitionOn.at_knot`, `integral_eq_fittedCDF` and `crossing_iff` identify the fitted integral with the left empirical count at every knot and with the affine bin formula throughout each closed bin. This connects crossings to the same histogram used for the energy bound. |
| [Poisson](lean/Count/Poisson.lean), [Exp](lean/Count/Exp.lean), [Bernstein](lean/Count/Bernstein.lean) | `poisson_exp_identity`, `poisson_log_max`, `poisson_max_bernstein`. The coefficients can depend on the full strictly earlier count history. The variance budget is imposed at the crossing. |
| [Jump](lean/Count/Jump.lean), [Limit](lean/Count/Limit.lean), [Mesh](lean/Count/Mesh.lean), [Oscillation](lean/Count/Oscillation.lean) | `fixed_list_bernstein` proves equation (1) under the stated independent Poisson mesh laws and a.s. `MeshPath` representation. `poisson_window_oscillation` controls the whole time window. `bernstein_catalogue` produces a single measurable good set for a countable deterministic list with summable failure budgets. |
| [Tube](lean/Count/Tube.lean), [Envelope](lean/Count/Envelope.lean) | `path_identity` and `path_mass_bound` handle finite drift, jump and curve updates. `uniform_tube_bound` proves the deterministic bootstrap. `exists_tube_envelope` gives a measurable simultaneous envelope with a fourth moment **assuming** `chainControl` outside measurable failure events of exponentially small probability. `envelope_moment` covers every integer moment. |

### Joint Poisson tube lemma

[JointTube](lean/Count/JointTube.lean) proves **MeshLaws.fourth_moment_envelope** in the notation of Lemma 1 of the [bin-count draft](note/count-growth.pdf). Fix a jump size $0<\epsilon\le1$. Given the Poisson mesh laws stated below, there is a measurable $Q\ge1$ with $\mathbb E Q^4\le C_4$ independent of $\epsilon$. Almost surely, simultaneously for every absolutely continuous $u$ on $[0,1]$ with square-integrable derivative of energy at most one and every $\epsilon\le a\le1$,

$$
\int_0^1 \mathbf 1_{\{|Z(t-)-u(t)|\le a\}}\,dt
+\epsilon^2 \#\{t\in\tau:|Z(t-)-u(t)|\le a\}\le Q a.
$$

**MeshLaws.tube_envelope** supplies one $Q$ for all integer moments $k\ge0$, with the explicit upper bound `Tube.momentBound 12 tubeFactor k` on $\mathbb E Q^k$. It uses the disjoint-increment energy budget, which [Absolute](lean/Count/Absolute.lean) derives from the paper's assumptions. Both the curve and radius may depend on the observed configuration. No measurability of their selection is needed for this inequality. The proof uses a separate event for each jump size. It does not assert a common null set over $\epsilon$.

**How the geometric construction works.** [Cuts](lean/Count/Cuts.lean) orders all jumps and leaf boundaries together with 0 and 1. On $[s,t)$, perform the jump at $s$ if present, drift for $t-s$, then apply the change $v(s)-v(t)$ of the rounded curve to the discrepancy. A jump at a knot therefore uses the new approximation and the pre-jump process value. The interval ending there uses the old approximation. Continuity of $u$ gives its error bound at the end of that drift. A jump at 1 is excluded by the count laws.

[Drift](lean/Count/Drift.lean), [Triples](lean/Count/Triples.lean) and [Realize](lean/Count/Realize.lean) verify the concatenation. The total budget is exactly $1+\epsilon^2\#\tau$, the change in the approximation costs at most 2, and both the compensated integral and joint tube mass agree exactly with the physical quantities. [Family](lean/Count/Family.lean) supplies the [Bridge](lean/Count/Bridge.lean) certificates by including every coarser scale for the same curve. Curves missing the radius-two tube contribute zero. [Mass](lean/Count/Mass.lean) rounds arbitrary radii upwards, costing at most a factor two.

For $y\ge1$, **MeshLaws.tube_event** bounds all the masses by $\mathrm{tubeFactor}\cdot y^{12}a$ outside a measurable event of probability at most $12e^{-y}$. Taking the first successful positive integer $y$ yields the envelope without taking a measurable supremum over curves. The constants are intended for existence proofs.

### Simultaneous dyadic estimates

The main results are §2–4 of the [proof audit](note/count-audit.pdf) through the increment bound and the comparison to the unshifted sign test. [Process](lean/Count/Process.lean) defines **MeshLaws** for a random finite set of jump times $\tau$ at a fixed $0<\epsilon\le1$. Almost surely all times lie in $(0,1]$. At every resolution $m>0$ the cell counts on $((i/m),(i+1)/m]$ are measurable and jointly independent Poisson variables of mean $1/(m\epsilon^2)$. Resolutions need no independence. The same configuration defines the pre-jump path $Z(t)=\epsilon\,\#\{s\in\tau:s<t\}-t/\epsilon$.

**MeshLaws.smooth_event** gives one measurable event with failure probability at most $12e^{-y}$ for $y\ge1$. [Shift](lean/Count/Shift.lean) gives **MeshLaws.piecewise_event** for a fixed sequence of rules with at most countably many discontinuities. The event is simultaneous in all eligible unit-energy curves, all their rounded approximations, and all admissible scales. The rule sequence, jump size and tail parameter are fixed before taking the event.

In [Chain](lean/Count/Chain.lean), write $a_j=2^{-j}$ and let $Q_J$ be the maximum of 1 and the supremum over all unit-energy curves and $j\le J$ of the time in the radius-$a_j$ tube divided by $a_j$. This is finite pathwise. Its measurability is immaterial. The predicate **DyadicEstimates** gives, for $1\le j\le J+\ell$,

$$
|M_j-M_{j-1}|\le K(C,\ell)\,y^2 Q_J^{5/6}(1+j)^3\,2^{-j/6}.
$$

Here $M_j$ is the compensated sum of the rule applied to $Z-v_j$. Each rule takes values in $[0,1]$ and equals the positive sign indicator outside $[-Ca_j,Ca_j]$. We require $\epsilon\le C a_{J+\ell}$. The smooth rule uses $C=5$ and $a_J\ge\epsilon$ with $\ell=0$. The base term is at most $K(C,\ell)y^2$ whenever the curve comes within 2 of $Z$. The explicit constants are conservative. For example, the catalogue uses $y+j+1$ in the exponent in place of $1+j+\log(1+y)$, which preserves the displayed powers.

| Step | Lean implementation |
|---|---|
| Construct the approximation | [Dyadic](lean/Count/Dyadic.lean) proves covering, disjointness, nesting, depth $d<2j+5$ and at most $64w/a_j^2$ leaves of width $w$. [Rounding](lean/Count/Rounding.lean) proves existence with error at most $3a_j/4$ and variation at most 2. [RuleIntegral](lean/Count/RuleIntegral.lean) proves integrability. |
| Control the path and count active cells | [LocalWindow](lean/Count/LocalWindow.lean) and [Windows](lean/Count/Windows.lean) use consecutive coordinates of a finer global mesh and give a failure budget $4e^{-y}$. [Active](lean/Count/Active.lean), [Live](lean/Count/Live.lean) and [Powers](lean/Count/Powers.lean) bound the active list length, charge variance to the narrow tube and eliminate the cell width. |
| Form a deterministic catalogue | [Alphabet](lean/Count/Alphabet.lean) counts words recording depth, location and two rounded values. Arbitrary words may overlap. [Coding](lean/Count/Coding.lean) clips their sums to $[-1,1]$ and proves the selected word agrees exactly with the desired test on $[0,1)$. Jumps at 1 form a null event. |
| Control every word before selection | [Compensated](lean/Count/Compensated.lean), [ListedTail](lean/Count/ListedTail.lean) and [SignTail](lean/Count/SignTail.lean) derive each test bound from the count laws. [Entropy](lean/Count/Entropy.lean) sums over scales, lengths, words and variance budgets with total failure probability at most $8e^{-y}$. [Selection](lean/Count/Selection.lean) then permits the observed active list and variance level. |
| Shift the last sign test | **simultaneous_shift** in [Shift](lean/Count/Shift.lean) chooses $m$ using only $C,\ell,y,B,\delta$. For fixed $J,\epsilon,b$ with $m<J+\ell$ and $\max(\epsilon,|b|)\le Ca_{J+\ell}$, on the good event and **provided** $Q_J\le B$, the final shifted compensated sum differs from the ordinary unshifted one by less than $\delta$ for every eligible $\|u\|_\infty\le a_m$ and every valid terminal approximation. The joint event below handles the time-mass condition. |

**Joint event.** [JointShift](lean/Count/JointShift.lean) proves **joint_shift_event**. Choose $x,y\ge1$ and $B=\mathrm{tubeFactor}\cdot x^{12}$. For $\epsilon\le a_J$ the joint tube bound implies $Q_J\le B$. The tube bound and shifted comparison therefore hold together outside an event of probability at most $12e^{-x}+12e^{-y}$. The cutoff is uniform over probability spaces and jump sizes.

### Simultaneous robust crossings

[Crossing](lean/Count/Crossing.lean) proves **robust_crossings_absolute**, Lemma 2 of the draft. There are universal $\eta,\beta,\epsilon_0>0$. For any model satisfying `MeshLaws` with $\epsilon<\epsilon_0$, one measurable event of probability at least $1/512$ has $\|Z\|_\infty\le129$. On this event every absolutely continuous curve with square-integrable derivative and $\|u\|_\infty+\sqrt{e(u)}\le\eta$ satisfies

$$
\#\{t\in\tau:Z(t-)-u(t)<-\beta\epsilon,\quad Z(t)-u(t)>\beta\epsilon\}
\ge \beta/\epsilon .
$$

**robust_crossings** allows the two bounds $\|u\|_\infty\le\eta$ and $e(u)\le\eta^2$ separately, using the disjoint-increment definition of energy. The event is chosen before the curve, so this applies even when the curve depends on the jumps.

1. [Moments](lean/Count/Moments.lean) and [Isometry](lean/Count/Isometry.lean) give the endpoint moments and the predictable mesh isometry. [SignMesh](lean/Count/SignMesh.lean) and [SignMoments](lean/Count/SignMoments.lean) pass to the sign integral $M$ by dominated convergence at fixed $\epsilon$. The sign test uses the pre-jump state. Its discontinuity is harmless because the set of possible hits is countable and deterministic.
2. [Excursion](lean/Count/Excursion.lean) proves $\Pr(Z(1)_+-M>1/8)\ge1/256$. The proof uses $12z^2-z^4\le16|z|$ and completes squares. Intersecting with the joint shift and window events costs at most $28e^{-16}$.
3. [Rounding](lean/Count/Rounding.lean) bounds the variation of the approximation by $2\eta$. [Tanaka](lean/Count/Tanaka.lean) sums the positive-part identity with the left derivative. [Margins](lean/Count/Margins.lean) charges the remainders of jumps that miss a margin to the tube of radius $2\epsilon$. Each remaining jump contributes at most $\epsilon$.
4. The tube bound fixes the shift fraction $\theta$ first. The number of extra dyadic levels then ensures $a_{J+\ell}\le\theta\epsilon/4$. The coarse cutoff is uniform over probability spaces, which allows $\eta$ and $\epsilon_0$ to be fixed before the model and jump size.

### Conditioning and fixed samples

The model uses probability coordinates $y=F(x)=(x+x^2)/2$. A window $(a,a+b]$ corresponds to $(Ta,T(a+b)]$ in the paper, where $T^3=n$. Its expected count is $nb=T^2(Tb)$ and its rescaled jump size is $\epsilon=(nb)^{-1/2}$. Windows are fixed before observing the data.

**[FixedSample](lean/Count/FixedSample.lean).** For iid data from $f(x)=1/2+x$ on $[0,1]$, **fixed_sample_envelope** gives one measurable envelope per window with a fourth moment bounded uniformly in $n,a,b$ whenever $1\le nb$ and $b\le1/2$. It controls the joint tube mass simultaneously for all curves of energy at most one and all radii in $[\epsilon,1]$. This permits later selection among a finite or countable family of deterministic windows. Selection still needs a bound on the sum over the selected windows.

**[FixedBlocks](lean/Count/FixedBlocks.lean).** For $m$ disjoint windows, each with sufficiently small rescaled jump size, **fixed_sample_crossings** proves that at least $m/2048$ windows satisfy the full simultaneous crossing conclusion outside a measurable failure event of probability at most

$$
C\sqrt n\,\exp(-m/2048).
$$

The bound is useful when the exponential dominates the conditioning cost. The general theorem **fixed_sample_windows** applies to arbitrary events measurable in the respective window counts with Poisson probabilities at least $p>0$. It gives a fraction $p/4$ and exponent $-pm/4$. These crossing events alone give no information about the increments on either side of the window.

| Step | Verified result |
|---|---|
| Fixed-size law | [UniformTime](lean/Count/UniformTime.lean) proves the CDF transformation on the product distribution and almost-sure simplicity. [Mixture](lean/Count/Mixture.lean) first draws a Poisson size and then an ordered iid sample. **sampleTimes_slice** identifies the restriction to size $n$ with the transformed iid law multiplied by the central Poisson mass. |
| Poisson splitting | [Splitting](lean/Count/Splitting.lean) computes the characteristic functional and proves the Poisson count law and independence on disjoint cells. [PoissonWindow](lean/Count/PoissonWindow.lean) verifies **window_mesh_laws** at every resolution. On samples with ties the rescaled jump set is defined to be empty. Such samples have probability zero. |
| Conditioning cost | [Atoms](lean/Count/Atoms.lean) proves both mass bounds for $n\ge1$ with $C=2e$. [LocalTransfer](lean/Count/LocalTransfer.lean) and [Condition](lean/Count/Condition.lean) give a factor $C\sqrt n$ for global failures and $C$ for nonnegative integrable local statistics when the complement has mean at least $n/2$. |
| Local measurability | [FieldIndep](lean/Count/FieldIndep.lean), [LocalCounts](lean/Count/LocalCounts.lean) and [WindowRecord](lean/Count/WindowRecord.lean) give independence of all local counts from the outside count. [LocalEnvelope](lean/Count/LocalEnvelope.lean) and [LocalCrossing](lean/Count/LocalCrossing.lean) apply the two Poisson lemmas on the smaller $\sigma$-algebra generated by these counts. |
| Multiple windows | [BlockChar](lean/Count/BlockChar.lean) and [Blocks](lean/Count/Blocks.lean) give mutual independence of the full count records on disjoint regions in the Poisson model. [Success](lean/Count/Success.lean) bounds the probability of too few successes. Conditioning transfers this single event without assuming independence in the fixed sample. |

### Deterministic lower bound on good blocks

Write $T=n^{1/3}$. Under the grid and tolerance conditions below, on a tie-free interior sample with $k$ good blocks whose central windows are disjoint, [blocks_le_occupied](lean/Count/LowerBlock.lean) proves

$$
m\ \ge\ k\beta T\sqrt d.
$$

In particular, $k\ge\alpha T$ gives $m\ge\alpha\beta\sqrt d\,n^{2/3}$. The fit and the crossing locations may depend on the data. The event is defined without selecting either. [Lower](lean/Count/Lower.lean) proves that high probability for this event implies the simultaneous bound for all $G\ge Dn^2$, every tied grid minimizer and every unrestricted fit within $c/n^3$ of the infimum. The same $c>0$ works for the tolerance and the count after taking a minimum. [BlockFrequency](lean/Count/BlockFrequency.lean) supplies the frequency hypothesis of **lower_of_tube_frequency**.

1. **Path conditions.** [BufferTubes](lean/Count/BufferTubes.lean) uses forward increments on the two flat buffers of length $4L$, a crossing window of length $d$, a linear return over the next $d$, and two exterior guards of slope one. [BlockPath](lean/Count/BlockPath.lean) relates the right-continuous path to the count strictly before any knot. The difference is at most $1/T$, even at a sample-selected observation. [BufferParams](lean/Count/BufferParams.lean) chooses $d$, then $\rho$, then $\gamma$, independently of $n$.
2. **Forcing knots and replacing bins.** [ForceKnot](lean/Count/ForceKnot.lean) tests a split near each buffer midpoint using [BufferBase](lean/Count/BufferBase.lean). [Replacement](lean/Count/Replacement.lean) cancels the exterior bins in the global loss comparison. The full patch incurs one optimization tolerance. [BufferPatch](lean/Count/BufferPatch.lean) constructs it recursively with admissible endpoints, removing pieces of transformed width in $[\rho/2,2\rho]$ and leaving a bridge of width in $[2d,3d]$.
3. **Local energy.** In $n$ times loss, [BufferCost](lean/Count/BufferCost.lean) bounds the bridge by $24d^3$ and a short bin by $12\rho^2$ times its transformed width. The short bins together cost at most $d^3$. [FlatBlock](lean/Count/FlatBlock.lean) bounds the selected fit between the two knots by $26d^3$, including the tolerance. [BufferEnergy](lean/Count/BufferEnergy.lean) gives energy at most $52d^3$ and proves the two smallness conditions for the rescaled fitted curve.
4. **Counting.** [PhysicalCross](lean/Count/PhysicalCross.lean) converts the two robust margins to $\beta/n$ in CDF units. Every bin meeting the central window lies between the forced knots and has scaled cost at most $3/4$. [LowerBlock](lean/Count/LowerBlock.lean) applies crossing separation once to the union of the witnesses. The outer buffers may overlap. [LowerScale](lean/Count/LowerScale.lean) verifies the grid and tolerance inequalities with constants fixed before the sample size.

### Probability of buffered crossings

[BlockFrequency](lean/Count/BlockFrequency.lean) proves **occupied_lower**. One measurable event with probability tending to one gives the lower bound for all eligible grids, all ties and all unrestricted near-minimizers. The constants are existential. The proof uses the following steps.

- [TubeMass](lean/Count/TubeMass.lean) gives a lower bound of $cu$ for the probability that a standardized Poisson count falls within $u$ of a bounded target, for $0<u\le1$ and a sufficiently large mean. [ZoneMax](lean/Count/ZoneMax.lean) bounds the probability of excessive oscillation inside a step. [TubeSteps](lean/Count/TubeSteps.lean) chooses a fixed number of steps so the oscillation failure costs at most half the endpoint probability. [TubeProb](lean/Count/TubeProb.lean) multiplies the resulting positive lower bounds. The threshold is uniform over positions and bounded linear targets.
- [CoreTube](lean/Count/CoreTube.lean) bounds the terminal increment of the central crossing window by 129. [ReturnTube](lean/Count/ReturnTube.lean) covers the possible increments by finitely many intervals, retains one carrying a fixed fraction of the crossing probability, and uses an independent return tube for its representative. The tolerance absorbs the error for every endpoint in the selected interval.
- [Region](lean/Count/Region.lean) provides independence and measurability for events defined by all counts in disjoint regions. [Guards](lean/Count/Guards.lean) gives each exterior guard probability at least $1/2$ uniformly in its length. [BlockLaw](lean/Count/BlockLaw.lean) combines the crossing and return, two flat buffers and two truncated guards. Each trial succeeds with probability at least a fixed $q>0$.
- [Packing](lean/Count/Packing.lean) uses $k^3$ groups of $k$ blocks, with $k=\lfloor(T/W)^{1/4}\rfloor$ and $W=2(8L+2d)$. Within a group the extended blocks are disjoint up to guard length $R=Wk^3/4$. [PackSuccess](lean/Count/PackSuccess.lean) applies concentration within groups and a union bound across groups. One global oscillation estimate handles **all** increments beyond $R$. This replaces the logarithmic truncation in the draft.

[PackScale](lean/Count/PackScale.lean) verifies that the resulting failure bound after conditioning tends to zero,

$$
C\sqrt n\left(2e^{-k}+k^3 e^{-qk/4}\right)\longrightarrow 0.
$$

Thus at least $qT/(64W)$ blocks succeed with high probability. No independence between fixed-sample blocks is assumed.

### Why raw Poisson counts suffice

For independent $X_i\sim\mathrm{Pois}(r_i)$ and a real coefficient $a_i$ chosen from the earlier counts, the exponential weight has mean one,

$$
\mathbb E\exp\left(\sum_i [a_i X_i-r_i(e^{a_i}-1)]\right)=1.
$$

This follows by changing each Poisson mean to $r_i e^{a_i}$ and integrating one coordinate at a time. Setting later coefficients to zero after the first crossing proves the maximal version. For $|h_i|\le b$, put $M_k=\sum_{i<k}h_i(X_i-r_i)$ and $V_k=\sum_{i<k} r_i h_i^2$. The bound is

$$
\Pr\{\exists k\le m: |M_k|\ge\sqrt{2vx}+2bx/3,\ V_k\le v\}\le 2e^{-x}.
$$

The restriction is on the coefficient of **one jump**. A cell may contain arbitrarily many jumps. For $m$ equal cells take $h_i=\epsilon H_i$ and $r_i=1/(m\epsilon^2)$. The variance sum is exactly $m^{-1}\sum H_i^2$. The mesh uses $(i/m,(i+1)/m]$ and evaluates the test at $i/m$, so a jump on a mesh endpoint is approached strictly from the left. Dominated convergence handles the time terms under almost-everywhere left continuity. The limiting bound has a strict excess and allows $V=v$. The listed tests with countably many state discontinuities satisfy the needed representation and jump conditions by `listed_bernstein_off`.

### General pilots on the unit interval

[GeneralPilot](lean/GeneralPilot.lean) concerns histograms fitted to a density estimate $g$ in place of the true density, with the same sample used for both steps. Here $f$ is any density in $H^1[0,1]$, $L_f(H)=\|H-f\|_2^2$ and $L_*$ is its infimum over finite partitions at the given sample. Build and check with

```sh
lake build GeneralPilot
lake env lean oracle/lean/GeneralPilotCheck.lean
```

- **projected_fitsWell** in [Main](lean/GeneralPilot/Main.lean). Let $q_n$ be any jointly measurable estimate with $n^{2/3}\mathbb E\|q_n-f\|_2^2\to0$. Project it onto continuous linear splines on $\lceil n^{1/3}\rceil$ equal cells and fit the histogram to the projection up to $\tau_n>0$ with $n^{2/3}\tau_n\to0$. Then $n^{2/3}\mathbb E[L_f(H)-L_*]\to0$ for every selection with measurable loss, one integrable variable with mean $O(n^{2/3})$ bounds the occupied counts of all near fits, and a measurable selection exists. The projection satisfies conditions (P') and (D) of the [plan](notes/general-pilots-lean.md).
- **data_driven_histogram** in [Spline](lean/GeneralPilot/Spline.lean). The same conclusions for one rule that does not depend on $f$: linear spline estimates with $1,2,4,\ldots$ cells up to $n^{1/3}$, least-squares cross-validation on the same sample, then the histogram within $n^{-3}$ of the best fit.
- **cv_risk** in [CV](lean/GeneralPilot/CV.lean). For $N$ linear estimates whose kernels have uniformly bounded $L^2$ operator norms (also for the transpose) and squared column norms at most $D_0n$, the selected estimate has risk at most $4\min_jM_j+C_fN/n$, where $M_j$ is the risk of candidate $j$. All ties are allowed.
- **compact_risk_of_oracle** in [Excess](lean/GeneralPilot/Excess.lean) transfers a limit of $n^{2/3}\mathbb E L_*$ to the fitted histogram. The limit is a hypothesis there. The next section proves it.

### Sharp risk on the unit interval

[SharpRisk](lean/SharpRisk.lean) follows the [written proof](notes/sharp-risk-lean.md). Build and check with

```sh
lake build SharpRisk
lake env lean oracle/lean/SharpRiskCheck.lean
```

- **sharp_oracle_risk** in [Main](lean/SharpRisk/Main.lean). There is one $C>0$ such that $n^{2/3}\,\mathbb E L_*\to C\int_0^1(f|f'|)^{2/3}$ for every density $f\in H^1[0,1]$. Zeros, flat pieces and the uniform density are allowed. $C$ is the infimum of a Gaussian grid problem over all grids. Lean does not state that it equals the constant defined by Brownian motion in the paper.
- **pilot_sharp_risk** in [Pilot](lean/SharpRisk/Pilot.lean). The same limit for the risk of a histogram fitted, within $o(n^{-2/3})$, to any pilot with risk $o(n^{-2/3})$.
- **data_driven_sharp**, same file. One rule computed from the sample alone has this limit for every such $f$, and $O(n^{2/3})$ occupied bins on average.
- **grid_sharp_risk** in [GridRisk](lean/SharpRisk/GridRisk.lean). The best histogram with knots in $\{0,1/G_n,\dots,1\}$ has the same limit for every $G_n$ with $G_n/n^{1/3}\to\infty$. The grid is fixed in advance and does not depend on $f$. **grid_pilot_sharp** in [FewBins](lean/SharpRisk/FewBins.lean) gives the same for the best fit to an accurate pilot on the grid.
- **any_knots** in [KnotPilot](lean/SharpRisk/KnotPilot.lean) and **knots_uniform** in [KnotRisk](lean/SharpRisk/KnotRisk.lean). One error $R_n$ with $\mathbb ER_n=o(n^{-2/3})$ bounds the excess loss for *all* sets of allowed knots that leave no gap longer than $d_n=o(n^{-1/3})$, and for all fits within $o(n^{-2/3})$ to an accurate pilot. So the knots may be chosen from the sample. See [any-knots.md](notes/any-knots.md).
- **few_bins_sharp**, same file. For every $\omega_n\to\infty$ one rule computed from the sample has at most $\omega_n n^{1/3}$ bins for large $n$ and this limit for every such $f$.
- **binsNeeded_small** and **optimal_and_sufficient**, same file. With probability tending to one, at most $\omega_n n^{1/3}$ bins come within $\delta n^{-2/3}$ of the oracle loss, while for nonuniform $f$ every histogram whose loss is close enough to the least loss has at least $c\,n^{2/3}$ occupied bins. (The least loss over free knots is often not attained, so this is stated with the counts that occur arbitrarily close to it.) `binsNeeded_whp` in [StatementAudit](lean/StatementAudit.lean) is the first part with a measurable event. The matching lower bound is `bins_not_enough` below.

### Sharp risk on the line

[LineRisk](lean/LineRisk.lean) follows [any-knots.md](notes/any-knots.md), section 2. Build and check with

```sh
lake build LineRisk
lake env lean oracle/lean/LineRiskCheck.lean
```

- **line_sharp_risk** in [Risk](lean/LineRisk/Risk.lean). $n^{2/3}\,\mathbb E L_*\to C\int_{\mathbb R}(f|f'|)^{2/3}$ for every density $f\in H^1(\mathbb R)$, with the same $C$ as on $[0,1]$. The integral is finite and positive. There is no condition on the support, the zeros or the moments.
- **line_any_knots** in [Knots](lean/LineRisk/Knots.lean). One error $R_n$ with $\mathbb ER_n=o(n^{-2/3})$ for all sets of allowed knots with gaps at most $d_n=o(n^{-1/3})$ on $[-K_n,K_n]$, $K_n\to\infty$, and at most $An^{-1/3}$ elsewhere, and all fits within $o(n^{-2/3})$ to an accurate pilot.
- **line_scale_knots** in [Scale](lean/LineRisk/Scale.lean). The case of a grid with location and scale computed from the sample, if these stay in a compact set with probability close to one.
- **gauss_pilot_sharp** in [PilotRule](lean/LineRisk/PilotRule.lean). One rule computed from the sample with a Gaussian kernel estimate has this limit for every density in the modulus class of `KernelPilot`. The next theorem needs no modulus.
- **line_cv_rule** in [KernelCv](lean/KernelCv.lean) (check with `lake env lean oracle/lean/KernelCvCheck.lean`). One rule computed from the sample alone has this limit for **every** density in $H^1(\mathbb R)$, and its mean excess over the oracle is $o(n^{-2/3})$. It fits the histogram to a kernel estimate from the same sample. The width is one of $1,\frac12,\frac14,\dots$ down to about $1/n$, chosen by least-squares cross-validation. The kernel is any symmetric probability density $k$ with $\int k^2$ and $\int u^2k$ finite, for example the normal density (`gauss_cv_rule`). No condition on tails, moments or further smoothness.
- **half_cv_pilot** in [Half](lean/KernelCv/Half.lean). On $[0,\infty)$ the same estimate, with the kernel reflected at $0$, has risk $o(n^{-2/3})$ for every density in $H^1[0,\infty)$, also if $f(0)>0$.
- **The half-line** in [HalfRisk](lean/HalfRisk.lean) (check with `lake env lean oracle/lean/HalfRiskCheck.lean`). Bins lie in $[0,\infty)$, and $f\in H^1[0,\infty)$ is any density, with $f(0)>0$ allowed. **half_sharp_risk**: $n^{2/3}\,\mathbb EL_*\to C\int_0^\infty(f|f'|)^{2/3}$, finite and positive. **half_pilot_risk**, **half_any_knots**: the same limit for histograms within $o(n^{-2/3})$ of the best fit to a pilot with risk $o(n^{-2/3})$, also with fine sets of allowed knots that contain $0$. **half_cv_rule**: one rule computed from the sample alone has this limit for every such $f$, with mean excess $o(n^{-2/3})$ over the oracle. It is the rule of `line_cv_rule` with the kernel reflected at $0$.
- **The count and the contents** in [LineCount](lean/LineCount.lean) (check with `lake env lean oracle/lean/LineCountCheck.lean`). Let $f$ be in $H^1$ of $I=\mathbb R$ or $I=[0,\infty)$, monotone far out, with $\mathbb E|X|^\delta<\infty$ for some $\delta>0$. **line_count_law**, **half_law**: with probability tending to one, all histograms with loss close enough to the least loss have $|m/n^{2/3}-\kappa\int(f|f'|)^{1/3}|\le\varepsilon$, and the shares of bins with $k$ observations are within $\varepsilon$ of the Borel law in $\ell^1$. The integral is finite and positive. **line_extreme_counts**: the same for the least and the greatest count. How close is enough may depend on the sample. Examples (check with `lake env lean oracle/lean/LineExamplesCheck.lean`): all normal densities (`normal_count_law`, `normal_threshold`), the standard Cauchy density, and all exponential densities, where $\int(f|f'|)^{1/3}=\frac32$ and $m/n^{2/3}\to\frac32\kappa$ whatever the scale (`exp_count_law`).
- **The threshold** in [LineThreshold](lean/LineThreshold.lean) (check with `lake env lean oracle/lean/LineThresholdCheck.lean`). **line_not_enough**, **half_not_enough**: for every density in $H^1(I)$ and every $\lambda$, all histograms with at most $\lambda n^{1/3}$ bins have loss at least $(1+\eta)L_*$ for some $\eta>0$, with probability tending to one. **line_threshold_iff**, **half_threshold_iff**: if $f$ is monotone far out, at most $K_n$ bins suffice for $(1+\delta)L_*$, every $\delta>0$, if and only if $K_n/n^{1/3}\to\infty$.
- **A penalized histogram** in [FrequencyRule](lean/FrequencyRule.lean) (check with `lake env lean oracle/lean/FrequencyRuleCheck.lean`). **penalized_sharp**: one rule computed from the sample minimizes $\int h^2-2\int h\,dF_n+\Lambda\|h-P_{\hat m}h\|^2$ over the histograms on $[0,1]$ with bins of length at most $(n^{1/3}/\hat m)^{1/4}n^{-1/3}$, up to a tolerance $o(n^{-2/3})$. $P_m$ is the projection on the cosines of frequency at most $m$, $\hat m$ is a power of two chosen by cross-validation of the cosine series, and $\Lambda=4n^{1/3}/\hat m$. For every density in $H^1[0,1]$ its risk has the limit of the oracle, $C\int(f|f'|)^{2/3}$. **freq_fits**, **low_fits**: the upper bound for all minimizers at once, for every larger $\Lambda$ and for the penalty alone. **free_cv_sharp**: without any bound on the bins, for a fixed $\Lambda\ge8$, the scaled risk is at most $(1+8/\Lambda)$ times that limit plus $K_f/\Lambda$ as $n\to\infty$. **free_sharp**: the same with $m=\lfloor n^{1/3}/\beta\rfloor$, $\beta\to\infty$ and then $\Lambda\to\infty$. Proof plan: [Plan.md](lean/FrequencyRule/Plan.md).
- **The taut string histogram** in [TautString](lean/TautString.lean) (check with `lake env lean oracle/lean/TautStringCheck.lean`). **taut_string_risk**: for every piecewise monotone density $f\in H^1[0,1]$ and every radius with $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$, $n^{2/3}$ times the risk tends to $G\int(f|f'|)^{2/3}$, for the histogram and for the slope of the string. **taut_string_rule**: one measurable rule for all $f$. **string_exists**, **string_unique**, **string_minimizes**: the string exists, is unique, and its slope is the least squares fit with penalty $\varepsilon\operatorname{TV}$. **chernoff_constant**: $G=4^{2/3}\operatorname{Var}\arg\max_t(W(t)-t^2)$ for every two-sided Brownian motion $W$. Lean has $G>0$ and not the value $0.664$. The proof is in [the note](notes/taut-string-limit.md).
- **A consistent slope is enough** in [SlopeRule](lean/SlopeRule.lean) (check with `lake env lean oracle/lean/SlopeRuleCheck.lean`). Let $G_h=F_n-\int_0^\cdot h$. **histLoss_slope**: $\int(h-f)^2=\int h^2-2\int G_hf'$ plus a term without $h$. **slope_sharp**: put a slope $\hat s$ from the same sample in place of $f'$, with $\mathbb E\|\hat s-f'\|^2\to0$ at any rate, and minimize over bins of length at most $\beta n^{-1/3}$. For every $\eta>0$ and $\beta\ge\beta_0(f,\hat s,\eta)$ the scaled risk is within $\eta$ of the oracle's limit for large $n$. **slope_sharp_grow**: with bins of length at most $\beta_nn^{-1/3}$, $\beta_n\to\infty$ and $\beta_n^4\,\mathbb E\|\hat s-f'\|^2\to0$ the limit is exact. Such $\beta_n$ exist for every consistent slope, but may depend on $f$ (**exists_grow**, **spline_sharp_grow**). **spline_sharp**: the version with $\eta$ holds for the slope of the least squares spline with $J_n\to\infty$ cells, $J_n^3/n\to0$. **slope_steep**, **slope_flat**: with the slope $\sigma f'$ the loss of the minimizer is monotone in $\sigma$ on each side of $1$, on every sample. **cap_needed**: without the bound on the bins this fails. For $f(x)=2x$ there are slopes $s_n$ with $\|s_n-f'\|\to0$ such that $n^{2/3}$ times the loss of every near minimizer tends to infinity, uniformly over the samples. **steep_limit**: if $f'>0$ almost everywhere and the edges are from a finite set that contains $0$, $1$ and the sample, then for $\sigma\ge\sigma_0(X)$ the minimizer is the slope of the greatest convex minorant of $F_n$, and for $\sigma\ge1$ its loss is at most that of the minorant.

### Critical grids

[GridGeneral](lean/GridGeneral.lean) follows [grid-general.md](notes/grid-general.md), sections 2 and 3. Build and check with

```sh
lake build GridGeneral
lake env lean oracle/lean/GridGeneralCheck.lean
```

- **grid_critical_risk** in [Risk](lean/GridGeneral/Risk.lean). If $G_n/n^{1/3}\to\lambda\in(0,\infty)$, then $n^{2/3}$ times the mean loss of the best grid histogram tends to $\int_0^1c(|f'|,f,1/\lambda)$ for every density $f\in H^1[0,1]$. The function $c$ is an infimum of Gaussian lattice problems and does not depend on $f$. **grid_pilot_risk**: histograms fitted to a pilot with risk $o(n^{-2/3})$ have the same limit.
- **fine_grid_order** in [FineOrder](lean/GridFine/FineOrder.lean). For $f=\frac12+x$ and $n^{1/3}\le G\le n^{8/9}$ the mean of the least number of bins of an exact minimizer has order $n^{4/15}G^{1/5}$.
- **grid_count_order** in [CountOrder](lean/GridH1/CountOrder.lean). For every $f\in H^1[0,1]$ that is positive on $[0,1]$ and not uniform, and all $n^{1/3}\le G\le n^{3/4}$, the means of the least and of the largest number of bins of an exact minimizer both have order $n^{4/15}G^{1/5}$, with constants that depend on $f$ only. **grid_lower_probability**: for each $\delta>0$ there is $c>0$ such that the least number is below $c\,n^{4/15}G^{1/5}$ with probability at most $\delta$ for large $n$. **grid_upper_mean** holds for all $n$ and for the uniform density too.
- **grid_upper_zero** in [ZeroOrder](lean/GridH1/ZeroOrder.lean). The upper bound also holds for densities with zeros, for $n^{1/3}\le G\le C_0n^{3/4}$ and all $n$, if near each zero $z$ the density is between $c|x-z|^\alpha$ and $C|x-z|^\alpha$ with $0<\alpha<2$ and $\int_{|x-z|\le r}f'^2\le Cr^{2\alpha-1}$. The exponent may differ from zero to zero. **grid_upper_power** has the condition $|f'|\le C|x-z|^{\alpha-1}$ instead.
- **grid_lower_mean**, **grid_lower_probability_all** in [SpotOrder](lean/GridH1/SpotOrder.lean). The lower bound $c\,n^{4/15}G^{1/5}$ for the least number of bins, $n^{1/3}\le G\le n^{3/4}$ and $n$ large, holds for every density in $H^1[0,1]$ that is not uniform. There is no condition on the zeros. **grid_count_order_zero**: with the condition of `grid_upper_zero` at each zero, both means have the order $n^{4/15}G^{1/5}$.
- **placed_critical_risk** in [PlacedLimit](lean/GridGeneral/PlacedLimit.lean). The same for nonuniform grids. If the allowed knots have density $\rho$, integrable and at least $c>0$, the limit has the local mesh $1/(\lambda\rho(x))$. $\rho$ may be unbounded and discontinuous, for example $f^{1/3}|f'|^{2/3}$ mixed with a uniform share (**score_placement**). **placed_risk_indep** in [PlacedSample](lean/GridGeneral/PlacedSample.lean) is the case of a $\rho$ estimated from an independent sample. **placed_optimal** in [PlacedDual](lean/GridGeneral/PlacedDual.lean) shows that a pointwise condition with one multiplier makes a placement the best one.
- **best_placement** in [BestMain](lean/GridGeneral/BestMain.lean). For every $f\in H^1[0,1]$ that is not uniform and every $\lambda>0$, the limit constant above has a minimizer $\rho^*$ among all $\rho\ge0$ with integral one, unique almost everywhere, and $\rho^*=\lambda^{-1}(f'^2/f)^{1/3}R(f/\mu)$ with one number $\mu>0$. $R(t)$ is any minimizer of $t\varphi(r)+r$, where $\varphi(r)=c(1,1,1/r)$. Its value is the infimum over the placements that are bounded below, which are the ones **placed_critical_risk** covers. **sharpC_lt_phi** in [BestStrict](lean/GridGeneral/BestStrict.lean): $\varphi(2r)<\varphi(r)$, so $\varphi(r)>C$ for every $r>0$.
- **grid_critical_count** in [Count](lean/GridGeneral/Count.lean). If also $f>0$ almost everywhere, the least and the largest number of occupied bins among exact minimizers, divided by $n^{1/3}$, both tend in mean to $\lambda\int_{\{f'\ne0\}}\psi(f'^2/(\lambda^3f))$, with one function $\psi$ with values in $(0,1]$ (**psi_mem**). $\psi$ is defined as an upper limit over the size of a window.

### Sharp count and contents of the bins

[SharpCount](lean/SharpCount.lean) follows [sharp-count-lean.md](notes/sharp-count-lean.md). Build and check with

```sh
lake build SharpCount
lake env lean oracle/lean/SharpCountCheck.lean
```

- **data_driven_count** in [SharpMean](lean/SharpCount/SharpMean.lean), the main theorem. One histogram computed from the sample alone has, for every density $f\in H^1[0,1]$: the sharp risk $C\int(f|f'|)^{2/3}n^{-2/3}$, a number of occupied bins $m$ with $m/n^{2/3}\to\kappa\int(f|f'|)^{1/3}$ in probability and in mean, and, if $f$ is not uniform, bin contents that follow the Borel law. It is fitted to a linear spline chosen by cross-validation on the same sample. All of this is in the statement, by the structure `FittedRule`: the rule takes countably many values, each on a measurable event, and is within $n^{-3}$ of the best fit to that spline. Its loss and count are integrable for large $n$.
- **sharp_count** in [SharpCountMain](lean/SharpCount/SharpCountMain.lean) and **sharp_count_mean** in SharpMean. The count for every density in $H^1[0,1]$ and all histograms within $o(n^{-7/3})$ of the best fit to a pilot at once. The pilot needs an error $o(n^{-1/3})$ in $L^2$ (for the mean: risk $o(n^{-2/3})$) and the slope condition (D). **oracle_sharp_count**, **oracle_sharp_count_mean** are the case of the true density, **cv_sharp_count**, **cv_sharp_count_mean** the case of the cross-validated spline.
- **exists_kappa** in [KappaConst](lean/SharpCount/KappaConst.lean). The constant $\kappa$ exists, is positive and does not depend on $f$. It is the limit of the time near the fit per unit length in the Gaussian model, as the width of the tube tends to zero.
- **contents_law** in [Contents](lean/SharpCount/Contents.lean). For every density $f\in H^1[0,1]$ that is not uniform, and every pilot with $n^{1/3}\|g_n-f\|_2\to0$ in probability and the slope condition (D): with probability tending to one, every histogram within $\tau_n=o(n^{-7/3})$ of the best fit to $g_n$ has $\sum_{k\ge1}|D_k/m-p_k|\le\varepsilon$. Here $D_k$ is the number of bins with $k$ observations, $m$ the number of occupied bins, and $p_k=e^{-k}k^{k-1}/k!$ the Borel law.
- **oracle_contents**, **cv_contents**, **data_driven_contents** in [ContentsRules](lean/SharpCount/ContentsRules.lean). The cases $g_n=f$ (histograms within $o(n^{-7/3})$ of the oracle loss) and $g_n$ the linear spline chosen by cross-validation on the same sample. The last theorem gives one rule computed from the sample that has both the sharp risk and these contents, for every such $f$.
- **deficit** in [Deficit](lean/SharpCount/Deficit.lean). The number of up-crossings of the empirical over the fitted distribution function is at most the number of occupied bins of such a histogram plus $o(n^{2/3})$. The other direction is **occupied_le_ups** in [SharpCountMain](lean/SharpCount/SharpCountMain.lean).
- **sample_tube** in [SampleScale](lean/SharpCount/SampleScale.lean). On intervals where $f$ is bounded below, the number of up-crossings is $n^{1/3}$ times the time spent near the fit (a tube of small fixed width, divided by the width), up to a small multiple of $n^{2/3}$ in mean, for all histograms of bounded scaled loss at once.
- **rigidity**, **exists_tubeDensity** in [Rigidity](lean/SharpCount/Rigidity.lean) and [TubeDensity](lean/SharpCount/TubeDensity.lean). In the Gaussian model a small reward or penalty for time near the fit changes the least cost by the same amount to first order, so the time per unit length has a limit.
- **perturbed_compare**, **tilt_limit** in [Perturbed](lean/SharpCount/Perturbed.lean) and [TwoBlocks](lean/SharpCount/TwoBlocks.lean). The comparison with blocks when that penalty is added, and the limit of the blocks.

The almost sure sharp loss is **oracle_loss_ae** in [OracleLoss](lean/AlmostSure/OracleLoss.lean): for one infinite iid sequence from any density $f\in H^1[0,1]$, $n^{2/3}L_*\to C\int_0^1(f|f'|)^{2/3}$ with probability one, where $L_*$ is the loss of the best histogram of the first $n$ observations.

The count and the contents almost surely are **oracle_count_ae** and **oracle_contents_ae** in [FinalMain](lean/AlmostSure/FinalMain.lean): with probability one, every sequence of histograms within $\tau_n=o(n^{-7/3})$ of the best loss has $m/n^{2/3}\to\kappa\int_0^1(f|f'|)^{1/3}$ and, if $f$ is not uniform, contents that tend to the Borel law in total variation. **pilot_count_ae** and **pilot_contents_ae** are the same for histograms fitted to estimates $g_n$ that are close to $f$ along the sequence (`PathClose`). For linear splines with between $n^{1/3}/2$ and $2n^{1/3}$ cells, their number not chosen from the sample, $n^{1/3}\|g_n-f\|_2\to0$ along the sequence is enough (`spline_pathClose`). The cross-validated spline satisfies this almost surely, see the next item. Check with `lake env lean oracle/lean/AlmostSureCheck.lean`.

**One rule from the sample, almost surely** (`oracle/lean/SplineSure`, check with `lake env lean oracle/lean/SplineSureCheck.lean`). **data_driven_ae**: there is one rule computed from the sample alone, a histogram fitted to the cross-validated linear spline, such that for every $f\in H^1[0,1]$, along one infinite iid sequence with probability one, $n^{2/3}L\to C\int(f|f'|)^{2/3}$, $m/n^{2/3}\to\kappa\int(f|f'|)^{1/3}$ and, if $f$ is not uniform, the contents tend to the Borel law in total variation. **cvSpline_close_ae**: $n^{2/3}\|\hat g-f\|^2\to0$ almost surely.

**Uniform sharpness** (`oracle/lean/Uniform`, check with `lake env lean oracle/lean/UniformCheck.lean`). **uniform_holder**: for $\alpha,\eta,\varepsilon>0$ and $L$ there is $N$ such that for all $n\ge N$ and all densities with $|f'|\le L$, $|f'(x)-f'(y)|\le L|x-y|^\alpha$ and $\sup f\ge1+\eta$, the fit to the cross-validated spline has at most $1+\varepsilon$ times the oracle's risk. **uniform_compact**: the same for every compact set in $H^1[0,1]$ without the uniform density. **uniform_rule**: one rule has these properties and those of `data_driven_ae`. **oracle_lower**: $\mathbb EL_*\ge cn^{-2/3}$ for all $n\ge N_0$, where $c>0$ and $N_0$ depend on a bound for $\int f'^2$ and on $\eta$ only.

**No uniform rule on Lipschitz classes** (`oracle/lean/NoUniform`, check with `lake env lean oracle/lean/NoUniformCheck.lean`). **no_uniform_lipschitz**: there is an absolute $c>0$. For every $L>0$ there are $\eta>0$ and $N$ such that for all $n\ge N$ and every map from samples to histograms, some density with Lipschitz constant $L$, $f\ge\frac12$ and $\sup f\ge1+\eta$ gives it a risk of at least $(1+c)\mathbb EL_*$. Together with `uniform_holder`: a bounded slope is not enough, a Hölder continuous slope is. **no_uniform_ball**: for every density $f_0\in H^1[0,1]$ there is $c>0$ such that for every $\delta>0$, all large $n$ and every map from samples to histograms, some density $f$ with $\|f-f_0\|_{H^1}\le\delta$ gives it a risk of at least $(1+c\min(\delta^2,1))\mathbb EL_*$, and $\mathbb EL_*>0$. So no rule is uniformly sharp on a ball in $H^1$, however small.

**The menu computed from the same sample** (`oracle/lean/SampleMenu`, check with `lake env lean oracle/lean/SampleMenuCheck.lean`). The allowed knots are the $\lfloor\lambda n^{1/3}\rfloor$ quantiles of $(1-\lambda^{-1/2})\hat\rho+\lambda^{-1/2}$, where $\hat\rho\propto\hat f^{1/3}|\hat f'|^{2/3}$ and $\hat f$ is the cross-validated spline. The histogram is the best fit to $\hat f$ with these knots. **sample_menu_order**: with $O=C\int(f|f'|)^{2/3}$ and $J=\int f^{1/3}|f'|^{2/3}$, its risk is at most $n^{-2/3}(O+KJ^{3/2}\lambda^{-1/2})$ to leading order, and no menu of that size fixed in advance, even one that knows $f$, has an oracle risk below $n^{-2/3}(O+cJ^{3/2}\lambda^{-1/2})$. $c,K$ are absolute, first $n\to\infty$ and then $\lambda\to\infty$. **random_menu**: the limit risk for every placement $\hat\rho_n$ that depends on the sample, is bounded below by one constant $c>0$ for all samples, has a measurable loss, and satisfies $\mathbb E\int|\hat\rho_n-r|\to0$.

**Exact constants for few bins** (`oracle/lean/PriceLaw`, check with `lake env lean oracle/lean/PriceLawCheck.lean`). The hypothesis is `PriceLaw c`: $s^{-5/6}(P(s)-C)\to c$ as $s\to0$. It is proved in `oracle/lean/PriceLimit` (check with `lake env lean oracle/lean/PriceLimitCheck.lean`, paper proof in [price-law-lean.md](notes/price-law-lean.md)): **exists_priceLaw** says that it holds for some $c>0$, and **few_bins** states the three results below without hypothesis, with one $c$ for all densities, the one of `PriceLaw` (`few_bins_same` in [StatementAuditNew](lean/StatementAuditNew.lean)). The value of $c$ is not computed there. Simulations give about $0.84$. Let $f$ be not uniform and $Q=\int|f'|^{2/3}f^{-1/6}<\infty$. **few_limit**: $\lambda^5(G(\lambda)-G(\infty))\to\frac{5^5}{6^6}c^6Q^6$. **few_shape**: the density of the bins tends to $|f'|^{2/3}f^{-1/6}/Q$ in $L^1$. **needed_limit**: $\delta^{1/5}\ell(\delta)\to5\cdot6^{-6/5}(cQ)^{6/5}$ for the number $\ell(\delta)n^{1/3}$ of bins needed within $\delta n^{-2/3}$ of the oracle.

**The normal limit of the count** (`oracle/lean/CountClt`, check with `lake env lean oracle/lean/CountCltCheck.lean`, paper proof in [clt-lean.md](notes/clt-lean.md)). The class: $f>0$ on $[0,1]$, and $f$ or $-f$ has all difference quotients between $1/\Lambda$ and $\Lambda$ for some $\Lambda$, for example $f\in C^1$ with $f'\ne0$. $m$ is the least or the greatest number of occupied bins that occurs among histograms with loss arbitrarily close to $L_*$. **count_normal**: there are $0<c\le C$ with $cn\le\operatorname{Var}m\le Cn$ for all large $n$, and $(m-\mathbb Em)/\sqrt{\operatorname{Var}m}\Rightarrow N(0,1)$. **count_normal_cdf**: the same for the distribution function. **variance_upper**: $\operatorname{Var}m\le Cn$ for all $n$. **count_normal_kinked**: the same conclusions if $f>0$ is Lipschitz and every interval contains a part, of at least a fixed fraction of its length, on which $f$ has slope of one sign with size between $1/\Lambda$ and $\Lambda$. This covers finitely many steep pieces (**kinked_of_pieces**), for example a tent (**count_normal_tent**). **count_clt_normal**: there is one $v>0$ such that for every $f>0$ that is $C^1$ with $f'\ne0$ on each of finitely many closed pieces of $[0,1]$, $\operatorname{Var}m/n\to v$ and $(m-\mathbb Em)/\sqrt{vn}\Rightarrow N(0,1)$ (`count_clt`, `count_clt_pieces` for the variance alone, proof in [variance-limit-lean.md](notes/variance-limit-lean.md)). Lean does not compute $v$, simulations give between $0.35$ and $0.40$. **count_normal_bumpy**: $cn\le\operatorname{Var}m\le Cn$ and the normal limit of the standardized count for every $f>0$ on $[0,1]$ with two derivatives and $f''\ne0$ where $f'=0$ (`bumpy_of_deriv`), so with any number of smooth peaks, and more generally for Lipschitz $f>0$ with finitely many critical points where $|f'|$ has the size $|x-x_0|^\alpha$, $\alpha>0$, on both sides, if $f$ satisfies the condition of `count_normal_kinked` away from them ([proof](notes/clt-class-lean.md)). Example: $1-\frac12\cos2\pi x$ (`count_normal_cos`). **count_clt_smooth**: there is one $v>0$, the same number as above (`same_v` in [StatementAuditNew](lean/StatementAuditNew.lean)), such that $\operatorname{Var}m/n\to v$ and $(m-\mathbb Em)/\sqrt{vn}\Rightarrow N(0,1)$ for every $f>0$ on $[0,1]$ with two derivatives and $f''\ne0$ where $f'=0$. The main steps: **block_cut**: a block of length of order $n^{-1/3}$ has, with probability bounded below, a cut that is common to all optimal partitions. **window_clt**: the central limit theorem for a sum over windows, at fixed sample size. **wave_few**: a fast wave in the density of the data reduces the number of bins. **forced_knot**: if the sample has a certain shape near a point, every optimal partition has a knot there, for slopes in $[1,\Lambda]$. **ballot_low**, **ballot_high**: the probability that $k$ uniform points stay on one side of a line. **efron_stein**, **efron_stein_blocks**, **window_tv**, **defect_transfer**: variance bounds, and the passage from the Poisson model to a fixed sample size. **count_clt_analytic**: the same $v$ and the normal limit for every positive density that is analytic on a neighbourhood of $[0,1]$ and not uniform on $[0,1]$.

**Bins within a tolerance** (`oracle/lean/Tolerance`, check with `lake env lean oracle/lean/ToleranceCheck.lean`). Let $K$ be the least number of bins of a histogram with $L\le L_*+\delta n^{-2/3}$. **needed_sure**: for every density in $H^1[0,1]$ that is not uniform, $K/n^{1/3}\to l(\delta)$, where $l(\delta)$ is the unique solution of $G(l)=C\int(f|f'|)^{2/3}+\delta$ and $G$ is the limit in `budget_tendsto`. **needL_order**: $l(\delta)$ has order $Q^{6/5}\delta^{-1/5}$ for small $\delta$, with $Q=\int|f'|^{2/3}f^{-1/6}<\infty$. **needed_small**: for a tolerance $\tau_n>0$ with $\tau_nn^{2/3}\to0$, the least number of bins within $\tau_n$ of the oracle's loss is, with probability tending to one, at least $c\min\{(n/\tau_n)^{1/5},n^{2/3}\}$, and at least $cn^{2/3}$ if $\tau_n\le Mn^{-7/3}$. $c>0$ depends on $f$ and $M$ only. **needed_small_order**: if also $f>0$ on $[0,1]$, then for every $\delta>0$ there is $K=K(f,\delta)$ such that, with probability at least $1-\delta$ for all large $n$, this number lies between $c\min\{(n/\tau_n)^{1/5},n^{2/3}\}$ and $K\min\{(n/\tau_n)^{1/5},n^{2/3}\}$.

**Few knots** (`oracle/lean/FewKnots`, check with `lake env lean oracle/lean/FewKnotsCheck.lean`). **few_knots**: if $K_n\to\infty$ and $K_n/n^{1/3}\to0$, then $K_n^2$ times the least mean loss tends to $\frac1{12}(\int|f'|^{2/3})^3$, both for the best histogram of the sample with at most $K_n$ bins and for the best menu of $K_n$ cells that is fixed before the sample. **few_menu**: a menu with density $\rho\ge c>0$ has the limit $\frac1{12}\int f'^2/\rho^2$.

**$n^{1/3}$ is the exact threshold for the number of bins** (`oracle/lean/Threshold`, check with `lake env lean oracle/lean/ThresholdCheck.lean`, proof in [threshold.md](notes/threshold.md)). For every $f\in H^1[0,1]$ that is not uniform, with $L_K$ the least loss with at most $K$ bins: **threshold_iff**, $L_{K_n}/L_*\to1$ in probability if and only if $K_n/n^{1/3}\to\infty$. **bins_not_enough**: for every $\lambda$ there is $\eta>0$ such that every histogram with at most $\lambda n^{1/3}$ bins has loss at least $(1+\eta)L_*$, with probability tending to one. **bins_not_enough_sure** and **bins_not_enough_ae**: the same outside events of probability $C/n^2$, and almost surely for all large $n$. **bin_threshold** adds that histograms close enough to $L_*$ have at least $cn^{2/3}$ occupied bins.

**Long menus of allowed knots** (`oracle/lean/ScoreWeight`, check with `lake env lean oracle/lean/ScoreWeightCheck.lean`). A menu has about $\lambda n^{1/3}$ allowed knots with density $\rho$. *Hypothesis:* $\sqrt r(\varphi(r)-C)\to c>0$. It is proved in `oracle/lean/PhiFinite`, see the next paragraph. Then **score_lower**: for large $\lambda$ no $\rho$ has a smaller excess of the limiting risk over free knots than $(cJ^{3/2}-\varepsilon)\lambda^{-1/2}$, $J=\int f^{1/3}|f'|^{2/3}$. The limiting risk is the constant `placeRisk`. It is proved to be the limit of the risk for $\rho$ bounded below. For arbitrary menus only `menu_lower` is proved, with a constant that is not computed. **score_attains**: $\rho_s=f^{1/3}|f'|^{2/3}/J$ with a uniform share $\lambda^{-1/2}$ attains $cJ^{3/2}\lambda^{-1/2}$. **score_unique**: every other fixed $\rho$ is strictly worse. **score_order**: the same bounds with two constants from $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$, which is `mesh_excess_order` below.

**The limit law for fine meshes** (`oracle/lean/PhiFinite`, check with `lake env lean oracle/lean/PhiFiniteCheck.lean`, proof in [phi-law-finite.md](notes/phi-law-finite.md)). $\varphi(r)$ is the least cost per unit length with $r$ equally spaced allowed knots per unit, and $C$ the least cost with free knots. **phi_limit**, **lawC_pos**: $\sqrt r(\varphi(r)-C)$ converges as $r\to\infty$ over the real numbers, to a constant $c>0$ (`lawC`). **lawC_eq_zeta**: $c=2\gamma\beta$ with $\gamma=-\zeta(\frac12)/\sqrt{2\pi}$. $\beta$ (`kinkLim`) is the limit of the mean sum of the kinks of the optimal chain per unit length, with a small penalty on short bins that tends to zero last. **plain_cells**: without a penalty, $\beta$ is the limit of the mean variation per unit length of the mean slopes on cells of length $r$, first length, then mesh, then $r\to0$, for every nearly optimal chain. **plain_kinks_ge**: the kinks of the plain optimal chain sum to at least $\beta$ per unit length, up to $\varepsilon$. Equality is open. No numerical value is proved. So the results on long menus hold without hypotheses, all with this $c$: **menu_score_lower**, **menu_score_attains**, **menu_score_unique**, and **menu_sample_sharp**, by which the rule computed from the sample has the same constant $cJ^{3/2}$ as the best density of allowed knots for $f$. **local_law**: going from cells of length $2\delta$ to cells of length $\delta$ gains $2\gamma_2\sqrt\delta$ times the mean sum of the kinks per unit length, to first order, where the mean is also over windows with and without the odd points, and $\gamma_2=\frac1{\sqrt{2\pi}}\sum_{k\ge1}(-1)^{k+1}k^{-1/2}$. The kinks in `local_law` are those of the cheapest chain with a small penalty on short bins, and the penalty is chosen after the error.

**The excess of a mesh, and the price of a long menu** (`oracle/lean/MeshExcess`, check with `lake env lean oracle/lean/MeshExcessCheck.lean`). **mesh_excess_order**: there are $0<c_1\le c_2$ with $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for all real $r\ge1$. No values are given. **menu_order**: with the same constants (`menu_order_same` in [StatementAuditNew](lean/StatementAuditNew.lean)), for every $f\in H^1[0,1]$ that is not uniform and large $\lambda$, no density $\rho$ of about $\lambda n^{1/3}$ allowed knots has an excess of the limiting risk below $(c_1J^{3/2}-\varepsilon)\lambda^{-1/2}$, and the score weight with a uniform share $\lambda^{-1/2}$ has excess at most $(c_2J^{3/2}+\varepsilon)\lambda^{-1/2}$. The limits are $n\to\infty$ first, then $\lambda\to\infty$.

**No menu does better** (`oracle/lean/MenuLower`, check with `lake env lean oracle/lean/MenuLowerCheck.lean`). **menu_lower**: there is a universal $c>0$ such that for every $f\in H^1[0,1]$ and $\varepsilon>0$, for all large $\lambda$ and then all large $n$, every set of at most $\lambda n^{1/3}$ allowed knots that is fixed before the sample is seen, chosen with knowledge of $f$ and $n$ or not, has $n^{2/3}\,\mathbb EL\ge C\int(f|f'|)^{2/3}+(cJ^{3/2}-\varepsilon)\lambda^{-1/2}$.

**The exact loss with at most $\lambda n^{1/3}$ bins** (`oracle/lean/Budget`, check with `lake env lean oracle/lean/BudgetCheck.lean`, proof in [bin-budget.md](notes/bin-budget.md)). $P(s)$ is the least mean cost per unit length of the Gaussian model with a price $s$ per bin, $P(0)=C$. For every $f\in H^1[0,1]$ and $\lambda>0$: **budget_tendsto**, $n^{2/3}L_{\lfloor\lambda n^{1/3}\rfloor}\to G(\lambda)=\sup_{t\ge0}(\int(f|f'|)^{2/3}P(t/f)-\lambda t)$, in the mean and outside events of probability $C/n^2$. **priceP_order**: $P(s)-C$ has order $s^{5/6}$ for $s\le1$. **budget_order**: if $f$ is not uniform and $Q=\int|f'|^{2/3}f^{-1/6}<\infty$, then $G(\lambda)-C\int(f|f'|)^{2/3}$ lies between two universal multiples of $Q^6\lambda^{-5}$, the upper bound for all $\lambda$ and the lower one for large $\lambda$. **budget_slow**: if $Q=\infty$ it falls more slowly than $\lambda^{-5}$, and **exists_budgetQ_top** gives such a density. **budget_small**: $G(\lambda)=(\int|f'|^{2/3})^3/(12\lambda^2)$ up to a bounded nonnegative term. **bins_place**: near-optimal histograms with this budget have about $n^{1/3}\int_u^v(f'^2/f)^{1/3}P'(t/f)$ bins in $[u,v)$, where $t>0$ maximizes $G^*(t)-\lambda t$.

**Equal spacing** (`oracle/lean/EqualSpacing`, check with `lake env lean oracle/lean/EqualSpacingCheck.lean`, proof in [equal-spacing.md](notes/equal-spacing.md)). Let $W$ be seen at times with periodic gaps $g_i\ge0$ of mean $\bar g$, and let the number of steps be geometric. **equal_spacing**: the expected maximum over the times, averaged over the starting point in the period, is at most its value for equal gaps $\bar g$. **swept_le**: the same for the mean length of $\bigcup_k(B-W_{t_k})$, for every $B$ of finite measure. The limit for a long path, a loss of at least $\gamma\sqrt{\bar g}$, is proved on paper only.

The variance of the count for a general $f\in H^1[0,1]$, and the sharp limit of the count for densities on the line, are not proved in Lean.

## Targets and order

| Target | Statement to preserve | Milestone |
|---|---|---|
| A. Histogram algebra | Realized loss on each bin, exact split gain, finite-grid optimizer, ties and half-open boundaries | Verified for finite grids |
| B. Two Poisson lemmas | A measurable envelope with a uniform fourth moment, and a single event of positive probability forcing crossings for **all** small curves | Verified, including the fixed-sample transfers |
| C. Upper count | For the linear density, expected loss at most $K n^{-2/3}$ implies $\mathbb E m\le C(K)n^{2/3}$. Also bound $\mathbb E\sup_G m^+_{n,G}$ | Verified for every sample size |
| D. Lower count | For sufficiently large $n$, one event of probability tending to one works for all $G\ge Dn^2$, all grid minimizers and all unrestricted fits within $c n^{-3}$ | Verified, including the block frequency after conditioning |
| E. Consequences | Both grid extrema and both unrestricted limiting counts have order $n^{2/3}$ in expectation. The unrestricted optimum can fail to exist for two observations. | Verified |

The upper bound needs only the fourth moment. The audit proves all fixed moments, so a tail bound with explicit polynomial conversion is the most reusable intermediate result. The lower bound gives a sufficient mesh size. It supplies no necessity result at $G\asymp n^2$.

## What is already available

### Locally checked with Lean 4.37.1

The root [Lake file](../lakefile.toml) pins mathlib v4.37.1. The import probes used the existing local histogram objects and a matching cached mathlib build at commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The root itself has no local `.lake/packages` directory. The [probe](note/CountImports.lean) contains only `#check` and `#print axioms`. In a populated root use `lake env lean oracle/note/CountImports.lean` after building the existing targets.

- [Histogram.lean](../splines/lean/Histogram.lean) supplies `Phorograms.Histogram.loss_expand` and `centered`. The latter already separates the approximation term and squared mass discrepancy for an arbitrary real mass.
- [Irregular.lean](../splines/lean/Irregular.lean) supplies `Grid`, width and mass identities and a proof pattern for `Grid.line_loss`. That lemma bounds the loss for $2x$. We need equality for $1/2+x$. The axiom checks on `Grid.line_loss` and `Grid.exact_mise` reported only `propext`, `Classical.choice`, `Quot.sound`.
- [Poisson masses and integrals](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Probability/Distributions/Poisson/Basic.lean) include `ProbabilityTheory.poissonMeasure_real_singleton` and `hasSum_integral_poissonMeasure`. Also checked `ProbabilityTheory.HasIndepIncrements`, [`Stirling.le_factorial_stirling` and `Stirling.tendsto_stirlingSeq_sqrt_pi`](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/SpecialFunctions/Stirling.lean). The lower factorial bound alone only gives an upper mass bound. The proof in [Atoms](lean/Count/Atoms.lean) uses monotonicity of the Stirling sequence for the other direction.

**Boundary trap.** The local `hit` uses `Ioc`. The note uses `Ico` with 1 assigned to the final bin. A knot chosen at an observation changes membership under reversal. Use explicit left counts $N_<(x)$, right counts $N_{\le}(x)$ and their difference. State the pathwise sample theorem for distinct observations strictly inside $(0,1)$ and discharge this almost surely. The earlier `Sample` assumes pairwise independence. The new proof needs the full iid law. The deterministic-grid `exact_mise` does not apply after a grid is chosen from the data.

### Upstream candidates from the planning review

[univariateML at the inspected commit](https://github.com/JonasMoss/univariateML/tree/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean) pins Lean and mathlib 4.36.0. Its [vendor inventory and audits](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/Vendor/README.md) describe selected modules of PaperLib and TauCeti. The additional point-process and concentration modules below are outside that vendored set. Its axiom audit does not certify them.

| Source | Use and limitation |
|---|---|
| [PaperLib PoissonLimit in univariateML](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/PaperLib/Probability/FunctionalLimit/PoissonLimit.lean) | `stdPoissonProcess`, `hasLaw_sub_stdPoissonProcess`, `indepFun_stdPoissonProcess_increments` and a functional CLT. An alternative construction. The random-measure approach below also handles conditioning. |
| [TauCeti Poisson.Basic](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/TauCeti/Probability/Distributions/Poisson/Basic.lean) and [Asymptotics.Lattice](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/Asymptotics/Lattice/BinomialPoissonAtoms.lean) | Factorial moments, MGF, variance and `poisson_total_law` for iid sums. Useful for elementary bounds. A total count law alone does not give the conditional locations. |
| [Asymptotics.Chaining.EnergyPeeling](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/Asymptotics/Chaining/EnergyPeeling.lean) and [PaperLib Chaining](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/PaperLib/Probability/EmpiricalProcess/Chaining.lean) | Prior patterns for probability bounds on shells and subgaussian chaining. The required tube estimate has a variance controlled by the unknown tube mass, plus a linear jump term. It needs its own argument. |
| [PaperLib PointProcess.Conditioning](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Probability/PointProcess/Conditioning.lean) | `TauCeti.Probability.IsPoissonRandomMeasure.cond_map_restrict_eq_map_pi_dirac` gives the conditional law as a sum of iid Dirac masses. `ae_restrict_isSimple_of_nullSingletonClass` handles simplicity. The local proof instead conditions the explicit mixture on sample size. |
| [PaperLib Martingale.Concentration](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Probability/Martingale/Concentration.lean) | `MeasureTheory.Martingale.measureReal_exists_abs_ge_and_predictableQuadVariation_le` is the two-sided discrete Freedman bound. It requires a deterministic almost-sure increment bound. The direct Poisson proof above supersedes this proposed route. |
| [CenteredPoissonMaximal](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Probability/PointProcess/CenteredPoissonMaximal.lean) | `measureReal_exists_abs_sub_gt_le_two_mul_exp_bennettRate` gives a raw compensated-count maximum for a constant rate on a bounded interval. Can alternatively specialize the mesh proof to the constant test. It does not cover the selected curve. |
| [PaperLib Moments.Central](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Probability/Moments/Central.lean) | `ProbabilityTheory.moment_id_map_cast_poissonMeasure` gives raw moments by Stirling numbers, enough for the fourth moment calculation. |
| [PoissonIntegral.Process](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Probability/StochasticIntegration/PoissonIntegral/Process.lean) | Has an isometry for filtered Poisson integrals. The mesh construction also supplies it for our test functions and avoids a separate proof identifying an $L^2$ representative with a pathwise sum. |

### Dependency decision

The current proofs use mathlib alone. The [PaperLib pin](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/lakefile.toml) uses Lean/mathlib 4.37.0 with [TauCeti v4.37.0](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8). Two leaf modules, `PaperLib.Probability.PointProcess.PointConfiguration.Basic` and `TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated`, compiled from source against the 4.37.1 cache. The full upstream conditioning and moment modules were not imported. The explicit mixture and characteristic function proof cover the required transfer with the pinned mathlib.

## Other results from the note

Keep these as separate targets. They do not block the exponent proof.

1. **Pilot transfer.** In a metric space, prove the pointwise bound $d(\hat H,f)\le d(H^*,f)+2d(g,f)$ on a common samplewise feasible set. Add measurability by finite selection and the $L^2$ triangle inequality. The earlier convex projection theorem has different hypotheses. A KDE bias and variance theorem is another target. It must not assume that R's bandwidth selector satisfies the deterministic bandwidth proof.
2. **Regular oracle.** Use the same conditioning and finite-grid machinery for the Poisson lower tail, then prove the approximation of the width-origin continuum and the small-width merging argument. Keep the fixed-grid MISE identity separate from the sample-dependent minimum.
3. **Irregular sharp constant.** Formalize the deterministic loss decomposition, Brownian block functionals, free/pinned comparisons, subadditivity, and the approximation by merging short pieces first. Then tackle the local empirical-process limit, coupling, uniform integrability and the whole-line extension. [SkorokhodRepresentation](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/PaperLib/Probability/FunctionalLimit/SkorokhodRepresentation.lean) requires a Polish Borel space. The [Donsker module](https://github.com/JonasMoss/univariateML/blob/5c23c7786120a5ebeb3dfcf8ce711a9a13e56669/dev/lean/PaperLib/Probability/FunctionalLimit/Donsker.lean) concerns random walks. The conditional empirical bridge and the topology of the local optimization still need proofs.
4. **Divergence at the sharp constant.** The [compact-count note](note/compact-count.pdf) uses a simultaneous Brownian path property, the chord argument and a random-window limit. It is distinct from the sharp count for the linear model. [Dvoretzky, Erdős and Kakutani, Theorem 2](https://www.renyi.hu/~p_erdos/1961-08.pdf#page=14) is a separate dependency to locate or prove. The exact-count theorem does not imply this statement at an $o(n^{-2/3})$ tolerance.

## Review criteria

A false endpoint convention, replacing the simultaneous event by one event per curve, conditioning an unbounded family with no common comparator, or equating a fixed-sample infimum with an attained optimum would each change the claim. Include small regression examples for these distinctions. Check all newly used upstream declarations independently, scan completed files for placeholders and extra axioms, and inspect the final types as well as the axiom reports.
