# Pseudo-regular histograms in Lean

## Stage 0 status

The [library](../PseudoRegular.lean) builds. The [check file](../PseudoRegularCheck.lean) tests three small partitions, checks the expanded Stage H statement without hypotheses and audits 1,842 declarations including the follow-up on fixed regions. Only `propext`, `Classical.choice` and `Quot.sound` occur.

* [Defs](Defs.lean) and [Chains](Chains.lean) count starts using the unique possible equal-width predecessor. They give the one-run characterization, exact join accounting, split and multi-cut bounds and weak duality.
* [Regions](Regions.lean), [Interpolation](Interpolation.lean) and [Rounding](Rounding.lean) walk in both directions from a linked knot. They interpolate between rounded run ends. This avoids sorting the finite set and preserves equal adjacent widths.
* [Rational](Rational.lean) and [Measurable](Measurable.lean) prove the first deliverable. The countable family is the image of finite rational pairs, avoiding a dependency on Threshold. The sample size may even be zero. The half-open membership convention matches the existing Lean API. The priced version uses strict sublevels for all nonnegative prices.

## Stage A status

The deterministic theorems are proved for every `H1Density`, including densities with zeros.

* [Subdivision](Subdivision.lean) and [Decompose](Decompose.lean) give `run_budget_iff`. The pieces carry arbitrary positive integer subdivision counts. Adjacent equal-width pieces can merge. Conversely the maximal decomposition realizes the exact run count.
* [Regional](Regional.lean) proves the optimal rate, the factored excess and the greatest lower bound even for zero energy or mass. [Intensities](Intensities.lean) proves `fixedC_glb` over segmentations and positive regional rates together. Use `choose_rates` for the upper bound in B.
* [Constants](Constants.lean) defines `fixedC` and proves the lower bound on each interval. [Averages](Averages.lean) and [FineLimit](FineLimit.lean) prove that the regional sum tends to K J along **every** vanishing-mesh sequence. Differentiate the primitives of f and its squared derivative, then apply `SharpRisk.pratt` with the cost at intensity one as the varying integrable majorant. Its integral stays constant.
* [FixedLimit](FixedLimit.lean) squeezes the optimum against equal regions. `fixed_constants` gives the exact one-region constant, monotonicity for positive budgets and the limit. [TwoRegions](TwoRegions.lean) proves that two regions suffice for a strict gain unless cumulative energy is proportional to cumulative mass. In that case every positive budget gives the same value.

## Stage B status

**Proved without a sampling hypothesis.** For a fixed H¹ density, write $T=n^{1/3}$. Theorem [deterministic_uniform](Deterministic.lean) gives

$$
\sup_{k\ge1}\left|T^2\inf_{r(B)\le k}\mathbb E L_n(B)-C_k\right|\to0.
$$

This places the infimum **outside** the expectation. It also gives the one-sided expected bound `oracle_upper` when selection sees the data. No minimum width is imposed.

* [LocalBias](LocalBias.lean) and [UniformBias](UniformBias.lean) give a stronger form of the bias approximation. For all sufficiently fine partitions the sum of absolute errors after dividing each bin's bias by its own squared width is small. The proof differentiates at almost every point and uses Pratt's lemma with the local average of squared slope as majorant.
* [TileSums](TileSums.lean), [Surrogate](Surrogate.lean) and [Recovery](Recovery.lean) handle large widths by subdivision and round fixed regional intensities to integer counts. A finite list of caps suffices for simultaneous recovery by monotonicity and Stage A. [Expected](Expected.lean) proves the exact variance correction and bounds it uniformly by a density-dependent constant divided by T.
* [Pooling](Pooling.lean), [Clipping](Clipping.lean) and [SamplingTest](SamplingTest.lean) give the pathwise comparison. At cutoff a, pool the narrow bins in groups of $\lceil a/(Th)\rceil$. Drop an incomplete group at the end of each run. The lost population term is bounded by $\|f\|_\infty k/T$. The extra bias is bounded by $a^2\int(f')^2/3$ up to an arbitrarily small residual.

**Data-dependent oracle proved.** [StageB](StageB.lean) gives `subcritical_oracle`. For every H¹ density, any eventually positive cap $k_n=o(n^{1/3})$ and any coupling with iid marginals at each n,
$$
 n^{2/3}\inf_{r(B)\le k_n} L_n(B)-C_{k_n}\longrightarrow 0
 \quad\text{almost surely and in }L^1.
$$
There is no minimum bin width. The cap can oscillate. The theorem `subcritical_iid` gives the nested sample version. The corollary `fixed_cap_oracle` gives $C_k$ at fixed k. For every diverging subcritical sequence, `growing_cap_oracle` gives $K\int_0^1(f|f'|)^{2/3}$ with K equal to `regularK`.

[Subcritical](Subcritical.lean) gives the pathwise implication. [OracleLimit](OracleLimit.lean) obtains L¹ using only domination of the negative part and the unconditional mean bound. [SamplingTails](SamplingTails.lean) uses Borel–Cantelli with outer probabilities. The theorem `summableTests` discharges its sampling hypothesis.

### Probability proof

For each fixed $a=\varepsilon=1/(j+1)$ the exceptional probability must be summable. The test ranges over disjoint regular prefixes of at most K regions, allowing gaps. It compares the sum of scaled squared empirical mass errors to $\sum_I p(I)/(T|I|)$ for widths at least $a/T$.

1. **Cover proved.** Choose $D=\lceil cT\rceil$ for a sufficiently large fixed c depending on a and ε. [RunNet](RunNet.lean) rounds the two prefix endpoints down and interpolates the interior knots. All knot errors are below $1/D$, even if a prefix is long. [NetCover](NetCover.lean) preserves order and separates nonempty codes. [NetCount](NetCount.lean) encodes each prefix by grid indices l, r and a marker l+m for m bins. The three coordinate sets recover the triples, giving at most $\binom{D+1}{s}^3$ possibilities for s nonempty prefixes. [Entropy](Entropy.lean) bounds their sum over $s\le K$ by $\exp(\eta T)$ eventually for every fixed η > 0.
2. **Union and conditioning proved.** [NetProbability](NetProbability.lean) defines `codeFailure` as the image under `draw n` of all failing placements with one rounded configuration. The event lies entirely in the size-n stratum. It can be bounded by a larger event on unrestricted Poisson batches. `condition_outer` uses a measurable hull and the Poisson atom at n, so arbitrary placement suprema require no measurability assumption. Under `CodeTails`, each configuration costs at most $A e^{-cT}$. Taking $\eta=c/2$ in the entropy bound leaves $O(\sqrt n e^{-cT/2})$ after conditioning. `summableTests_of_codeTails` proves the required summability.
3. **Single interval proved.** [PoissonSquare](PoissonSquare.lean) considers $Z=(N-np)^2/b$ with $b=n|I|$ and $p=P(I)$. Its Poisson mean is $np/b$. On the size-n stratum, `sampleGap_centered` identifies $T$ times the sampling gap exactly with $Z-EZ$. If $np\le Mb$, then $P(Z\ge4Mx)\le2e^{-x}$ for $0<x\le Mb$, even at $p=0$.
4. **Fixed configurations proved.** [ClipMoment](ClipMoment.lean) bounds the exponential moment after clipping $U=Z/(4M)$ at T. A quadratic remainder and the [fourth centered Poisson moment](../Count/Moments.lean) preserve the original mean for both signs. [SquareSum](SquareSum.lean) factors the tilted expectation and pays for any clipping by a union bound. [Disjoint](Disjoint.lean) gives `disjoint_square_exp` for at most $BT$ disjoint measurable sets when $np_i\le Mb_i$ and $T\le Mb_i$. [FixedFamily](FixedFamily.lean) specializes this to any disjoint family of intervals of widths at least $a/T$ in $[0,1]$, gaps allowed. For every fixed $a,\varepsilon>0$, eventually every such deterministic family satisfies
   $$
   P_n\left(\left|\sum_I \mathrm{sampleGap}(I)\right|\ge\varepsilon\right)
     \le A\sqrt n\exp(-cT).
   $$
   The constants are uniform in the family. This bound applies before choosing a family from the data.
5. **Endpoint estimates proved.** [Prefix](Prefix.lean) applies the Poisson maximal Bernstein inequality to a grid with unequal rates. Strict crossings at real endpoints persist on sufficiently fine grids. [Window](Window.lean) uses countably many grid counts to control all prefixes and prove independence on disjoint windows. [WindowSum](WindowSum.lean) gives `window_sum_exp`. For at most $BT$ disjoint windows of expected counts bounded by $v\ge T$, with bounded density on each window, the sum of squared centered prefix counts is below $16v(24B+2)T$ simultaneously for all prefix choices except on an event of probability at most $(1+4B)e^{-T/2}$. [Perturb](Perturb.lean) proves `bin_change`, controlling the change of a centered square by the two prefix errors, a mass term and the relative width error.
6. **Assembly proved.** [CodeGeometry](CodeGeometry.lean) indexes bins by run code and within-run index. [Placement](Placement.lean) turns the minimum width in the sampling test into a bound on their number and separation of each family of windows. [Calibration](Calibration.lean) chooses the relative tolerance first and then the mesh. It takes $b=aT^2$, $v=\rho b$ for a sufficiently small fixed $\rho>0$ and $D=\lceil T/s\rceil$ with s small enough that $n M/D\le v$. [Endpoint](Endpoint.lean) cuts windows off at 1. [Transfer](Transfer.lean) sums the perturbation estimate. [CodeControl](CodeControl.lean) proves `codeTails` by covering each failure with the fixed-family event or one of the two window events. Only the subsequent union over codes requires the subcritical hypothesis. See the [sampling note](../../../splines/notes/uniform-sampling.md).

### Critical-budget improvement

[PairSaving](PairSaving.lean) proves the finite-sample two-choice argument in [regular runs](../../notes/regular-runs.md). For pairs of adjacent equal bins with no shared bin, `realize_savings` makes all beneficial merges simultaneously. The gain in n times loss is the sum of the positive parts of noise energy minus signal energy, at a cost of at most two extra runs per pair. Theorem `expected_pair_bound` saves at least $|P|\delta$ in expectation in those units if each pair has signal energy at most D and noise energy at least $D+1$ with probability at least δ. No independence between decisions is needed.

**Proved.** For nonconstant H¹ densities, [Critical](Critical.lean) gives a constant $c_f>0$ such that for each fixed $\rho>0$, eventually every $k\ge\rho T$ satisfies
$$
 T^2\mathbb E\inf_{r(B)\le k} L_n(B)\le C_\infty-c_f\min(\rho,1).
$$
The sample-size threshold can depend on ρ. This is a lower bound on the saving. It does not give the exact critical limit or its sharp small-ρ asymptotic.

* [GoodRegions](GoodRegions.lean) uses the charges at half and twice the chosen intensity to find a fixed positive length of regions with density bounded below and intensity in a fixed compact subset of $(0,\infty)$. These bounds hold for arbitrarily close deterministic approximations.
* [CandidatePairs](CandidatePairs.lean) constructs disjoint pairs within those regions. [PairEnergy](PairEnergy.lean) bounds the total signal and removes the high-signal pairs before imposing the cap. [PairProbability](PairProbability.lean) obtains a uniform chance of saving at least one unit of n times loss from the difference of two clipped Haar moments.
* `oracle_gap_iff` characterizes when the scaled difference between the best fixed expected loss and the expected oracle loss tends to zero. For eventually positive caps this holds exactly when $k_n=o(T)$. The same threshold holds for convergence to the deterministic leading term in mean, in L¹ and almost surely, by `mean_tracking_iff`, `l1_tracking_iff` and `ae_tracking_iff`. See [regular runs](../../notes/regular-runs.md) for the proof.

Stages C–H remain targets.

## Stage C status

[StageC](StageC.lean) proves the Brownian limit for every nonnegative price, slope and noise coefficient. For $b>0$,

$$
  \lim_{H\to\infty} F_H(a,b,t)/H = (ab)^{2/3}U(t/b),
  \qquad U(t)=\inf_{H>0} F_H(1,1,t)/H.
$$

The limit is zero on either axis. The Lean model uses a standard Brownian path on the unit interval. Multiplying its increments by $\sqrt H$ and lengths by $H$ leaves the noise ratio unchanged.

* [RunGrid](RunGrid.lean) and [GridRuns](GridRuns.lean) price a block of equally spaced bins once. The optimum equals the cost with maximal runs. [RunPrice](RunPrice.lean) and [RunCeiling](RunCeiling.lean) prove continuity, monotonicity, concavity, $U(0)=C$ and $C\le U(t)\le\min(P(t),K)$.
* [RunScale](RunScale.lean), [RunLimit](RunLimit.lean), [RunBoundary](RunBoundary.lean) and [RunFine](RunFine.lean) prove the same limit on any grids with positive mesh tending to zero and total length tending to infinity. Repeating a near-optimal block gives the upper bound.
* [GridEmbed](GridEmbed.lean) and [GridRecover](GridRecover.lean) give both comparisons. [PathLimit](PathLimit.lean) approximates continuous-path competitors while preserving the equal subdivisions of each region. Every rational competitor is available on all sufficiently fine factorial grids.
* [PathLaw](PathLaw.lean), [PathValue](PathValue.lean) and [PathMean](PathMean.lean) identify the increment law and pass to expectations by domination by one bin. The resulting finite-horizon mean is subadditive at unit slope and noise even for incommensurable lengths (`pathMean_add`). The proof rounds both horizons onto a common mesh and sends the allowed stretch down to one.

## Stage D status

**Proved for every H¹ density.** Write $T=n^{1/3}$ and $J=\int(f|f'|)^{2/3}$. The sample oracle can use any finite partition with positive widths. [StageD](StageD.lean) gives the following limits in L¹ and hence also in mean.

* For fixed $t\ge0$, `priced_sample_l1` gives $T^{-1}\inf_P\{nL(P)+t r(P)\}\to A_f(t)=\int(f|f'|)^{2/3}U(t/f)$.
* For any integer caps with $k_n/T\to\rho\in(0,\infty)$, `critical_l1` gives $T^2\inf_{r(P)\le k_n} L(P)\to G_f(\rho)=\sup_{t\ge0}(A_f(t)-\rho t)$. The Lean names are `runG` for $A_f$ and `capG` for $G_f$. [RunRatio](RunRatio.lean) includes both floor conventions.
* When $k_n/T\to\infty$, [RunSuper](RunSuper.lean) gives $CJ$ in L¹, in mean and almost surely for nested iid samples. At finite positive ratios, the summable probability bound is one-sided (`critical_sure_upper`).

### How the sample comparison works

[RunAverage](RunAverage.lean) and [RunBlocks](RunBlocks.lean) identify the expected cost on each fixed mesh by a local CLT and integration. For the lower bound, [RunGreedy](RunGreedy.lean) starts at an interior knot, skips a short gap and follows a regular stretch to its end or the final interior knot. [RunStep](RunStep.lean) covers three cases. A short stretch and its gap become one bin. A long stretch with sufficiently wide cells keeps its count. A long stretch with fine cells uses [RunPool](RunPool.lean) to group consecutive original cells, controlling the loss by projection. A common factorial refinement realizes the new equal subdivisions exactly. [RunWalk](RunWalk.lean) charges at most six additional starts per block, including both ends.

[RunParams](RunParams.lean) chooses three successive scales using [RunOsc](RunOsc.lean). All three noise bounds are uniform in the selected partition. [RunBind](RunBind.lean) and [RunSum](RunSum.lean) give the pathwise comparison and [RunLower](RunLower.lean) passes to the mean. This discharges `RunLower` in [StageD](StageD.lean), including for unbounded counts inside runs.

For the cap upper bound, [RunDeriv](RunDeriv.lean) proves differentiability of the integrated price on the positive half-line. [RunTwoSide](RunTwoSide.lean) gives concentration on a common grid. [RunPolicy](RunPolicy.lean) records every paid transition before joining the blocks. [RunAttain](RunAttain.lean) estimates that count by finite differences at neighboring prices and uses a slightly smaller ratio for slack. Weak duality at one maximizing price gives the matching lower bound.

[RunEndpoints](RunEndpoints.lean) matches the subcritical theorem by a diagonal argument. [RunCurve](RunCurve.lean) proves $U(+\infty)=K$ and, for nonconstant densities, $G_f(\rho)\le KJ-c_f\min(\rho,1)$ for some $c_f>0$. The curve is convex, continuous and nonincreasing on positive ratios, with endpoints $KJ$ and $CJ$. These endpoint values leave the sharp rates in G and H open.

## Stage E status

**Proved.** [StageE](StageE.lean) gives `data_driven_runs`. One cross-validated dyadic spline, fitted to the full sample, serves every positive integer cap. The family of countable rules is chosen before the unknown density. Every fit uses empirical heights and has at most the requested number of runs.

* [RunFit](RunFit.lean) represents the feasible histograms in $L^2$. A fit within $n^{-3}$ of the best squared distance to the pilot pays at most an arbitrarily small multiple of the one-run oracle loss plus a multiple of the pilot error and tolerance.
* [RunExcess](RunExcess.lean) proves `Fits.uniform`. The expected supremum over all positive caps of the excess over the sample oracle is $o(n^{-2/3})$. The bound is pointwise in the density. `Fits.selected_rule` and `UniformFit.selected_risk` cover a measurable cap chosen on the same observations, compared with the oracle at that cap.
* [RunTransfer](RunTransfer.lean) and [StageE](StageE.lean) give the $L^1$ and mean statements for every deterministic regime. `attain_curve` states the critical theorem directly for every cap sequence with a positive finite ratio. No minimum width or sample split is assumed.

The countable minimization is an existence result. The finite block algorithm in [§5](../../notes/pseudo-regular.md) remains a separate proposal.

## Stage F status

**Order proved.** [RunFifth](RunFifth.lean) proves the two-sided order $G_f(\rho)-CJ\asymp Q^6/\rho^5$ for nonconstant densities with finite $Q$. The constants are universal, the onset may depend on $f$, and the upper bound holds at every positive ratio. For infinite $Q$, $\rho^5(G_f(\rho)-CJ)\to\infty$. The critical curve is strictly decreasing on the positive half-line.

**Counting disjoint exceptional groups.** [RareCount](RareCount.lean) proves `RareCount` uniformly over all Gaussian grids with length $H\ge1$. This closes the hypothesis of [SixMerge](SixMerge.lean) and gives $P(s)-As\le U(5s)$ for $0<s\le1$. The proof uses a power mesh in place of the logarithmic mesh in the draft.

* [RareResidual](RareResidual.lean) bounds the difference between each packet increment and the first when the group is exceptional. [RareRound](RareRound.lean) handles rounding both the start and the packet width, including the single-grid-step case.
* For $x=2^{-j}$, cover packet widths $x^{10}\le h\le1024x^{10}$. Use grid stride $L=\lceil x^{42}/\delta\rceil$ for both parameters. [RareSize](RareSize.lean) bounds the number of boxes by $2050 H x^{-74}$. At the rounded pair, [RareBall](RareBall.lean) conditions on the first of six independent increments. The other five must each lie in a window of normalized radius $O(x^{15})$. [RareMax](RareMax.lean) controls motion at the seven endpoints. [RareBox](RareBox.lean) combines these into probability $O(x^{75})$ per box.
* [RareCharge](RareCharge.lean) and [RareScale](RareScale.lean) count each occupied box once at the grid point just after its start window. This point lies strictly after the start and no later than the end of every represented group. Thus one cumulative count works for all disjoint selections on the same path. The expected charge is $O(Hx)$ per scale. Widths at least one are covered by the deterministic length term.

**Placement proved.** [StartDensity](StartDensity.lean) proves local differentiation and uniqueness of the intensity almost everywhere. [RunFifth](RunFifth.lean) gives a positive maximizer and total intensity $\rho$ at every positive finite ratio for nonconstant densities.

* [LocalSum](LocalSum.lean) assigns each block the lower of the prices it meets, charging each true start at most once. The six extra charges per block cover artificial starts. Each price can use its own grid resolution.
* [LocalAverage](LocalAverage.lean) passes to the integrated price using eventual stabilization away from the two interval boundaries. [LocalConcentrate](LocalConcentrate.lean) controls the mixed sum around its mean.
* [LocalPatch](LocalPatch.lean) and [LocalLower](LocalLower.lean) prove `LocalLower`. The deficit bound is simultaneous over all partitions, with arbitrarily small expected error for sufficiently large samples. On exceptional samples the absolute target value covers the whole deficit.
* [StageF](StageF.lean) gives `starts_uniform`. For any fixed interval and count tolerance there is a positive loss tolerance such that, with probability tending to one, every feasible partition within that tolerance of the limiting scaled loss has the prescribed count to the requested accuracy. The two perturbed prices are fixed before observing the sample.
* `placement_of_mean` and `placement_of_prob` give convergence of normalized counts in $L^1$ and probability. They allow general feasible rules with measurable interval counts. The mean theorem assumes eventual integrability of the loss. The probability theorem only needs vanishing upper tails above the limiting scaled loss. `attain_placement` gives one data-driven family attaining the risk and placement laws at every positive finite ratio.

## Stage G status

**Unconditional results.** [FiniteGap](FiniteGap.lean) proves $U(t)<K$ for every finite $t\ge0$. On the regular grid, merge disjoint adjacent pairs whenever the first Gaussian increment exceeds $2t+5$ and the second is negative. This pays for two additional starts and saves at least one. The expected gain grows linearly in the number of pairs, while the initial charge is fixed. [LogDual](LogDual.lean) deduces for every nonconstant density that every positive maximizing price diverges as $\rho\downarrow0$, and that $(KJ-G_f(\rho))/\rho\to\infty$. These results do not need a Gaussian maximum estimate.

[CountOverlap](CountOverlap.lean) computes the normalized sum of squared overlap lengths of the two regular grids on their common refinement. For $0<m\le k$ it equals
$$
 m-\frac{m^2-\gcd(m,k)^2}{3k}.
$$
The proof telescopes squared prefix lengths and sums the residues at the coarse boundaries. Dividing by $H$ gives $2v/3$ in the limit whenever both counts divided by $H$ tend to $v>0$ and $m<k$ eventually. [LogMenu](LogMenu.lean) gives an exact formula for the deterministic excess and bounds it by $3\sqrt H/(2v)$ throughout the one-sided count window.

**Exact asymptotics proved.** [StageG](StageG.lean) discharges the large-price hypothesis with both Gaussian bounds. [LogSlope](LogSlope.lean) defines `LargePrice` as $t(K-U(t))/\log t\to v/2$ with $v=6^{-1/3}$. It proves a secant estimate valid for any supporting slope. [LogDensity](LogDensity.lean) transfers the hypothesis to the integrated price. Monotonicity gives a common envelope using the single argument $t/M$ for a positive upper bound $M$ on the density. Zeros cause no extra assumption. [LogPlacement](LogPlacement.lean) handles the derivative under the integral along arbitrary sequences so a single null set suffices. With $B=\int fw>0$, [LogDual](LogDual.lean) then gives
$$
 t_\rho\sim\tfrac12\sqrt{vB\log(1/\rho)/\rho},\qquad
 KJ-G_f(\rho)\sim\sqrt{vB\rho\log(1/\rho)},\qquad
 m_\rho/\rho\to fw/B\text{ in }L^1.
$$
The price gap and run charge contribute equally at leading order. [SmallStarts](SmallStarts.lean) gives the iterated mean absolute error statement for rules satisfying Stage F placement with eventually integrable local count errors. The sample threshold may depend on the ratio and budget sequence.

**Count search proved.** [MenuMaximum](MenuMaximum.lean) proves `menu_maximum`, `count_search` and `price_saving_lower`. For every $y<v/2$,
$$
 y < \frac{t}{\log t}(K-U(t))
$$
eventually. [NormalMenu](NormalMenu.lean) supplies the independent lower benchmark. [MenuComparison](MenuComparison.lean) constructs $\lfloor H^{3/4}\rfloor$ consecutive counts starting at $\lceil vH\rceil$ on one factorial refinement. For any strictly increasing menu with maximum count bounded by $Q$, the finite comparison `menu_max_bound` uses the smallest count $q_0$ and independent normal scale $\sqrt{2q_0/3}$. Its $44\sqrt Q$ loss and the deterministic penalty are lower order. [LogSearch](LogSearch.lean) chooses $H=2t^2/(v\log t)$.

The [finite proof](../../notes/pseudo-menu.md) records the full argument. [MenuJoint](MenuJoint.lean) differentiates the expected smooth maximum. [MenuCoordinate](MenuCoordinate.lean) lifts scalar Gaussian integration by parts to individual coordinates. [MenuNormals](MenuNormals.lean) evaluates the independent term. [MenuFirst](MenuFirst.lean) and [MenuSecond](MenuSecond.lean) use one and two weights respectively on the shared grid. [MenuPair](MenuPair.lean) identifies the matrix trace with the overlap formula.

**Moving windows.** [WindowResidual](WindowResidual.lean) gives an exact decomposition on the finite grid using a centered triangular correction. With $s=wv\delta$ and $q$ bins the penalty is $G=q(s-1)^2(2+s)/2$. [WindowEnergy](WindowEnergy.lean) bounds the residual energy by $q(1/3+2(s-1)^2/3)$ when $s\le4/3$, including coarse meshes. [WindowShort](WindowShort.lean) handles bounded lengths via the row fourth moment, martingale cancellation and a dyadic maximal inequality. [WindowScan](WindowScan.lean) pays for all bands with a telescoping difference of reciprocal weights. The [finite-grid argument](../../notes/pseudo-window.md) records the estimates.

**Upper bound proved.** [QuadGaussian](QuadGaussian.lean) diagonalizes a centered Gaussian quadratic form, retains the sharp leading coefficient in the Chernoff bound and uses the smaller of the row and Hilbert-Schmidt bounds on the spectral radius. [PhaseDistance](PhaseDistance.lean) bounds the distance between two runs using their endpoint, length, phase and frequency. Counting the last atoms of a cycle from the right removes rounding loss. [PhaseChain](PhaseChain.lean) then controls all resolutions uniformly in the mesh. [FineBoxes](FineBoxes.lean) gives an alternative fixed-count endpoint cover.

1. [RoughScan](RoughScan.lean) proves `scan_moment`. A union bound over counts with a telescoping error budget and half the deterministic penalty gives a simultaneous eighth-moment envelope.
2. [PhaseSharp](PhaseSharp.lean) proves `near_scan`. The coarse cover needs at most $L^{3/4+\varepsilon}$ representatives on a band $[L,2L]$. The residual energy bound $(v/3+o(1))\ell$ gives the sharp constant. The comparison to the fine cover and the sum over finer levels cost arbitrarily little on the $\sqrt{L\log L}$ scale.

[StageG](StageG.lean) exports `window_excess`, `priceU_log_limit`, `small_budget_saving`, `Maximizes.small_budget_price`, `Maximizes.small_budget_placement` and `small_budget_starts`. The sample result requires the Stage F placement and integrability hypotheses and takes $n$ to infinity before $\rho$ decreases to zero.

## Stage H status

**Complete.** [StageH](StageH.lean) proves `stageH` with no hypotheses. The constants `cP` and `cU` are defined separately from the bin and run prices. Theorem `exists_runLaw` gives uniqueness. Writing $\gamma_r$ for `thinGamma true` and $\gamma_b$ for `thinGamma false`, the results are
$$
 \lim_{s\downarrow0}\frac{U(s)-C}{s^{5/6}}=c_U,\qquad
 \frac{c_U}{c_P}=\frac{\gamma_r}{\gamma_b},\qquad
 0<c_P/2<c_U<c_P.
$$
`price_excess_ratio` compares the prices at the same $s$. Theorem `brownian_ratio` gives the ratio of the two integrated costs for any standard Brownian motion in the limit of long horizons. `thinMean_integral_tendsto` gives the equivalent unit-interval formula.

**Unconditional bounds.** For a nonconstant density with finite Q, [RunLawBounds](RunLawBounds.lean) proves that the ratio of run to bin excess is eventually in $(a,1]$ for every $a<5^{-5}$. This uses the six-cell comparison and the proved bin law. The upper comparison of the two cap curves holds at every positive budget.

**Infinite Q.** [RunLawInfinite](RunLawInfinite.lean) combines a long chord with Fatou to show $\rho^6 T(\rho)\to\infty$ for every maximizing price selection. [StartEscape](StartEscape.lean) gives vanishing normalized mass on every set with finite q-integral and mass tending to one on $0<f<\delta$ for each fixed positive $\delta$. The right-derivative representative tends to zero almost everywhere. Integrating the difference $|m_\rho/\rho-g|-|m_\rho/\rho|$, dominated by $|g|$, gives the limit $1+\|g\|_1$ for the distance to any fixed integrable g. None of this assumes a price equivalent.

**Sharp finite-Q laws.** [RunLaw](RunLaw.lean) states the small-price law. [Gain](RunLawGain.lean), [dual](RunLawDual.lean), [slopes](RunLawSlope.lean) and [placement](RunLawPlace.lean) derive its consequences. [StageH](StageH.lean) proves the law and applies it in `stageH_large_budget`. For every nonconstant H¹ density with finite $Q$, the limiting curve satisfies
$$
 \rho^5(G_f(\rho)-CJ)\longrightarrow\frac{5^5}{6^6}(c_U Q)^6,\qquad
 \frac{G_f(\rho)-CJ}{G_f^{\rm bin}(\rho)-CJ}\longrightarrow
 (\gamma_r/\gamma_b)^6\in(1/64,1).
$$
For every maximizing price selection, $\rho^6 t_\rho\to(5c_U Q/6)^6$ and $m_\rho/\rho\to q/Q$ in L¹. The sample placement result is iterated, with sample size tending to infinity first.

**Thinning.** [RunPattern](RunPattern.lean) proves the pair and singleton identities under exclusion of four-term progressions, the half-charge improvements given simultaneous witnesses and local geometric estimates. [ThinningRate](ThinningRate.lean) derives convergence with a finite-block error from the tiling estimate and strict separation from positive integrated witness counts. These estimates now apply to the Brownian zero sets, as described below.

**Critical patterns.** [ZeroBoxes](ZeroBoxes.lean) localizes the four-time problem on the positive half-line to countably many rational parameter squares with separated projections. At zero only the two positive times are used. A target jointly absolutely continuous relative to field law times volume almost surely misses a null image. [CriticalVolume](CriticalVolume.lean) shows that an exact subdivision of expected volume forces null overlaps. [PositiveOverlap](PositiveOverlap.lean) proves equivalence of nondegenerate product Gaussian laws and volume, and positive overlap probability under an independent translation with a shift depending on both pieces. [CriticalBox](CriticalBox.lean) combines these arguments. Given the separated-window representation, `critical_patterns` excludes four-term progressions and gives the pair/singleton count on one event for every list.

**Brownian critical patterns proved.** [BrownianPatterns](BrownianPatterns.lean) supplies the unconditional statement for any Brownian motion at every fixed deterministic level. The exceptional set may depend on the level. [PreLaw](PreLaw.lean) and [DyadicPath](DyadicPath.lean) construct a continuous realization starting from the projective family, by fourth moments, Borel–Cantelli and a dyadic modification. Thus existence of a process is available inside Lean.

[BrownianGrid](BrownianGrid.lean) applies the subdivision argument directly to vectors of paths on separated windows. This retains the endpoint values needed in the random translation between corners. [BrownianSegments](BrownianSegments.lean) proves independence, [SegmentLaw](SegmentLaw.lean) scaling and [SegmentMoment](SegmentMoment.lean) the required integrability by Gaussian rotation and Fernique. [WindowStarts](WindowStarts.lean) proves absolute continuity from the external gaps. [WindowCorners](WindowCorners.lean) and [WindowOverlap](WindowOverlap.lean) use the middle gaps. [BrownianFour](BrownianFour.lean) instantiates both [grids](ProgressionGrid.lean). [FirstZero](FirstZero.lean) cuts at a rational time and applies [FuturePair](FuturePair.lean) at a past-measurable first hit. [LastZero](LastZero.lean) uses [ReverseWindow](ReverseWindow.lean) away from the deterministic initial endpoint.

**Robust chains.** [DisjointTrials](DisjointTrials.lean) extracts a coordinate-disjoint family of size at least $Y^2/D$ from $Y$ active tuples with $D$ ordered conflicts including self-conflicts. [TrialProbability](TrialProbability.lean) uses normalized counts $y=Y/(c\sqrt M)$ and $d=D/(\sqrt M(1+\log M)^m)$. Given $\mathbb E y\ge1$, $\mathbb E y^2,\mathbb E d\le K$ and measurability, `disjoint_probability` obtains at least $M^{1/3}$ disjoint trials with probability at least $1/(4K)$ for all large M. The proof integrates
$$
  4Ky\le y^2+d+K+4K^2\mathbf 1_{\{y\ge1/4,\ d\le4K^2\}}.
$$
**Almost sure persistence proved.** [SkeletonChance](SkeletonChance.lean) proves `brownian_persistence`. At a fixed level, one event of probability one handles every finite length and every configuration of distinct interior hits satisfying the midpoint equations. Given any tolerance, the configuration can be reproduced within that tolerance for every perturbation whose uniform norm and Lipschitz constant are sufficiently small. The allowed size can depend on the path, configuration and tolerance.

1. [ChainRows](ChainRows.lean) and [ChainSum](ChainSum.lean) use two injective coordinate systems sharing any chosen row to control the lattice sums. [ChainMoments](ChainMoments.lean) and [FinTrials](FinTrials.lean) supply the probabilistic inputs above for independent pinned bridges.
2. [ChainTrial](ChainTrial.lean) and [BridgeRobust](BridgeRobust.lean) apply the child construction to a finite net of shifts, iterate the bridge bound and pass to exact solutions by compactness. [SubBridgeCrop](SubBridgeCrop.lean) extends the bound to arbitrary bounded endpoints and interior crops.
3. [SkeletonChain](SkeletonChain.lean) supplies arbitrarily fine successful endpoint tests using two nested grids of spacing $4^{-j}$ shifted by zero or $1/3$. [SkeletonFilterHit](SkeletonFilterHit.lean) uses martingale convergence. Independence of the unrevealed bridges gives the lower bound on every observable part of a successful test. [SkeletonGlobal](SkeletonGlobal.lean) removes the countable rational windows.

[BrownianCrossing](BrownianCrossing.lean) proves sign changes near every hit including the initial point, and exclusion of a terminal hit. [ThinSet](ThinSet.lean) defines the compact-set objective by subtracting the infimal unpriced cube sum from the priced value.

**Continuity proved.** [ThinCut](ThinCut.lean) gives the two-sided cut error, with exact cancellation of the cross gap at zero price. [ThinStride](ThinStride.lean) allows a limiting run of width zero only when the entire interval lies in the compact set. [ThinDecompose](ThinDecompose.lean) converts a partition to successive runs, [ThinRecover](ThinRecover.lean) approximates the limiting runs by finite subdivisions and [ThinLower](ThinLower.lean) proves lower semicontinuity at positive prices and measurability. [ThinGap](ThinGap.lean) gives continuity of the unpriced gap term. [BrownianRepeat](BrownianRepeat.lean) excludes a singleton zero set via the law of the path after the first hit. [StripDecompose](StripDecompose.lean) groups consecutive pairs, [StripMove](StripMove.lean) moves the shared knots and connects groups with single bins. [ThinContinuity](ThinContinuity.lean) proves `brownian_stable` and `StableZeros.cost_limit` for uniformly small perturbations with vanishing Lipschitz constants. The lower bound alone uses only uniform convergence.

**The two Brownian rates exist and are strictly separated.** [ThinStrict](ThinStrict.lean) proves `thinRate_tendsto`, `thinGamma_error`, `thinGamma_strict` and `thinGamma_ratio`. For either charge the integrated unit-price cost divided by the horizon $D$ differs from its limit by at most $C/\sqrt D$ for $D\ge 1$. The law of Brownian increments gives the same constants for every realization. The Boolean argument is true for runs and false for bins.
$$
  0 < \gamma_b,\qquad \gamma_b/2 < \gamma_r < \gamma_b.
$$
[ThinTiling](ThinTiling.lean) combines visited-block costs with invariance under Lebesgue initial measure. Both strict comparisons use blocks of length 28 and window radius 0.001. [GuardHit](GuardHit.lean) and [FiveChance](FiveChance.lean) give positive measure to the prescribed patterns. [FiveForced](FiveForced.lean) and [FiveSaving](FiveSaving.lean) prove the simultaneous comparisons on a full list, with a margin of half a charge for each marked block. [FiveRate](FiveRate.lean) integrates the inequalities. Each limiting margin is bounded below by the corresponding positive test mass divided by 56.

**The gap formula.** [GapLower](GapLower.lean) shows that the open gaps inside the convex hull of a compact set are countable and the sum of $|g|^3/12$ over them is bounded by every unpriced knot cost. [GapCubes](GapCubes.lean) approximates the sum from above by finite knot lists. Thus the subtracted baseline is exactly the gap sum, including for empty and singleton sets. `thinRate_gapCubes` applies this identity to the Brownian formula with Lebesgue initial measure.

**Uniform transfer to selected curves.** [PathSandwich](PathSandwich.lean) compares both objectives on the contact set of a single interpolant. [MergeSlope](MergeSlope.lean) bounds the squared local Lipschitz constants for bin competitors where no adjacent merge saves cost. Only the upper estimate for runs needs this regularity. [AnalyticNull](AnalyticNull.lean) and [AnalyticEnvelope](AnalyticEnvelope.lean) give the measurability needed for extremal costs over perturbations. [ThinEnvelopeEstimate](ThinEnvelopeEstimate.lean) controls their means using stability for Lipschitz perturbations on the upper side and lower semicontinuity for uniform perturbations on the lower side.

[BlockApprox](BlockApprox.lean) and [BlockScore](BlockScore.lean) approximate a finite collection of bounded scores on a common grid. One error bound includes every rounded initial height and the tail. [ScoreConcentration](ScoreConcentration.lean) proves uniform control over the eligible curves even after the path is observed. [PathSure](PathSure.lean) uses an outer probability bound for all sufficiently large multiples of an integer selected for each tolerance. [PathCompare](PathCompare.lean) uses second moments on the exceptional events and [PathBestLimit](PathBestLimit.lean) supplies the unrestricted horizon limits.

**Cancellation on common blocks.** Fix a positive integer $q$. [ThinMean](ThinMean.lean) and [ContactParameters](ContactParameters.lean) allow simultaneous local horizons $N=n^2$ and $qN$. With physical block length $\tau$ the two prices are $\sigma^3$ and $(\sigma/q)^3$ where $\sigma=\tau/N$. [ContactEstimate](ContactEstimate.lean) and [NormalizedTransfer](NormalizedTransfer.lean) compare the two charges on the same curve. The statistic `startTime` is identical in both bounds, so it cancels. No estimate between grids at different time scales is required.

Write $a_j(s)=(F_j(s)-C)/s^{5/6}$ for $F_r=U$ and $F_b=P$. [StepReduce](StepReduce.lean) and [PriceStep](PriceStep.lean) give, for either ordering $(j,k)$ of the two charges, every $\epsilon>0$ and all sufficiently small $\sigma>0$,
$$
 a_j(\sigma^3)\le(\gamma_j/\gamma_k+q^{-5/2})a_k((\sigma/q)^3)+\epsilon .
$$
First take the price to zero at fixed $q$. The proved bin law bounds the upper and lower limits for the run price. Sending $q$ to infinity and $\epsilon$ to zero identifies the full limit. The original [ThinningComparison](ThinningComparison.lean) criterion follows from these price laws by [ContactLimit](ContactLimit.lean). It is not a hypothesis of `stageH`.

## Mandatory region boundaries

[FixedRegions](FixedRegions.lean) pools the empirical mass errors over the equal subdivisions of each deterministic region. The subdivision counts may be chosen from the sample. Theorems `fixed_region_noise` and `fixed_region_risk` give the pathwise and expected lower bounds. For equal regions, `equal_region_risk` gives $(k-C_f)/n$ for $k$ regions. Theorem `equal_region_limit` gives a lower bound of $\rho$ for any limiting scaled mean loss when $k/n^{1/3}\to\rho$. See [the comparison](../../notes/pseudo-boundaries.md) for the extension on paper using the placement theorem and the finite-grid experiment.

## First deliverable

For a continuous target, a nonempty sample and a positive integer cap, prove that the infimum of empirical-height integrated squared error over **real** partitions with at most that many runs equals the infimum over **rational** ones with the same cap. Deduce measurability for fixed targets and continuous measurable pilots. No minimum spacing, bin cap, or general position hypothesis. This is the first useful result even if the Brownian arguments change.

1. **Defs.lean**. Import `Count.FreeCounts` and `StepCounts.Bound`. Use the existing `Bins`, `FreePartition` and `histLoss`. Define `runStarts B` by filtering for intervals with no predecessor of equal length ending at their left endpoint. Define `runs B` by cardinality. Empty lists cost zero. Define `runLoss` and `runPricedLoss` as in [Budget/Defs](../Budget/Defs.lean), using runs in place of cardinality. Guard all uses of real infima against empty feasible sets.
2. **Chains.lean**. On an arbitrary subinterval prove the sorted chain description, uniqueness of neighbours, the adjacent-change formula, and the concatenation identity (subtract one exactly at an equal-width join of two nonempty chains). Deduce the cut bound for retaining only whole cells inside each of N blocks, with at most N−1 extra starts. Treat blocks with no retained interval. Record that inserting a knot costs at most three extra runs.
3. **Regions.lean**. Encode consecutive regions by increasing endpoints and positive integer subdivision counts. Prove flattening gives a partition with at most as many runs as regions and that maximal decomposition attains equality. Include one-run iff regular, bounds 1 ≤ runs ≤ card, and equivalence of the two constrained infima. Test adjoining equal regions, one-bin runs and empty sample cells.
4. **Rational.lean**. Approximate only the internal *region* boundaries from below. Every internal bin knot is an affine combination of adjacent boundaries. Unless there is just one region, every internal knot moves strictly left. Finiteness gives a common displacement preserving all sample memberships, including ties. One region is already rational. Keep 0 and 1 fixed. Lean uses [l,r) throughout, so document agreement with the draft's closed final endpoint almost surely for iid densities. Prove continuity of loss along this approximation with memberships fixed. Runs may merge. Deduce the capped and nonnegative-price comparisons.
5. **Measurable.lean**. Adapt [Budget/LimitMeas](../Budget/LimitMeas.lean) and [BudgetPilot/Rule](../BudgetPilot/Rule.lean) with `Threshold.pinRatBins`. Select a measurable near minimizer with positive tolerance. Export the first results in `PseudoRegular.lean`, with signatures and axiom checks in `PseudoRegularCheck.lean`.

## Subsequent milestones

| Stage | Target and proof obligations | Starting points |
|---|---|---|
| A. Deterministic constants (proved) | Prove the regional optimum, monotonicity, one-run constant and convergence of Cₖ to KJ. Handle flat and zero-mass regions by approximation. | [Regular runs](../../notes/regular-runs.md), [sampling note](../../../splines/notes/uniform-sampling.md) |
| B. Subcritical oracle (proved) | Prove the uniform sampling and bias bounds over arbitrary run endpoints, integer counts and tiny bins. Recover the scaled loss minus Cₖₙ tending to zero for kₙ=o(n⅓), in mean and almost surely for nested samples. Prove strict improvement at every positive critical ratio and the converse for arbitrary cap sequences. | Stage A and the first deliverable. Check the actual sampling lemma hypotheses before porting. |
| C. Gaussian price (proved) | Define U via finite Gaussian grids with transitions that buy equal subdivisions of a region. Prove equality to the run objective by maximal decomposition. Establish subadditivity, scaling, concavity, continuity, U(0)=C, U≤P and U≤K. Prove equality with the continuum definition using common denominators. | [Budget](../Budget.lean), `SharpRisk.modelCost`, [critical draft](../../notes/pseudo-regular.md) §§2–3 |
| D. Critical sample limit (proved) | Priced and capped L¹ limits, supercritical limit and both endpoint values. | [StageD](StageD.lean), [RunCurve](RunCurve.lean) |
| E. Attainment (proved) | Uniform expected excess over all positive caps and transfer to every deterministic regime. | [StageE](StageE.lean), [spline pilot](../GeneralPilot/Spline.lean) |
| F. Order and placement (proved) | Prove the six-cell comparison and deduce fifth-power order for finite Q and slower convergence for infinite Q. Use the differentiability proved in Stage D to count starts by localized price perturbations. Recover interval counts in probability and L¹ for near optimizers. | C for order, D for sample placement. [Placement draft](../../note/pseudo-placement.tex), `Budget.priceP_order`, `Budget.OrderPlace`, `Budget.LimitDeriv` |
| G. Small run budgets (proved) | Formalize projection overlap, moderate deviations for the correlated count search, matching uniform upper bound over movable regions, then the large-price equivalent and its dual. Derive normalized placement fw/B. | C + [small-budget draft](../../note/pseudo-small.tex), F for sample placement |
| H. Sharp large budgets (proved) | [StageH](StageH.lean) proves the Brownian ratio, both strict inequalities and the exact dual and placement laws. | C + [PriceLaw](../PriceLaw.lean), [PriceLimit](../PriceLimit.lean), [constant draft](../../note/pseudo-constant.tex) |

Stages 0 through H are complete.

## Audit before the long proofs

* **Rounding in D.** The verified proof uses three scales and pooling. Independent rounding of individual knots can destroy the run constraint.
* **Endpoint calculus.** State consequences for a generic concave price under explicit hypotheses. In [PriceLaw](../PriceLaw.lean) the functions refer to the bin model. Factor out or port the needed lemmas locally. For U(t)−C ∼ cᵤ t^(5/6), verify the exact excess coefficient 5⁵ cᵤ⁶ Q⁶/6⁶ and start density q/Q only for finite Q. For K−U(t) ∼ v log(t)/(2t), verify the saving √(v B ρ log(1/ρ)). Take n to infinity first. Joint limits need new estimates.
* **Scope of H.** The proof uses `PriceLimit.exists_priceLaw` for the bin constant and constructs a Brownian motion in Lean. The fixed-level probability-one statements allow exceptional sets to depend on the level. The transfer to selected curves uses separate uniform estimates. The [numerical estimate](../../notes/pseudo-ratio.md) is outside the proof.

## Verification

For each milestone run `lake build PseudoRegular` and `lake env lean oracle/lean/PseudoRegularCheck.lean` from the root. Include `#print axioms` for each exported result, check for only standard axioms and no placeholders, and record which statements still take hypotheses from later stages. Rebuild affected existing libraries if shared code changes.
