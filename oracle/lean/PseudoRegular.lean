module

public import PseudoRegular.Measurable
public import PseudoRegular.Chains
public import PseudoRegular.Decompose
public import PseudoRegular.TwoRegions
public import PseudoRegular.Entropy
public import PseudoRegular.NetProbability
public import PseudoRegular.PoissonSquare
public import PseudoRegular.FixedFamily
public import PseudoRegular.WindowSum
public import PseudoRegular.Perturb
public import PseudoRegular.StageB
public import PseudoRegular.FixedRegions
public import PseudoRegular.PairSaving
public import PseudoRegular.Critical
public import PseudoRegular.StageC
public import PseudoRegular.RunCurve
public import PseudoRegular.StageE
public import PseudoRegular.BudgetCases
public import PseudoRegular.StageF
public import PseudoRegular.SmallStarts
public import PseudoRegular.MenuError
public import PseudoRegular.MenuJoint
public import PseudoRegular.MenuMaximum
public import PseudoRegular.WindowNear
public import PseudoRegular.StageG
public import PseudoRegular.StageH
public import PseudoRegular.Exchange
public import PseudoRegular.ThinningRate
public import PseudoRegular.StartEscape
public import PseudoRegular.RunLawInfinite
public import PseudoRegular.RunLawBounds
public import PseudoRegular.RunPattern
public import PseudoRegular.CriticalBox
public import PseudoRegular.BrownianFour
public import PseudoRegular.FuturePair
public import PseudoRegular.ReverseWindow
public import PseudoRegular.BrownianPatterns
public import PseudoRegular.DyadicPath
public import PseudoRegular.BridgeWindowExterior
public import PseudoRegular.ChainSum
public import PseudoRegular.ChainTuples
public import PseudoRegular.ChainRobust
public import PseudoRegular.TrialEvents
public import PseudoRegular.BridgeRobust
public import PseudoRegular.GlobalChain
public import PseudoRegular.SkeletonChain
public import PseudoRegular.SkeletonChance
public import PseudoRegular.BridgePositive
public import PseudoRegular.BrownianOscillation
public import PseudoRegular.ThinSet
public import PseudoRegular.BrownianCrossing
public import PseudoRegular.ThinLower
public import PseudoRegular.ThinScale
public import PseudoRegular.ThinTile
public import PseudoRegular.BlockInitial
public import PseudoRegular.ThinContinuity
public import PseudoRegular.ThinStrict
public import PseudoRegular.MergeSlope
public import PseudoRegular.StepReduce
public import PseudoRegular.ScoreConcentration
public import PseudoRegular.ContactEstimate
public import PseudoRegular.ContactParameters
public import PseudoRegular.DisjointTrials
public import PseudoRegular.TrialProbability

/-! # Histogram partitions priced or capped by changes of width

`runLoss_eq_rational` reduces the real oracle to countably many rational
partitions with the same run cap. `exists_fit` gives a measurable near fit
to a jointly measurable pilot with continuous paths.

`run_budget_iff` characterizes the feasible partitions via regular subdivisions.
`fixed_constants` gives the deterministic one-region formula, monotonicity and
the limit K J. `fixedC_dichotomy` tests whether any improvement is possible.

`fixed_region_risk` bounds the cost of requiring a regular grid inside each
prescribed region, allowing the counts to depend on the sample. For equal
regions, `equal_region_limit` gives a lower bound of ρ at critical scale.

`deterministic_uniform` compares the best expected loss over fixed partitions with
the regional optimum uniformly over all positive budgets. `subcritical_oracle`
allows selection after observing the sample. For every eventually positive cap
K = o(n^(1/3)), the scaled loss tracks the same regional optimum almost surely
and in L¹. `fixed_cap_oracle` and `growing_cap_oracle` identify the limits.

For nonconstant densities, `critical_improvement` gives a positive saving for
every positive critical ratio. `oracle_gap_iff`, `l1_tracking_iff` and
`ae_tracking_iff` characterize the subcritical regime.

`priceU_eq_path` identifies the Gaussian grid price with the continuum
infimum. `brownian_run_limit` gives the long-horizon limit, including
zero slope and zero noise.

`priced_sample_l1` and `critical_l1` give the priced and capped limits
without a minimum width. `supercritical_l1` and `supercritical_ae` recover
the free oracle. `capG_saving`, `capG_tendsto_limitingC`, `capG_tendsto_atTop`
and `priceU_tendsto` describe the curve and its endpoints.

`data_driven_runs` uses one cross-validated spline pilot to attain every
positive run cap with vanishing scaled expected worst excess. `attain_curve`
gives the resulting critical limits and `UniformFit.selected_risk` allows
a measurable cap chosen on the same observations.

`rare_count` bounds exceptional groups simultaneously over all locations and
widths. `six_comparison` yields the two-sided fifth-power order `cap_order`
and the infinite-Q divergence `cap_slow`. For nonconstant densities the
critical curve is strictly decreasing. At every positive ratio `positive_max`
and `startDens_unique` identify the intensity and `starts_exhaust` gives
total saturation. `local_lower` and `starts_uniform` give interval placement
for every sufficiently good feasible partition on one high-probability
event per interval and tolerance. `placement_of_mean` and `placement_of_prob`
give both convergence modes. `attain_placement` applies to the spline family.

`priceU_strict`, `Maximizes.diverges`, `saving_per_run` and the exact
equal-grid overlap formula `countOverlap_eq` hold unconditionally.
The count search gives the lower bound and the moving-window
estimate gives the upper bound in `priceU_log_limit`. For nonconstant
densities `small_budget_saving`, `Maximizes.small_budget_price` and
`Maximizes.small_budget_placement` give the exact left endpoint laws.
`small_budget_starts` gives the iterated sample statement under placement
and integrability, taking the sample size to infinity first.

`stageH` proves the existence of the run constant cU, its strict bounds
cP/2 < cU < cP and the identity cU/cP = γᵣ/γᵦ for the Brownian rates.
`brownian_ratio` works with any standard Brownian motion. For nonconstant
densities with finite Q, `stageH_large_budget` gives the sharp fifth-power
excess, its ratio to the bin excess, maximizing prices and L¹ placement.
For infinite Q, `Maximizes.small_values` and `Maximizes.escape_distance` prove
concentration and failure of L¹ compactness without a price law.

`canonical_brownian` constructs a continuous realization. At every fixed
level, `brownian_patterns` rules out four-term arithmetic progressions
and triples through the first or last hit, almost surely. `bridgeWindow_joint`
gives the joint law of normalized bridges and exterior observations.
`chain_weight_bound` and `chain_conflict_bound` control midpoint lattice
sums. `bridge_robust` gives positive probability under bounded pinning.
`brownian_persistence` proves simultaneous persistence for all finite
interior chains at a fixed level. `brownian_crossing` gives oscillation
at every hit, including the initial point. `brownian_stable` and
`StableZeros.cost_limit` give continuity for small Lipschitz perturbations.
`thinRate_tendsto` and `thinGamma_strict` establish the universal Brownian
rates and their strict separation. `thinRate_gapCubes` gives the open-gap
formula. `normalized_step` compares the two charges on the same physical
blocks, using `score_uniform` for data-dependent curves. `priceStep_limit`
then transfers the bin law to the run law.

`BudgetCases` derives the limits for at most K bins and at most K runs from one
theorem on budgets, `Budget.budget_of_prices`.

`exchange_small` and `exchange_large` compare a limit on runs with a limit on nats. -/
