# The statements of the survey

This folder restates the main theorems of the [entries](../../entries) in one vocabulary. Read it instead of
the libraries: each proof here is a few lines that call a library. Lean checks the proofs, but only a reader can
check that the statements say what we claim. No human has read this. AI agents have compared the statements with the
entries and the survey, see the [first](../../reviews/survey-statements.md) and the
[second review](../../reviews/survey-statements-2.md). The second says which statements nobody has compared again after they were changed.

**Start with the first half of [Basic.lean](Basic.lean).** It defines a density on $[0,1]$, the law of a sample,
partitions, histograms, the loss $\int(h-f)^2$, the oracle, the constant $C$ and
$J(f)=\int_0^1(f|f'|)^{2/3}$. The second half proves that these are the definitions of the libraries.

| File | Statements | Entry |
|---|---|---|
| [Oracle](Oracle.lean) | `oracle_loss`, `constant`, `fixed_constant`, `fixed_bins`, `more_observations`, `any_fine_edges`, `shares` | [oracle-loss](../../entries/oracle-loss.md) |
| [EqualFree](EqualFree.lean), words in [EqualParts](EqualParts.lean) | `theta_means`, `equal_free`, `equal_free_sharp`, `equal_free_unbounded`, `price_values` | [oracle-loss](../../entries/oracle-loss.md) |
| [Formula](Formula.lean) | `one_formula`, `weighted_loss` | [oracle-loss](../../entries/oracle-loss.md) |
| [Edges](Edges.lean), words in [Curves](Curves.lean) | `menu_curve`, `bin_curve`, `bins_needed`, `bins_limit`, `menu_limit`, `best_menu`, `best_density`, `bins_tail`, `menus_tail`, `curves`, `few_edges`, `menu_order` | [oracle-loss](../../entries/oracle-loss.md) |
| [Domains](Domains.lean) | `jumps`, `unbounded` | [oracle-loss](../../entries/oracle-loss.md), [attainment](../../entries/attainment.md) |
| [Rough](Rough.lean) | `rough` | [roughness](../../entries/roughness.md) |
| [Tame](Tame.lean) | `tame`, `poles` | [roughness](../../entries/roughness.md) |
| [ClassBound](ClassBound.lean) | `class_bound`, `pole_in_class` | [roughness](../../entries/roughness.md) |
| [Poles](Poles.lean) | `equal_poles` | [roughness](../../entries/roughness.md) |
| [PrunedTree](PrunedTree.lean) | `pruned_tree`, `risk_lintegral` | [roughness](../../entries/roughness.md) |
| [ClassRate](ClassRate.lean) | `pruned_rate`, `class_attained` | [roughness](../../entries/roughness.md) |
| [RoughRate](RoughRate.lean) | `rough_rate`, `rough_classes` | [roughness](../../entries/roughness.md) |
| [TameTree](TameTree.lean) | `every_density`, `tame_tree` | [roughness](../../entries/roughness.md) |
| [FlatPrice](FlatPrice.lean) | `flat_tree`, `flat_rate` | [roughness](../../entries/roughness.md) |
| [FlatTame](FlatTame.lean) | `flat_tame` | [roughness](../../entries/roughness.md) |
| [FlatRule](FlatRule.lean) | `flat_rule`, `unseen_le_M` | [roughness](../../entries/roughness.md) |
| [LogNeeded](LogNeeded.lean) | `log_needed` | [roughness](../../entries/roughness.md) |
| [RuleFails](RuleFails.lean) | `rule_fails`, `histogram_rule_fails` | [roughness](../../entries/roughness.md) |
| [PoleOrder](PoleOrder.lean) | `pole_order`, `FlatRule.pole_low` | [roughness](../../entries/roughness.md) |
| [RoughClassUpper](RoughClassUpper.lean) | `class_rate` | [roughness](../../entries/roughness.md) |
| [RoughClassLower](RoughClassLower.lean) | `class_lower` | [roughness](../../entries/roughness.md) |
| [RoughClassBest](RoughClassBest.lean) | `best_class` | [roughness](../../entries/roughness.md) |
| [RoughClassEqual](RoughClassEqual.lean) | `equal_class` | [roughness](../../entries/roughness.md) |
| [RoughClassRule](RoughClassRule.lean) | `border_rate`, `equal_class_two` | [roughness](../../entries/roughness.md) |
| [FlatClass](FlatClass.lean) | `flat_class`, `FlatBound.sharp_class` | [roughness](../../entries/roughness.md) |
| [NoLog](NoLog.lean), the rule in [Defs](../NoLog/Defs.lean) | `no_log`, `no_log_upper`, `no_log_terms` | [addresses](../../explore/addresses.md#5-an-upper-bound-for-every-density) |
| [NoLogHist](NoLogHist.lean) | `no_log_hist`, `SlowRule.rate` | [addresses](../../explore/addresses.md#5-an-upper-bound-for-every-density) |
| [FloorLog](FloorLog.lean) | `floor_log`, `FlatRule.floor_log` | [addresses](../../explore/addresses.md#6-both-floors-lose-a-logarithm-here) |
| [SampleTree](SampleTree.lean), definitions in [Defs](../SampleTree/Defs.lean) | `sample_tree`, `sample_tree_ball` | [sample and tree](../../explore/sample-and-tree.md) |
| [SampleTreeDensity](SampleTreeDensity.lean), definitions in [Defs](../SampleTree/Density/Defs.lean) | `sample_tree_density_lower`, `sample_tree_density_upper`, `sample_tree_density_height`, `sample_tree_density_ball` | [sample and tree for densities](../../explore/sample-and-tree-densities.md) |
| [PoleRough](PoleRough.lean) | `pole_infinite`, `pole_finite_iff` | [roughness](../../entries/roughness.md) |
| [SpikeDensity](SpikeDensity.lean) | `spiked_exponent` | [roughness](../../entries/roughness.md) |
| [LineEqual](LineEqual.lean) | `line_equal` | [survey](../../survey.md) |
| [SimpleRule](SimpleRule.lean) | `simple_rule` | [roughness](../../entries/roughness.md) |
| [BestRate](BestRate.lean) | `best_rate`, `best_rate_infinite`, `best_poles`, `every_choice` | [roughness](../../entries/roughness.md) |
| [Lists](Lists.lean) | `list_length` | [freedom](../../entries/freedom.md) |
| [EqualFractions](EqualFractions.lean) | `equal_cuts` | [freedom](../../entries/freedom.md) |
| [Attainment](Attainment.lean) | `use_twice`, `attain`, `spline_pilot`, `every_class`, `linear_time` | [attainment](../../entries/attainment.md) |
| [Monotone](Monotone.lean) | `closest_monotone`, `monotone_free`, `monotone_rule` | [oracle-loss](../../entries/oracle-loss.md), [attainment](../../entries/attainment.md) |
| [Shift](Shift.lean) | `same_choice`, `shifted_pilot` | [attainment](../../entries/attainment.md) |
| [OneRule](OneRule.lean) | `one_rule`, `no_uniform`, `bins_rule` | [attainment](../../entries/attainment.md) |
| [TwoSlopes](TwoSlopes.lean) | `factor_five` | [attainment](../../entries/attainment.md) |
| [TautString](TautString.lean) | `string_exists`, `string_shortest`, `shortest_iff`, `string_convex`, `string_minimizes`, `string_risk`, `string_constant`, `string_rule`, `string_fails`, `local_bound` | [taut-string](../../entries/taut-string.md) |
| [StringCount](StringCount.lean) | `string_bins` | [taut-string](../../entries/taut-string.md) |
| [BinNumber](BinNumber.lean), words in [Counts](Counts.lean) | `gap_four`, `gap_two`, `perfect_matches`, `held_out_matches`, `spline_matches`, `charged_matches`, `perfect_fails`, `hindsight_beaten` | [bin-number](../../entries/bin-number.md) |
| [ClosePairs](ClosePairs.lean) | `close_pairs` | [bin-number](../../entries/bin-number.md) |
| [FixedBins](FixedBins.lean) | `best_cuts`, `hindsight_gain` | [fixed-bins](../../entries/fixed-bins.md) |
| [NumberPrice](NumberPrice.lean) | `number_price` | [bin-number](../../entries/bin-number.md) |
| [WidthPrice](WidthPrice.lean), words in [Prices](Prices.lean) | `slope_loss`, `wide_fit`, `price_loss`, `price_floor` | [width-and-price](../../entries/width-and-price.md) |
| [Trees](Trees.lean) | `large_floor`, `small_floor`, `rate_iff`, `real_cuts`, `balanced_exists`, `balanced_counts` | [fitted-trees](../../entries/fitted-trees.md) |
| [TreePrices](TreePrices.lean) | `similar_neighbours`, `high_price`, `low_width` | [fitted-trees](../../entries/fitted-trees.md), [width-and-price](../../entries/width-and-price.md) |
| [Greedy](Greedy.lean) | `one_bin`, `safe_start`, `equal_shares`, `stuck` | [greedy](../../entries/greedy.md) |
| [GreedyStarts](GreedyStarts.lean) | `odd_parts`, `sample_rule` | [greedy](../../entries/greedy.md) |
| [EqualBins](EqualBins.lean), words in [EqualWords](EqualWords.lean) | `aic_cost`, `cross_cost` | [regular](../../entries/regular.md) |
| [SplineCount](SplineCount.lean) | `least_spline`, `spline_count` | [regular](../../entries/regular.md) |
| [Contents](Contents.lean) | `number_and_contents`, `few_suffice` | [best-partition](../../entries/best-partition.md) |
| [CountLimit](CountLimit.lean) | `normal_limit`, `no_variance_limit` | [best-partition](../../entries/best-partition.md) |
| [Tails](Tails.lean) | `heavy_tails` | [best-partition](../../entries/best-partition.md) |
| [FlatPieces](FlatPieces.lean) | `flat_best`, `birthdays`, `flat_numbers` | [best-partition](../../entries/best-partition.md) |
| [OneBest](OneBest.lean) | `one_best` | [best-partition](../../entries/best-partition.md) |
| [GridBins](GridBins.lean) | `grid_order` | [best-partition](../../entries/best-partition.md) |

Each topic has a file `...Check.lean` that applies most of the theorems to a concrete density, mostly $\frac12+x$, and
prints the axioms. They are the three standard ones. To run one:

    lake env lean oracle/lean/Survey/OracleCheck.lean

The files are separate because importing all libraries at once needs too much memory. No name is used twice in the
folder, so any two files that fit into memory can be imported together.

## What holds them together

* **Edges per natural length.** A natural length at $x$ is $(f/(nf'^2))^{1/3}$. Limits on the number of bins and lists
  of allowed edges give the loss $n^{-2/3}\int\theta f\,\psi(r)$, where $r$ is the number of edges per natural length.
  Only the curve $\psi$ depends on the kind of limit. See [Curves.lean](Curves.lean).
* **One comparison.** The histogram closest to a pilot loses at most twice the error of the pilot (`use_twice`). The
  bounds on rules in [Attainment.lean](Attainment.lean) rest on it.
* **One criterion.** Every rule for the number of bins minimizes some $S_k$ over $k$, and the rules differ in $S$ only.
* **One factor.** For small least widths the loss at the price $qL$ is a function of $q$ times one quantity
  (`price_loss`).

## Other names in the libraries

[Links.lean](Links.lean) proves the connections of the first three rows. The others are proved in the file named.

| Here | In the libraries |
|---|---|
| `Density` | the same: `H1Density`. Special cases: `FactorFour.Density` and `GrownTree.SmoothDensity` (one definition), `LipDensity`, `HolderDensity`, `Intrinsic.Dyadic.Density`, `RegularSecond.UnitH1`. More general: `BVDensity` |
| `samples` | `GeneralPilot.sampleLaw`. For $f=0$ outside $[0,1]$ also `FreeCuts.sampleLaw`, `RegularSecond.sampleLaw`, `TameBins.samples` |
| `loss` | `sqDist`, `FactorFour.loss`, `TautString.lossOf`. `FreeCuts.loss` leaves out $\int f^2$ |
| `loss f (hist X B)` | `histLoss` (Basic) |
| `best P` | `oracleLoss`, `knotLoss` and others, one for each class $P$ (Basic, Curves) |
| `IsPartition` | `FreePartition`, `PartitionOn`, `PartOn` (Basic) |
| `fewest`, `most` | `TameBins.least`, `TameBins.greatest`, whose histograms are lists of edges (CountLimit) |
| `aic`, `crossVal`, `klLoss`, `squareLoss` | `classical`, `lscv`, `kl`, `lossAt`, with bins closed on the right (EqualBins) |
| `histOf`, `average` | the step function in `stepLoss f B (mean f)` (FixedBins) |
| `FromTree` | `HaarRisk.Tree` with `fractionCuts` (EqualFractions) |
| `LeastSpline` | `linPilot (hatKernel J)`, on $[0,1]$ (SplineCount) |
| `lossOn`, `oracleOn`, `samplesOn` | `lineLoss`, `halfLoss`, `lineOracle`, `halfOracle`, `tailLaw`, `halfLaw` (Domains) |

## Not here

* `square_bound` (at most $2\sqrt n$ grid cells in `linear_time`). The [library statement](../LinearTime/Work.lean) is one line.
* The results of the library `StringLine` on the taut string, which are still being worked on.
* Random candidate cuts, the price at which one split pays, and the results on likelihood for the number of bins.
* The [statement audit](../StatementAudit.lean) stays where it is. It is the evidence for a
  [review](../../reviews/statement-audit.md) of older library theorems and uses their definitions.
