# What to put in Lean next

Each row is one Lean theorem, or a few that share a proof. A row has status **Paper** unless it says otherwise. No human has read this list.

**Sizes.** S: deterministic or short. M: a few weeks of human work with tools that exist. L: needs new probability machinery. XL: larger still. The sizes are guesses, not measurements.

**Count.** S: 12, M: 29, L: 30, XL: 5. 76 rows.

**Limits of this list.** There are six entries, not seven. The names in "Lean has" were found in the source; Lean was not built. "Nothing direct" means that searches found nothing, not that nothing exists. These proofs were judged from their headings and the entry text only: the counterexample in [critical-optimum](../notes/critical-optimum.md), [drop-cuts](../notes/drop-cuts.md), [least-squares-count](../notes/least-squares-count.md), [constant-c](../notes/constant-c.md), [one-sample-cic](../notes/one-sample-cic.md), the `knot-*` notes, and the random-candidate notes on [samples](../notes/random-candidates-samples.md), [monotone densities](../notes/random-candidates-monotone.md) and [bumps](../notes/random-candidates-bumps.md).

IDs starting with B, T, G, C, A and W stand for the entries. F, D and Z are the rows of THREADS.md.

**The rule.** Every claim in the entries should be in Lean in the end, except perhaps bounds that rest on large numerical searches. When a row is done, delete it here and put the declaration in the entry. When a row turns out to be wrong or much harder, say so here.

**Running now.** G4, F7 and B3 (least squares), and the last step of F2.

## Shared machinery

| Machinery | Unlocks | Start from |
|---|---|---|
| Trees grown by a greedy rule: a measurable Lean model with pruning | T1, T2, T3, T3b, T12, G1, G5 | [`truncate_tree`](HaarRisk/Truncate.lean) |
| Entropy bounds for tree menus, with noise in all boxes | T4, T5, T6, T7c | [`pruning_count`](HaarRisk/KnotTreeCount.lean), [`poisson_occTest`](HaarRisk/Occupancy.lean) |
| The noise at the ends of a bin, for CART | T2, T3, T10 | [`quiet_prob`](PhiFinite/Quiet.lean) |
| A Brownian local limit for several fitted cuts | B3, B4 | [`cube_root_correction`](HistogramAIC/Calibration.lean) |
| The loss curve at an exact number of bins | B5, B8, B13, B6 | [`support_interior`](HistogramAIC/Support.lean) |
| The constant C as a Brownian limit | C3, C4, C7, T9 | [`sharpC`](SharpRisk/Basic.lean) |
| Renewal for random cuts | G9, G10, T8, T9 | [`renewal_limit`](OneCut/Renewal.lean) |
| Scans at the Poisson scale, with clusters of short bins | B6, B9, B10 | [`exceptional_levels`](HistogramAIC/ClusterScale.lean) |

## Group 1: do these first

In this order. C2 is done together with C1 and counts as one item, so there are ten items.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B1 | [bin-number](../entries/bin-number.md) §3, Theorem 3 | One spline score picks the number of bins for every least width and every list of candidates. | [`Near.attain`](ClassRule/Basic.lean), [`class_sharp`](ClassRule/Basic.lean), [`risk`](LinearTime/Choice.lean), [`oracle_floor`](Threshold/Enough.lean) | Lists whose cuts depend on the sample; a measurable choice; the convention at a cut. | S | none |
| G4 | [greedy](../entries/greedy.md) §3, Theorem 3 | No finite set of cuts repairs greedy on a monotone density; factor two on a line; a counterexample at a peak. | [`scaled_binLoss`](Greedy/Affine.lean) (affine bins only) | The discrete ground state identity. All deterministic. | S | none |
| G3 | [greedy](../entries/greedy.md) §1 | Starting from equal bins is safe. | [`evenBins_loss_le`](FrequencyRule/Compare.lean), [`cbrtBins_loss`](FrequencyRule/Compare.lean) | Splitting only when the true loss falls, then expectations. | S | none |
| C1 | [oracle-loss](../entries/oracle-loss.md) §1 | The best partition fixed before the data has its own limit constant, hence the sample-size factor. | [`few_fixed`](FewKnots/Main.lean), [`equalCost`](Information/Deterministic.lean), [`deterministic_upper`](Information/Achieve.lean) | The matching limit over all fixed partitions with any number of bins, and the inversion in n. | M | none |
| C2 | [oracle-loss](../entries/oracle-loss.md) §1 | One third of the constant C is bias and two thirds is noise. | [`sharpC`](SharpRisk/Basic.lean), [`oracle_tendsto`](SharpRisk/Main.lean) | A scaling argument in the limit problem. | S | none |
| T4 | [fitted-trees](../entries/fitted-trees.md) §2, §3 (Theorem 4, second case); also [width-and-price](../entries/width-and-price.md) §5 | Finite menus and balanced trees with a high enough price have the usual rate, also when the allowed cuts depend on the sample. [Proposition 1](../notes/allowed-bins.md). | [`pruning_count`](HaarRisk/KnotTreeCount.lean), [`sum_leaves_le`](JumpRisk/Tree/Basic.lean), [`poisson_occTest`](HaarRisk/Occupancy.lean) | A count of partitions by code, exponential tails for the noise in all boxes, and the sum over prices. | M | none |
| T1 | [fitted-trees](../entries/fitted-trees.md) §1 (Theorem 1 upper parts, first row of Theorem 2), §2 (Theorem 3), §3 (Theorem 4, first case) | CART with a floor of order n^(-1/3), and trees with balanced counts, have the usual rate. | [`dkw`](Penalised/DKW.lean), [`h1_noise`](Penalised/Rate.lean), [`truncate_tree`](HaarRisk/Truncate.lean) | A Lean definition of the grown tree, a local moment bound for windows, and the rare bad event. | M | none |
| G1 | [greedy](../entries/greedy.md) §1, Theorem 1; also [fitted-trees](../entries/fitted-trees.md) §1 | Greedy splitting with the density known has the usual rate from one bin. | [`scaled_binLoss`](Greedy/Affine.lean) and [`Window32`](Greedy/Window32.lean) | Comparison with the noiseless cut, regular nodes and their grouping, bins at the tips. Start with a monotone density whose slope is bounded below. | M | none |
| F7 | [THREADS](../../THREADS.md) row F7 (not in an entry) | One shift of the dyadic grid cannot beat 0.686. [Note](../notes/translated-haar.md). | [`geometry_probability`](HaarRisk.lean), [`graph_info_eq_entropy`](Information/Graph.lean) | A net over the shifts and the passage between neighbouring shifts. Close to S. | M | none |
| G5 | [greedy](../entries/greedy.md) §4, Theorem 4, "if" | Several starts together reach the best constant. Now **Lean, conditional**. | [`sharp_with_one`](Greedy/Theorem.lean) under [`Known`](Greedy/Many.lean), [`Representation`](Greedy/Many.lean), [`Admissible`](Greedy/Bridge.lean) | Build the trees, the pool and the shortest path that meet the hypotheses. Lists without 1 also need moments at the sites. | M | none |
| T2 | [fitted-trees](../entries/fitted-trees.md) §1 (Theorem 1 part 3, "only if" in part 1, lower bound in Theorem 2), §4 (growth in M) | CART without a floor loses a factor of order (log log n)^(2/3), however it is pruned. | [`exists_classicalKMT`](HaarRisk/PaperKmt.lean), [`survival`](Penalised/Survival.lean), [`quiet_prob`](PhiFinite/Quiet.lean) | An upper bound for a Brownian peak that is quiet on one side, one large swing per dyadic scale, and the charging argument. [`survival`](Penalised/Survival.lean) bounds the wrong side. | L | T1 (tree model) |

## Group 2: next

Small ones first, then M. Many are independent and can be done in any order.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B2 | [bin-number](../entries/bin-number.md) §1 | The factor for a loss of power p follows by scaling. | [`factor_four`](HistogramAIC/Linear.lean) (p = 2) | Brownian scaling for other p. | S | none |
| B7 | [bin-number](../entries/bin-number.md) §2 | A least width of order n^(-2) where the perfect correction fails. | [`pair_regret`](HistogramAIC/SmallWidth.lean), [`pair_inputs`](HistogramAIC/SmallWidth.lean) | Two probability bounds: close pairs, and the scan. | S | none |
| A1 | [attainment](../entries/attainment.md) §1 | The ten-observation example. | Nothing direct | A finite calculation. | S | none |
| W2 | [width-and-price](../entries/width-and-price.md) §1 | The best constant over prices is at least K times the usual integral, with equality for 3x². | [`estimator_mise_limit`](Penalised/EdgeLimit.lean) | Scaling and one inequality. | S | none |
| W5 | [width-and-price](../entries/width-and-price.md) §2 | The jump at the critical price for a density with flat pieces. Now **Lean, conditional** on `Model`. | [`linear_jump`](Penalised/FastExample.lean) (one smooth piece, no hypotheses); [`build`](Penalised/FastAttainedModel.lean) | One concrete density with a flat piece. | S | none |
| T7a | [fitted-trees](../entries/fitted-trees.md) §3 | The critical price exists and lies between t₂ and t₄. | [`mean_subadditive`](Penalised/Mean.lean) | The definition and two comparisons. | S | none |
| G11a | [greedy](../entries/greedy.md) §5 | With M candidates greedy can stick on a flat middle half. [Proposition D](../notes/random-candidates-samples.md). | Nothing direct | A direct construction. | S | none |
| G2a | [greedy](../entries/greedy.md) §2, Theorem 2, first part | Greedy children have nearly equal shares, for a Hölder slope. | [`scaled_binLoss`](Greedy/Affine.lean) | A Taylor bound. | S | none |
| B3 | [bin-number](../entries/bin-number.md) §1, Theorem 1 | For a fixed number of bins the gap is four times the excess, for a general density and for likelihood. | [`linear_cic`](HistogramAIC/Linear.lean), [`factor_four`](HistogramAIC/Linear.lean), [`cube_root_correction`](HistogramAIC/Calibration.lean) | Several cuts at once, a general density, mixing for likelihood, and a positive constant. | M | none |
| B4 | [bin-number](../entries/bin-number.md) §2 | Near ties: the chance of the right choice and its share of the cost. | [`perfect_cic`](HistogramAIC/Selection.lean) | The joint limit of neighbouring numbers of bins. | M | B3 |
| C3 | [oracle-loss](../entries/oracle-loss.md) Why | The constant C is the Brownian limit. | [`sharpC`](SharpRisk/Basic.lean), [`brownian_deriv_signed`](Penalised/BrownianPeak.lean) | Coupling of the discrete and the continuous problem. Needed for every numerical bound. | M | none |
| T3b | [fitted-trees](../entries/fitted-trees.md) §1, Theorem 2 | The rows for very small least widths. | Nothing direct | Counts in very short bins. | M | T1 |
| T5 | [fitted-trees](../entries/fitted-trees.md) §3; also [width-and-price](../entries/width-and-price.md) §5 | Least squares fails when the least width is far below log n/n. [Proposition 2](../notes/allowed-bins.md). | Nothing direct | Poisson lower tails and disjoint boxes. | M | T4 |
| T7b | [fitted-trees](../entries/fitted-trees.md) §3, **Computer-assisted** | The critical price is above 4.25 and at most 4.45. | Nothing direct | A verified integer calculation. | M | T7a |
| G9 | [greedy](../entries/greedy.md) §5 | The limit constant for M random candidates in the Brownian model. | [`renewal_limit`](OneCut/Renewal.lean), [`nodeSum_limit`](OneCut/Renewal.lean) | A cut law with a density in place of a finite pattern. | M | none |
| T8 | [fitted-trees](../entries/fitted-trees.md) §3 | Stopping early is safe above 0.455; pruning by price is not below 3.69 (one random cut). | [`renewal_limit`](OneCut/Renewal.lean) | The Brownian tree with one random cut. | M | G9 |
| T12 | [fitted-trees](../entries/fitted-trees.md) §5 | CART cuts in the middle half are worse than 3.001 per block. The block theorem is in Lean; its representation and the passage to samples are not. | [`middle_half_blocks`](HaarRisk/CartBlocks.lean), [`versus_equal`](HaarRisk/CartEqual.lean) | Build the block coordinates it assumes; couple to the sample. | M | T1 |
| G2b | [greedy](../entries/greedy.md) §2, Theorem 2, second part | The error in the shares is cubic in the width for a C⁴ density. | Nothing direct | A longer Taylor expansion. | M | G2a |
| G11b | [greedy](../entries/greedy.md) §5 | One candidate can stick at a critical point. | Nothing direct | A chance bound for repeated bad cuts. | M | G11a |
| G12 | [greedy](../entries/greedy.md) §2, **Computer-assisted** | A midpoint rule near greedy has a genuine wave, at least 0.0035. | [`profile_gap`](Halving/Profile.lean) (a similar gap) | A small interval calculation. | M | none |
| W1 | [width-and-price](../entries/width-and-price.md) §1, Theorem 1 | The limit for fitting powers other than one. | [`estimator_mise_limit`](Penalised/EdgeLimit.lean) (power 1) | The same proof with other weights. | M | none |
| W2b | [width-and-price](../entries/width-and-price.md) §1 | The logarithmic order for some densities. | [`h1_mise_order`](Penalised/Order.lean) | A lower bound on the pieces with small slope. | M | W2 |
| W9 | [width-and-price](../entries/width-and-price.md) §3 | The stated price fails for f = 2x with least squares and least width n^(-1/2) (no independent AI review). | Nothing direct | Referee first, then the calculation. | M | none |
| B12 | [bin-number](../entries/bin-number.md) §4 | RMG is much larger than the perfect correction (not refereed). | [`cic_consistency`](HistogramAIC/LikelihoodCICConsistency.lean), [`perfect_equivalence`](HistogramAIC/LikelihoodSnap.lean) | Compare the two at the same width. | M | none |
| A2 | [attainment](../entries/attainment.md) §3 | Many different fits are sharp. [Proof](../notes/two-theorems.md). | [`PilotNear.attain`](GeneralPilot/Compact.lean) | A count of nearly best partitions. | M | none |
| A5 | [attainment](../entries/attainment.md) §6 | A pilot that averages trees. | [`fit_risk`](JumpRisk/Tree/Fit.lean), [`entropy_test`](Information/KL.lean) | A bound for averages with exponential weights. | M | none |
| F2 | [THREADS](../../THREADS.md) row F2 (not in an entry) | AIC for equal bins in expected likelihood loss. | [`exact_regret`](HistogramAIC/Regret.lean) | Empty bins and the mixing step. | M | none |

## Group 3: large, after the shared machinery

B9 and B10 wait for B6, which is in group 4.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B5 | [bin-number](../entries/bin-number.md) §1, §2 (Theorem 2, part 1); also [width-and-price](../entries/width-and-price.md) §4 | At least widths of order n^(-1/3) the perfect correction matches hindsight, through a curve in the number of bins. | [`support_interior`](HistogramAIC/Support.lean), [`repair_bracket`](HistogramAIC/ReserveBracket.lean), [`oracle_limit`](HistogramAIC/FullRange.lean) | An exact number of bins for samples, the packed end of the curve, and control over all numbers of bins. | L | none |
| B8 | [bin-number](../entries/bin-number.md) §3, Theorem 4 | Two halves pick the number of bins; equal bins may be added. | [`paired_mean`](HistogramAIC/Pairs.lean) | The limit of the paired score. | M | B5 |
| B13 | [bin-number](../entries/bin-number.md) §5, last bound **Computer-assisted** | At fixed relative width the largest number of bins gives equal bins, and hindsight avoids it for c up to 1/12. | [`count_bound`](HistogramAIC/CountRange.lean), [`fixed_bound`](HistogramAIC/CountRange.lean) | The curve near its end; an Airy estimate for the last bound. | L | B5 |
| T3 | [fitted-trees](../entries/fitted-trees.md) §1, Theorem 2 | The matching upper bound, with log log n. | Nothing direct | Sum the end losses over all scales. | L | T1, T2 |
| T6 | [fitted-trees](../entries/fitted-trees.md) §3 | Likelihood with a high price needs no floor. | [`poisson_occTest`](HaarRisk/Occupancy.lean) | Likelihood tails in very short bins. | L | T4 |
| T7c | [fitted-trees](../entries/fitted-trees.md) §3 | The usual rate above the critical price, failure below it. | [`mean_subadditive`](Penalised/Mean.lean) | Gaussian concentration and transfer to samples. | L | T4, T7a |
| T9 | [fitted-trees](../entries/fitted-trees.md) §4 | One limit constant for each M, strictly above the best partition. | [`converge`](Patterns/Renewal.lean) | Renewal for cuts that depend on the noise. | L | G9, C3 |
| T10 | [fitted-trees](../entries/fitted-trees.md) §4 | Cuts kept away from the ends lose of order √ε (reports not kept). | Nothing direct | Recover the written proof, then the end estimate. | L | T2 |
| T13 | [fitted-trees](../entries/fitted-trees.md) §5, **Computer-assisted** | CART in blocks costs at least 3.020 at any depth. | [`two_steps`](HaarRisk/CartTwo.lean), [`tubes`](HaarRisk/CartTwo.lean) | The expectation bounds, now inputs. | L | T12 |
| G6 | [greedy](../entries/greedy.md) §4, Theorem 4, "only if" | Without the right starts the constant is not reached. | [`common_generation_iff`](Greedy/Starts.lean) | A strict lower bound for one shared generation. | L | G5 |
| G7 | [greedy](../entries/greedy.md) §4 | The same for other densities, through local lines. | [`sharp_with_one`](Greedy/Theorem.lean) | Blocks and the change between them. | L | G5 |
| G10 | [greedy](../entries/greedy.md) §5, Theorem 5 | The constant for M candidates holds for samples. | [`exists_classicalKMT`](HaarRisk/PaperKmt.lean) | Coupling inside a random tree. | L | G9 |
| C4 | [oracle-loss](../entries/oracle-loss.md) §1 | 0.11826 < C < 0.32509. It would cut the bound on the sample-size factor from 6.45 to about 4.04 (my arithmetic). | [`sharpC_range`](StatementAudit.lean) (C < 5/6) | A cosine expansion, the law of a maximum with drift, and a Gaussian comparison. | L | C3 |
| C5 | [oracle-loss](../entries/oracle-loss.md) §3 | All menus share the sharp constant c. | [`menu_lower`](MenuLower/Main.lean) (some constant) | The sharp local problem. | L | none |
| C6 | [oracle-loss](../entries/oracle-loss.md) §3 | The orders in the menu size G. | [`peak_prob`](MeshExcess/LowerEvent.lean), [`phi_limit`](PhiFinite/LawFinal.lean) | Matching upper and lower bounds. | L | none |
| C7 | [oracle-loss](../entries/oracle-loss.md) §3 | 0.01005 < c < 1.1652. | [`lawC_eq_zeta`](PhiFinite/ConstZeta.lean) | Combine with bounds on C. | L | C4 |
| A3 | [attainment](../entries/attainment.md) §5 | Kernel pilots at jumps. | Nothing direct | The spread of cuts near a jump. | L | none |
| A4 | [attainment](../entries/attainment.md) §7 | Weak trends: the ratio tends to five. | Nothing direct | Two-point part is short; the Brownian bridge part is not. | L | none |
| B10 | [bin-number](../entries/bin-number.md) §4 | The perfect correction for likelihood at polynomial widths. | [`reduced_pilot_attains`](HistogramAIC/LikelihoodExchange.lean) | Scans over all short bins. | L | B6 |
| B11 | [bin-number](../entries/bin-number.md) §4, **Computer-assisted** | Full RMG at least width 1/n. | [`pair_scan`](HistogramAIC/LikelihoodScan.lean), [`reduced_pilot_attains`](HistogramAIC/LikelihoodExchange.lean) | 114 interval checks with gamma tails. | L | none |
| B9 | [bin-number](../entries/bin-number.md) §3 | A charge on the shortest bins, and a small validation set (the second not refereed). | [`exceptional_levels`](HistogramAIC/ClusterScale.lean) | The scan at the Poisson scale. | L | B6 |
| W3 | [width-and-price](../entries/width-and-price.md) §1 | The minimum over prices is attained; hindsight over width and price; derivative tests. | [`estimator_mise_limit`](Penalised/EdgeLimit.lean) | Continuity in the price and moving cuts. | L | W1 |
| W6 | [width-and-price](../entries/width-and-price.md) §2 | Total loss for q > 1 in the local model. | [`linear_jump`](Penalised/FastExample.lean) | Moments of the long bins. | L | none |
| W7 | [width-and-price](../entries/width-and-price.md) §3; also §6 | The loss below the jump; then the RMG price on the bad side. | [`price_jump`](Penalised/FastExample.lean) | A lower bound inside the window. | L | none |
| W10 | [width-and-price](../entries/width-and-price.md) §4 | The loss at the best number of bins, and dropping single cuts (the second not refereed). | [`positive_scan`](Penalised/FastScanCompact.lean) | The largest scan values, jointly. | L | none |

## Group 4: last

Very large, frozen, or of low value.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B6 | [bin-number](../entries/bin-number.md) §1, §2 (Theorem 2, part 2), §5 (Theorem 5) | The perfect correction below width n^(-1/3) and its threshold. L if stopped near 1/n. The last step is in Lean, **conditional** on uniform bounds on the scores. | [`exceptional_levels`](HistogramAIC/ClusterScale.lean), [`selected_mean`](HistogramAIC/Clusters.lean), [`localize`](HistogramAIC/SmallWidth.lean) | A sample scan at the Poisson scale, clusters of short bins, and all numbers of bins at once. | XL | B5 |
| T11 | [fitted-trees](../entries/fitted-trees.md) §3 | Leading constants with a phase. [Draft 1](../note/priced-trees.tex), [draft 2](../note/adaptive-trees.tex). | [`Renewal`](Patterns/Renewal.lean) | Limit laws for priced trees. | XL | T4, T9 |
| G8 | [greedy](../entries/greedy.md) §2 | The constant with a phase; averages converge. | [`scaled_binLoss`](Greedy/Affine.lean) | Rests on two drafts that must be settled first. | XL | G1 |
| W8 | [width-and-price](../entries/width-and-price.md) §3 | The shape of the loss, with a Bessel function. | [`positive_scan`](Penalised/FastScanCompact.lean) | A full limit law in the window. | XL | W7 |
| W4 | [width-and-price](../entries/width-and-price.md) §1 | Pooling jumps, a given number of bins, local tests, the four-lattice bound. | See the Lean list in the entry | Thread Z1, frozen. Low value. | L | W3 |
| F3 | [THREADS](../../THREADS.md) row F3 | The limit law of cuts and heights for a fixed number of bins. [Notes I to VI](../note/fixed-bin/README.md#where-to-resume). | [`cube_root_correction`](HistogramAIC/Calibration.lean); the degree-six example is in Lean | A limit theorem for the maximum of several cuts. Proofs not inspected. | L | B3 |
| D1 | [THREADS](../../THREADS.md) row D1 | Four theorems on [forests](../../forest/README.md). Undecided as a chapter. | Nothing direct for forests | Everything. Proofs not inspected; size is a guess from the statements. | L | none |
| Z3 | [THREADS](../../THREADS.md) row Z3 | Bin counts of a pilot and the oracle on finer grids. **Lean, conditional** on (J), no jump at price zero. | More than ten equivalent forms of (J) | (J) has no proof on paper either, so this is research. | XL | none |
| Z5 | [THREADS](../../THREADS.md) row Z5 | Largest and smallest counts on fine grids. [What remains](../notes/grid-subdivisions.md). | See the note | Proofs not inspected. | L | none |
| Z6 | [THREADS](../../THREADS.md) row Z6 | The rest of the regular-grid proofs, six items. | See the issue linked in THREADS | Proofs not inspected. | L | none |
| Z7 | [THREADS](../../THREADS.md) row Z7 | Infinite split menus, the pruning recursion, a fixed count with several splits. The other parts of Z7 are C5 and C6. [List](../notes/split-patterns.md). | [`Renewal`](Patterns/Renewal.lean) | Proofs not inspected. | M | none |
| Z8 | [THREADS](../../THREADS.md) row Z8 | The cost of computing the oracle for f = 2x exactly (not refereed). [Note](../notes/ramp-computation.md). | Nothing direct | Referee first. Proofs not inspected. | M | none |
| B14 | [bin-number](../entries/bin-number.md) side topic | The best-subset example (not refereed). | Nothing direct | Referee first. Low value. | M | none |

## Computer-assisted bounds

| Bound | Lean by a verified calculation? |
|---|---|
| Critical price at most 4.45 (T7b) | Yes, modest. Six convolution steps on about 1600 points, in integers. |
| Critical price above 4.25 (T7b) | Yes, but larger: 199 steps in integers. |
| Midpoint wave at least 0.0035 (G12) | Yes, modest. |
| C > 0.030004, from sliding windows | Yes, modest: 128 midpoints. Weaker than 0.11826, but easier. Needs C3. |
| Three-digit arithmetic in the paper bounds on C (C4) | Yes, modest. The probability is the hard part. |
| Blocks at least 3.020 (T13) | Perhaps. The integral of the maximum is modest; the two-dimensional sums are larger. |
| Exclusion up to c = 1/12 (B13) | Perhaps. Needs an Airy estimate in Lean. |
| Full RMG at width 1/n (B11) | Perhaps. 114 checks with gamma tails. |
| 0.172709 < C < 0.238192 | No. The margin is 1.5e-7 and it uses five meshes. |
| Sample-size factor 6.45 to 10.45; 0.034318 < c < 1.16475; K > 0.58871; price and width exclusions | No. They rest on the bounds for C or on similar searches. |
| Three bins against two on the lattice ([note](../notes/knot-noise.md)) | Not inspected. Probably no. |
| CART on one long interval, 1.059 and 2.10 | No. Large grids. |

Lean already checks finite sums this way, with `decide +kernel` in [Adaptive.lean](HaarRisk/Adaptive.lean) and [Angular.lean](HaarRisk/Angular.lean).

## Simulation only

These are numerical evidence and cannot be Lean theorems as they stand.

* [oracle-loss](../entries/oracle-loss.md): C near 0.220, its 95% interval, C < 0.237763 with a stated error; c near 0.153; the sample factor 7.3; the constants near 0.84 and 0.52.
* [width-and-price](../entries/width-and-price.md): K at least 0.83; the lower bound 0.853543 at (1.9, 0); the RMG and BIC table; local repairs.
* [bin-number](../entries/bin-number.md): The gap values and tables at n = 1000; the slow convergence of the perfect correction; rounding and several splits; near-tie values; 0.93 for equal bins against hindsight.
* [fitted-trees](../entries/fitted-trees.md): All CART tables at finite n; the global fit against CART at price 2; the tables in M. The value 1.15 for one random cut is a numerical solution.
* [greedy](../entries/greedy.md): The constant near 0.29; the bound 2.9e-5 on the first harmonic; numbers of bins; pooled starts; spline pilots; the tables in M.
* [attainment](../entries/attainment.md): The spline benchmark; averages of trees with jumps; the factor 1.6 to 2.0 for jumps of fixed size.
