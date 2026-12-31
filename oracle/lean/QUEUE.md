# What to put in Lean next

Each row is one Lean theorem, or a few that share a proof. A row has status **Paper** unless it says otherwise. No human has read this list.

**Sizes.** S: deterministic or short. M: a few weeks of human work with tools that exist. L: needs new probability machinery. XL: larger still. The sizes are guesses, not measurements.

**Count at the start.** S: 12, M: 29, L: 30, XL: 5. 76 rows.

**Limits of this list.** There are six entries, not seven. The names in "Lean has" were found in the source; Lean was not built. "Nothing direct" means that searches found nothing, not that nothing exists. These proofs were judged from their headings and the entry text only: the counterexample in [critical-optimum](../notes/critical-optimum.md), [drop-cuts](../notes/drop-cuts.md), [least-squares-count](../notes/least-squares-count.md), [constant-c](../notes/constant-c.md), [one-sample-cic](../notes/one-sample-cic.md), the `knot-*` notes, and the random-candidate notes on [samples](../notes/random-candidates-samples.md), [monotone densities](../notes/random-candidates-monotone.md) and [bumps](../notes/random-candidates-bumps.md).

IDs starting with B, T, G, C, A, W and S stand for the entries. F, D and Z are the rows of THREADS.md.

**The rule.** Every claim in the entries should be in Lean in the end, except perhaps bounds that rest on large numerical searches. When a row is done, delete it here and put the declaration in the entry. When a row turns out to be wrong or much harder, say so here.

**Running now.** A5 and F3; T10 and B13; C6 and A3; C8. Done so far: B6 and B9 on part of the range, S1, A4, S2 for piecewise Lipschitz $f'$, W6, W7 for samples, C5, T7c, T2, T13 up to three numerical bounds, G6, most of G7, W3, W10, T7b, T12, T6, C4, most of A5, B8, B12, most of B13, T9, G12, case 1 of G10, W1b, W9, A2, G9, T8, G11b, G2b, T5, T3b, T3, W1, W2b, B5, C7, the lowest range of C6, B3, B4, G5, C3, B7, W5, T7a, G2a, G11a, T1, T4, C1, G1, G4, F2, F7, B1, G3, C2, B2, W2 and A1.

## Shared machinery

| Machinery | Unlocks | Start from |
|---|---|---|
| Trees grown by a greedy rule, with pruning (**built**) | T10 | [`Grown`](Greedy/Grown.lean) for finite trees, [`Greedy`](Greedy/RateTree.lean) for splitting with $f$ known |
| The noise at the ends of a bin, for CART (**built**) | T10 | [`no_floor_order`](Greedy/GrownMatch.lean) |
| A Brownian local limit for several fitted cuts | (**built**, [`factor_four_log`](FactorFour/LikeMain.lean)) F3 | [`cube_root_correction`](HistogramAIC/Calibration.lean) |
| The loss curve at an exact number of bins (**built** for differences of gaps; the limits of the scores and the loss are not) | B13, B6 | [`perfect_matches`](CountCurve/Main.lean), [`Profile.support`](CountCurve/CurveEnds.lean) |
| Renewal for random cuts (**built** for cuts independent of the noise) | G10 | [`random_cuts_constant`](RandomCuts/Main.lean) |
| Scans at the Poisson scale, with clusters of short bins | B6, B9, B10 | [`exceptional_levels`](HistogramAIC/ClusterScale.lean) |

## Group 1: do these first

The first list is done. New small rows go here.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| C8 | [oracle-loss](../entries/oracle-loss.md#where-the-edges-go), the lemma, and the convex duality after Theorem 3 | The least value of $\int\theta f\,r^{-p}$ and the density that attains it, for every $p>0$. $G(\lambda)$ as a minimum over the sharing of the bins. Also "Short menus" in section 3: equal $r$ is never the best menu. | The cases $p=\frac12$, $2$ and $5$ are inside [`menu_score_attains`](PhiFinite/LawFinal.lean), [`few_placements`](FewKnots/Main.lean) and [`few_bins`](PriceLimit/FewBins.lean) | Hölder's inequality with equality. Then see if the three cases get shorter. | S | none |

## Group 2: next

Small ones first, then M. Many are independent and can be done in any order.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| A5 | [attainment](../entries/attainment.md), Finite samples | The pilot with likelihood weights: a prior on constants and lines, power α, shifts. An average of trees with least squares weights is done. | [`average_pilot`](JumpRisk/AverageMain.lean), [`gibbs`](JumpRisk/Tree/Average.lean), [`approx`](JumpRisk/Tree/Smooth.lean) | All of the [note](../notes/practical-first-estimate.md)'s proof: Lemma 1 for a prior on densities, the good tree with lines above θ/2, the prior mass near it, and the cap. | L | none |

## Group 3: large, after the shared machinery

B9 needs the count curves of B6, which is in group 4, for its upper range.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B13 | [bin-number](../entries/bin-number.md) §5, last bound **Computer-assisted** | Lean has the claim for all c up to some positive c₀ without a value. Left, for f = 1/2 + x: hindsight avoids the largest number of bins for c up to 1/50, 1/25 and 1/12; the largest number is a strict local minimum of the limiting loss at every c. | [`hindsight_leaves`](CountCurve/Avoid.lean), [`few_bins`](CountCurve/FewBins.lean), [`top_loss`](CountCurve/TopLoss.lean), [`count_bound`](HistogramAIC/CountRange.lean), [`fixed_bound`](HistogramAIC/CountRange.lean) | For 1/50: replace the fourth moments in `few_bins` by the exponential tail bounds of [the note](../notes/count-optimism.md#an-explicit-range), then repeat the proof of `hindsight_leaves` with the constants of the note. For the local minimum: the curve near its end. For 1/12: an Airy estimate. | L | none |
| S2 | [taut-string](../entries/taut-string.md) §4, "The same for more densities" | Straight lines through averages of the string reach the constant C for piecewise monotone $f\in H^1$ with $f'\ne0$ almost everywhere. Done if $f'$ is also piecewise Lipschitz (finitely many pieces); peaks, dips, corners and zeros of $f$ are allowed. | [`lines_rule`](StringLines/Risk.lean), [`point_dom`](StringLines/Risk.lean) (the pilot is not much worse than the string at any point), [`block_near`](StringLines/Lines.lean); [`face_region`](StringLines/Mean.lean) (Lemma 1 of the [note](../notes/string-pilot-samples.md), constant density) | $f'$ only in $L^2$. The proof of `lines_rule` stops at `join_err`: it needs $k\gg(\log n)^3$ for `avg_err`, so a block is much longer than $n^{-1/3}$, and for $f'\in L^2$ the error of a line over a length $\Lambda$ is only $o(\Lambda)$, not $o(n^{-1/3})$. So $k$ must grow slowly, at a rate that depends on $f$. Follow the note with fixed $k$: bound the mean in `face_region`, go over to $f$ with a free factor instead of the $e^K$ of `run_rare`, then the vertices on each side of $x$. | L | none |
| T10 | [fitted-trees](../entries/fitted-trees.md) §4 | Cuts kept away from the ends lose of order √ε (reports not kept). | Nothing direct | Recover the written proof, then the end estimate. | L | none |
| T13 | [fitted-trees](../entries/fitted-trees.md) §5, **Lean, conditional** | CART in blocks costs at least 3.020 at any depth. Done from three numerical bounds, the hypothesis `Charges`. | [`any_depth`](DeepCut/Local.lean), [`local_blocks`](MiddleCut/Local.lean) and [`middle_half_sample`](MiddleCut/Sample.lean) for the step to samples | The three bounds: formula (1) of the [note](../notes/cart-two.md) and the sums. The sums are too large for the kernel, more than 10^10 evaluations, so a cheaper bound is needed first. Also the step to samples, from Brownian blocks to blocks of a sample, for two generations. | L | none |
| G7 | [greedy](../entries/greedy.md) §4 | For other densities, the numbers of blocks and starts are found from the sample, with each line fitted on its own block. Lean has the theorem with numbers that depend on $f$ and lines from wider cells. | [`local_lines_uniform`](Greedy/BlockTheorem.lean) (any lines, uniform in the numbers), [`fitted_uniform`](Greedy/BlockFitted.lean) | The [resolution test](../notes/greedy-general.md#choosing-a-resolution-without-knowing-the-smoothness): it picks one of at most two levels with high probability, and moments on the other levels. For a line fitted on its own block, `block_env` needs a drift bound near each place instead of on the whole block. Not started. | L | none |
| G10 | [greedy](../entries/greedy.md) §5, Theorem 5, cases 2 and 3 | The constant for M candidates holds for samples from one starting bin. Case 1 (many equal bins) is done. | [`random_cuts_uniform`](RandomCuts/Starting.lean), [`mean_converges`](RandomCuts/Limit.lean) | Case 2: compare with the cut nearest the zero of the gain while bins are long, then renewal along the branch of a random point ([proof](../notes/random-candidates-monotone.md)). [`last_limit`](RandomCuts/Point.lean) gives the limit once bins have width of order $n^{-1/3}$. Case 3 needs case 2 and the critical points. | XL | none |
| C6 | [oracle-loss](../entries/oracle-loss.md) §3 | The orders in the menu size G, for G much larger than n^(1/3). | [`excess_order`](MenuLower/Order.lean) for G = λn^(1/3) with λ fixed, [`peak_prob`](MeshExcess/LowerEvent.lean) | Bounds uniform in G, on the sample itself. Not started. First [Theorem 2](../notes/many-knots-rate.md#5-the-lower-bound) for G ≤ n: redraw the points in a block given their number, then the geometry of [`gain`](MeshExcess/LowerGain.lean). Then [Theorem 1](../notes/many-knots-rate.md#3-rounding), then G ≥ n ([below](../notes/grid-excess-lower.md), [above](../notes/grid-excess-upper.md)). | L | none |
| A3 | [attainment](../entries/attainment.md) §5 | Kernel pilots at jumps. | Nothing direct | The spread of cuts near a jump. | L | none |
| B10 | [bin-number](../entries/bin-number.md) §4 | The perfect correction for likelihood at polynomial widths. Nothing in Lean yet for real cuts at these widths. The [steps](../notes/likelihood-count.md#steps-for-a-lean-proof) are listed; start with steps 1 to 3. | [`reduced_pilot_attains`](HistogramAIC/LikelihoodExchange.lean) | Scans over all short bins, and a bound on empty gaps after selection. The least-squares proof of B6 does not carry over. | XL | none |
| B11 | [bin-number](../entries/bin-number.md) §4, **Computer-assisted** | Full RMG at least width 1/n. | [`pair_scan`](HistogramAIC/LikelihoodScan.lean), [`reduced_pilot_attains`](HistogramAIC/LikelihoodExchange.lean) | 114 interval checks with gamma tails. | L | none |
| B9 | [bin-number](../entries/bin-number.md) §3 | A small validation set, for n²w > n^(1/8). AI-refereed, no error found. **Done:** the charge on the shortest bins, for n²w ≤ n^(1/8), with no validation set. | [`charge_matches`](ShortBins/ChargeMain.lean), [`upper` and `lower`](ShortBins/Main.lean), [`all_scores`](ShortBins/Joint.lean) | For n²w ≤ n^(3/5-κ): the limits of the training score and the loss at n and at n-v, and a Bernstein bound for the validation term. Above that: the count curves of B6. | L | B6 |
| W7 | [price-per-bin](../notes/price-per-bin.md), Proposition A | Three times the best loss below the jump **in the local model**. For samples it is done, with the RMG price ([`price_below`](PriceSides/BelowMain.lean), [`rmg_below`](PriceSides/BelowMain.lean)). Little is gained. | [`local_above`](PriceSides/AboveLocal.lean), [`scan_sure`](PriceSides/BelowScan.lean) | Two neighbouring short bins gain at most about $\Lambda$ together, summed over all runs (Lemma 4 of the note). Then the improvement at a good cell for $W$ on $[0,L]$. | L | none |

## Group 4: last

Very large, frozen, or of low value.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B6 | [bin-number](../entries/bin-number.md) §1, §2 (Theorem 2, part 2), §5 (Theorem 5) | The perfect correction below width n^(-1/3) and its threshold. **Done** for n^κ ≤ n²w ≤ n^(3/5-κ), so for w = n^(-β) with 7/5 < β < 2. Left: widths from n^(-7/5) up to n^(-1/3); n²w → ∞ slower than every power; failure for every f when n²w does not tend to infinity; the size of the gap at w = 1/n (§1). | [`perfect_short`](ShortBins/Main.lean), [`equal_beat`](ShortBins/Equal.lean), [`noise_le`](ShortBins/Ceiling.lean), [`gain_var`](ShortBins/Spread.lean), [`perfect_fails`](ClosePair/Main.lean), [`selected_mean`](HistogramAIC/Clusters.lean) | From n^(-7/5) up: clusters of three and more, then a scan at the Poisson scale near 1/n. For slow n²w: sharper tails than the polynomial ones in `calm_prob`. | XL | none |
| T11 | [fitted-trees](../entries/fitted-trees.md) §3 | Leading constants with a phase. [Draft 1](../note/priced-trees.tex), [draft 2](../note/adaptive-trees.tex). | [`Renewal`](Patterns/Renewal.lean) | Limit laws for priced trees. | XL | none |
| G8 | [greedy](../entries/greedy.md) §2 | The constant with a phase; averages converge. | [`scaled_binLoss`](Greedy/Affine.lean) | Rests on two drafts that must be settled first. | XL | none |
| W8 | [width-and-price](../entries/width-and-price.md) §3 | The shape of the loss, with a Bessel function. | [`positive_scan`](Penalised/FastScanCompact.lean) | A full limit law in the window. | XL | W7 |
| W4 | [width-and-price](../entries/width-and-price.md) §1 | Pooling jumps, a given number of bins, local tests, the four-lattice bound. | See the Lean list in the entry | Thread Z1, frozen. Low value. None of the parts is short (looked at in the notes only). The first step could be the inequality (PR) for [pooling downward jumps](../notes/knot-stein.md#the-cost-of-pooling-downward-jumps): Gaussian integration by parts for the winner of a finite menu, as in [`KnotIdentity`](HaarRisk/KnotIdentity.lean), then the residual of isotonic regression as a monotone Lipschitz map, then the limit to all cuts. | L | none |
| F3 | [THREADS](../../THREADS.md) row F3 | The limit law of cuts and heights for a fixed number of bins. [Notes I to VI](../note/fixed-bin/README.md#where-to-resume). | [`cube_root_correction`](HistogramAIC/Calibration.lean); the degree-six example is in Lean | A limit theorem for the maximum of several cuts. Proofs not inspected. | L | none |
| D1 | [THREADS](../../THREADS.md) row D1 | Four theorems on [forests](../../forest/README.md). Undecided as a chapter. | Nothing direct for forests | Everything. Proofs not inspected; size is a guess from the statements. | L | none |
| Z3 | [THREADS](../../THREADS.md) row Z3 | Bin counts of a pilot and the oracle on finer grids. **Lean, conditional** on (J), no jump at price zero. | More than ten equivalent forms of (J) | (J) has no proof on paper either, so this is research. | XL | none |
| Z5 | [THREADS](../../THREADS.md) row Z5 | Largest and smallest counts on fine grids. [What remains](../notes/grid-subdivisions.md). | See the note | Proofs not inspected. | L | none |
| Z6 | [THREADS](../../THREADS.md) row Z6 | The rest of the regular-grid proofs, six items. | See the issue linked in THREADS | Proofs not inspected. | L | none |
| Z7 | [THREADS](../../THREADS.md) row Z7 | Infinite split menus, the pruning recursion, a fixed count with several splits. The other part of Z7 is C6. [List](../notes/split-patterns.md). | [`Renewal`](Patterns/Renewal.lean) | Proofs not inspected. | M | none |
| Z8 | [THREADS](../../THREADS.md) row Z8 | The cost of computing the oracle for f = 2x exactly (not refereed). [Note](../notes/ramp-computation.md). | Nothing direct | Referee first. Proofs not inspected. | M | none |
| B14 | [bin-number](../entries/bin-number.md) side topic | The best-subset example (not refereed). | Nothing direct | Referee first. Low value. | M | none |

## Computer-assisted bounds

| Bound | Lean by a verified calculation? |
|---|---|
| Blocks at least 3.020 (T13) | No in the present form. The child sum needs more than 10^10 evaluations. All the rest for Brownian blocks is in Lean, [`any_depth`](DeepCut/Local.lean). |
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
