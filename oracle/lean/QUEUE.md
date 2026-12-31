# What to put in Lean next

Each row is one Lean theorem, or a few that share a proof. A row has status **Paper** unless it says otherwise. No human has read this list.

**Sizes.** S: deterministic or short. M: a few weeks of human work with tools that exist. L: needs new probability machinery. XL: larger still. The sizes are guesses, not measurements.

**Count at the start.** S: 12, M: 29, L: 30, XL: 5. 76 rows.

**Limits of this list.** There are six entries, not seven. The names in "Lean has" were found in the source; Lean was not built. "Nothing direct" means that searches found nothing, not that nothing exists. These proofs were judged from their headings and the entry text only: the counterexample in [critical-optimum](../notes/critical-optimum.md), [drop-cuts](../notes/drop-cuts.md), [least-squares-count](../notes/least-squares-count.md), [constant-c](../notes/constant-c.md), [one-sample-cic](../notes/one-sample-cic.md), the `knot-*` notes, and the random-candidate notes on [samples](../notes/random-candidates-samples.md), [monotone densities](../notes/random-candidates-monotone.md) and [bumps](../notes/random-candidates-bumps.md).

IDs starting with B, T, G, C, A, W and S stand for the entries. L is for claims found in an audit of the entries on 31 December 2026 that no row covered. F, D and Z are the rows of THREADS.md.

**The rule.** Every claim in the entries should be in Lean in the end, except perhaps bounds that rest on large numerical searches. When a row is done, delete it here and put the declaration in the entry. When a row turns out to be wrong or much harder, say so here.

**Running now.** C6 and A3; Z7; S3 to S5; small claims without a row. Done so far: A5, T10, C8, B6 and B9 on part of the range, S1, A4, S2 for piecewise Lipschitz $f'$, W6, W7 for samples, C5, T7c, T2, T13 up to three numerical bounds, G6, most of G7, W3, W10, T7b, T12, T6, C4, B8, B12, most of B13, T9, G12, case 1 of G10 and case 2 for linear densities, W1b, W9, A2, G9, T8, G11b, G2b, T5, T3b, T3, W1, W2b, B5, C7, the lowest range of C6, B3, B4, G5, C3, B7, W5, T7a, G2a, G11a, T1, T4, C1, G1, G4, F2, F7, B1, G3, C2, B2, W2 and A1.

## Shared machinery

| Machinery | Unlocks | Start from |
|---|---|---|
| Trees grown by a greedy rule, with pruning (**built**) | (done) | [`Grown`](Greedy/Grown.lean) for finite trees, [`Greedy`](Greedy/RateTree.lean) for splitting with $f$ known |
| The noise at the ends of a bin, for CART (**built**) | (done) | [`no_floor_order`](Greedy/GrownMatch.lean) |
| A Brownian local limit for several fitted cuts | (**built**, [`factor_four_log`](FactorFour/LikeMain.lean)) F3 | [`cube_root_correction`](HistogramAIC/Calibration.lean) |
| The loss curve at an exact number of bins (**built** for differences of gaps; the limits of the scores and the loss are not) | B13, B6 | [`perfect_matches`](CountCurve/Main.lean), [`Profile.support`](CountCurve/CurveEnds.lean) |
| Renewal for random cuts (**built** for cuts independent of the noise) | G10 | [`random_cuts_constant`](RandomCuts/Main.lean) |
| Scans at the Poisson scale, with clusters of short bins | B6, B9, B10 | [`exceptional_levels`](HistogramAIC/ClusterScale.lean) |

## Group 1: do these first

The first list is done. New small rows go here.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| S3 | [taut-string](../entries/taut-string.md) §3, §4 | In the local model a third of $G$ is bias. The string has at least $(2G-\eta)n^{1/3}\int(f'^2/f)^{1/3}$ bins, and the best partition with as many bins has less than 0.82 times its risk. | [`taut_string_rule`](TautString/Risk.lean) | Proofs in [string-budget](../notes/string-budget.md). | M | none |
| S4 | [taut-string](../entries/taut-string.md) §5 | The constant stays $G$ for any tube chosen from the sample, if $n^{2/3}\hat\varepsilon\to\infty$ and $\hat\varepsilon=O(n^{-1/2})$ in probability, so also for the tube of `pmden`. | As S3 | [Proof](../notes/taut-string-tube.md). | M | none |
| S5 | [taut-string](../entries/taut-string.md) §2 | Theorem 1 on the line and the half line, and the failure for wider tubes and for ends without $H^1$. | As S3 | [Proof](../notes/taut-string-line.md). | L | none |
| S6 | [taut-string](../entries/taut-string.md) §4, Theorem 6 | The local minimax bound: no estimator has the constant $C$ uniformly near $f$. | Nothing direct | [Proof](../notes/string-optimality.md). | L | none |
| L1 | [oracle-loss](../entries/oracle-loss.md) "One formula" | The curves start together: $r^2E(r)\to\frac1{12}$ as $r\to0$. They end at $C$: $r^5(E(r)-C)\to\frac{5^5}{6^6}c_P^6$ as $r\to\infty$. | [`phi_ge`, `phi_le`](GridGeneral/BestPhi.lean) for the menu curve, [`priceP_ge`](Budget/PriceConst.lean), [`exists_priceLaw`](PriceLimit/Law.lean) | The same for $E$. | S | none |
| L4 | [oracle-loss](../entries/oracle-loss.md) §1 | One third of the loss $L_*$ of a sample is bias and two thirds are noise. | [`cost_shares`](SharpRisk/Shares.lean) in the local model | The limit with a weight on the bias, for samples. | M | none |
| L5 | [oracle-loss](../entries/oracle-loss.md) §2, "Order of the limits", no mark | If $K$ is at least a large multiple of $n^{2/3}$, then $L_K=L_*$ with probability tending to one. | [`oracle_count_ae`](AlmostSure/FinalMain.lean) | Merge empty bins and use the count. | S | none |
| L6 | [oracle-loss](../entries/oracle-loss.md) §3, "All menus" | Nearly best sets of allowed cuts have nearly equal gaps in the local model. | [`menu_gap`](MenuSharp/Gap.lean) | [Corollary 2](../notes/uneven-menus.md#1-results). | M | none |
| L8 | [attainment](../entries/attainment.md) §7 | With weak trends the oracle splits $[0,1]$ at the zeros of a Brownian bridge in the limit. Other shapes and grids. | [`oracle_limit`](WeakTrend/Main.lean) | [Proof](../notes/weak-trends.md). | L | none |
| L9 | [attainment](../entries/attainment.md), last section | The version of the tree average used in the simulation, with binned data and shifts of a longer root. | [`lik_pilot`](JumpRisk/Weights/Main.lean) | [Proof](../notes/practical-first-estimate.md). Low value: a variant of a proved theorem. | M | none |
| L11 | [bin-number](../entries/bin-number.md) §1 | The factor $2p$ for samples when the loss has power $p$ at the best cut, and the factor two at a jump that shrinks slowly. | [`power_factor`](HistogramAIC/PowerFactor.lean) for Brownian motion, [`factor_four`](FactorFour/Main.lean) | From the sample to Brownian motion at a density with a cusp. | M | none |
| L12 | [bin-number](../entries/bin-number.md) §1, §3, §5, and [width-and-price](../entries/width-and-price.md) §4 | The count curve at $w\sim cn^{-1/3}$, $kw\to z$: the limits of the loss and of the gap $G_k$, also at $z=1$. So the loss at a number $k$ is the loss at a price, and with equal bins added both losses tend to the smaller limit. | [`perfect_matches`](CountCurve/Main.lean), [`Profile.support`](CountCurve/CurveEnds.lean), [`brownian_deriv_signed`](Penalised/BrownianPeak.lean) | [Proof](../notes/count-optimism.md#the-count-curve). Lean has differences of gaps only. | L | none |
| L13 | [bin-number](../entries/bin-number.md) §5 | For $f=\frac12+x$ the advantage of the best equal bins over hindsight grows without bound as $c\to0$. | [`even_mean`](CountCurve/Leave.lean), [`best_count`](BestCount/Main.lean) in the local model | A lower bound for the count curve of L12. | M | L12 |
| L14 | [bin-number](../entries/bin-number.md) §2 | At $w=\frac1{100n^2}$ the perfect correction loses by a factor of at least 19. | [`factor_twenty`](ClosePair/Main.lean) for $w\le\frac1{1000n^2}$ | Sharper constants in [`bound_mean`](ClosePair/Mean.lean). **May be dropped**: the same failure is in Lean at smaller widths, and only the number differs. | S | none |
| L18 | [fitted-trees](../entries/fitted-trees.md) §3, "How high must the price be?" | For one fixed fraction: least squares when $f$ has zeros, and the rate is lost below the critical price for every $w_n$ with $n^{1/3}w_n\to0$. | [`critical_rate`, `below`](OneFraction/Main.lean) if $nw_n/\log n\to\infty$ and $f$ is bounded away from zero | [Theorem 1 there](../note/priced-trees.tex). | M | none |
| L19 | [fitted-trees](../entries/fitted-trees.md) §4 | Greedy splitting with known $f$ and all cuts on offer has bounded cost per unit of length. | [`greedy_bounded`](RandomCuts/CalmMain.lean) for $M$ random cuts, uniformly in $M$ | [Proof](../notes/why-cart-fails.md#proof-of-b). Trees that never end. | M | none |
| L20 | [fitted-trees](../entries/fitted-trees.md) §4, "Even a little choice hurts" | The limits of the two changes divided by $\sqrt\varepsilon$. | [`window_cuts`](WindowCuts/Main.lean) has the order | [Formulas](../notes/window-cuts.md#the-theorem). **May be dropped**: the order carries the message, and the formulas are for a fixed length only. | M | none |
| L21 | [width-and-price](../entries/width-and-price.md) §1, "What is proved" and "The minimum itself" | By Brownian scaling $R(\delta,\lambda)$ is the loss for slope 1 and least width $\delta$. At every price $P$ has a continuous derivative in the width, with conditions at a minimum. | [`cost_dil`, `bestAt_l1`](BestWidth/Floor.lean) (scaling, for the score), [`risk_free`](BestWidth/Identity.lean) (price zero) | The first part: the loss of near best fits. The second: [proof](../notes/knot-noise.md#risk-from-the-width-and-price-derivatives). | M | none |
| L22 | [width-and-price](../entries/width-and-price.md) §3, "Below the jump" | The limits in probability and for the number of bins. | [`below_full`](PriceSides/BelowMass.lean) in mean | [Proof](../notes/critical-global.md). | M | none |
| L23 | [width-and-price](../entries/width-and-price.md) §3, "Why the positive floor matters" | The stated price also fails for other polynomial densities and powers. | [`price_fails`](NearZero/Price.lean) for $2x$ | [Proof](../notes/critical-optimum.md#counterexample-for-polynomial-densities), checked for $2x$ only. **May be dropped**: one counterexample is enough. | M | none |
| L24 | [width-and-price](../entries/width-and-price.md) §4 | Dropping cuts with a second sample brings the logarithm back. | [`drop_cuts`](DropCuts/Main.lean) | [Proof](../notes/drop-cuts.md). | M | none |
| L25 | [greedy](../entries/greedy.md) §5, "Many candidates" | $C_M\to\int_0^1P$. | [`random_cuts_constant`](RandomCuts/Main.lean) | Rests on the two drafts of G8. | XL | G8 |

## Group 2: next

This list is done. New rows of middle size go here.

## Group 3: large, after the shared machinery

B9 needs the count curves of B6, which is in group 4, for its upper range.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B13 | [bin-number](../entries/bin-number.md) §5, last two bounds, **Paper** and **Computer-assisted** | Lean has the claim for c up to 1/25. Left, for f = 1/2 + x: the largest number of bins is a strict local minimum of the limiting loss at every c. Hindsight avoids the largest number for 1/25 < c ≤ 1/12. | [`hindsight_leaves`](CountCurve/Avoid.lean), [`lin_dual`](CountCurve/LinDual.lean), [`Dual`](CountCurve/Settle.lean), [`top_loss`](CountCurve/TopLoss.lean), [`count_bound`](HistogramAIC/CountRange.lean) | For the local minimum: by `Dual` and concavity the loss at z is at least C(p,q) - pz - S(z), divided by q, for every q > 0. At q = 1 the noise drops out, and only the bias and the cross term are left. So it is enough that the best tiling for bias minus noise gains more over equal bins than the best one for the cross term alone. Both gains are of order √(1-z). Untested plan: flip the path near the cuts where the noise reverses the sign of the coefficient, which gives a gain larger by a fixed factor on short blocks, and bound the other gain by the same blocks from any starting point. For 1/12: the method of `lin_dual` gives nothing above about 1/19, so an Airy estimate is needed. | L | none |
| S2 | [taut-string](../entries/taut-string.md) §4, "The same for more densities" | Straight lines through averages of the string reach the constant C for piecewise monotone $f\in H^1$ with $f'\ne0$ almost everywhere. Done if $f'$ is also piecewise Lipschitz (finitely many pieces); peaks, dips, corners and zeros of $f$ are allowed. | [`lines_rule`](StringLines/Risk.lean), [`point_dom`](StringLines/Risk.lean) (the pilot is not much worse than the string at any point), [`block_near`](StringLines/Lines.lean); [`face_region`](StringLines/Mean.lean) (Lemma 1 of the [note](../notes/string-pilot-samples.md), constant density) | $f'$ only in $L^2$. The proof of `lines_rule` stops at `join_err`: it needs $k\gg(\log n)^3$ for `avg_err`, so a block is much longer than $n^{-1/3}$, and for $f'\in L^2$ the error of a line over a length $\Lambda$ is only $o(\Lambda)$, not $o(n^{-1/3})$. So $k$ must grow slowly, at a rate that depends on $f$. Follow the note with fixed $k$: bound the mean in `face_region`, go over to $f$ with a free factor instead of the $e^K$ of `run_rare`, then the vertices on each side of $x$. | L | none |
| T13 | [fitted-trees](../entries/fitted-trees.md) §5, **Lean, conditional** | CART in blocks costs at least 3.020 at any depth. Done from three numerical bounds, the hypothesis `Charges`. | [`any_depth`](DeepCut/Local.lean), [`local_blocks`](MiddleCut/Local.lean) and [`middle_half_sample`](MiddleCut/Sample.lean) for the step to samples | The three bounds: formula (1) of the [note](../notes/cart-two.md) and the sums. The sums are too large for the kernel, more than 10^10 evaluations, so a cheaper bound is needed first. Also the step to samples, from Brownian blocks to blocks of a sample, for two generations. | L | none |
| G7 | [greedy](../entries/greedy.md) §4, "Lines from the sample on each block" | The rule without $f$ is done ([`greedy_rule`](Greedy/RuleTheorem.lean)). Left: a variant, with each line fitted to the observations in its own block. | [`fit_bound`](Greedy/RuleBound.lean) (the choice of the number of blocks, no test needed), [`local_lines_uniform`](Greedy/BlockTheorem.lean) (any lines with small error) | A version of `local_lines_uniform` for lines whose squared error on a block is of order $1/n$, not small against $1/n$. The error of a line in a window of length $d$ in a block of length $w$ is smaller by a factor of order $d/w$. The conditions `Close` on whole [blocks](Greedy/BlockClass.lean) must become conditions on windows, from [`BlockCut`](Greedy/BlockCut.lean) up. | L | none |
| G10 | [greedy](../entries/greedy.md) §5, Theorem 5, cases 2 and 3 | The constant for M candidates holds for samples from one starting bin. Done: case 1 (many equal bins), and case 2 for linear densities. | [`one_bin`](OneBin/Main.lean), [`one_bin_linear`](OneBin/Main.lean), [`descent`](OneBin/Descent.lean), [`falls_of_cut`](OneBin/Step.lean), [`random_cuts_uniform`](RandomCuts/Starting.lean) | Case 2: `one_bin` leaves only `Steps`, the error of one forced cut, to be shown. For f' continuous and not zero, force the cut that is best without noise. In short bins bound the chance of near ties. In bins of fixed length ties are possible, so `descent` must run on the mean of \|loss - target\|, with a law of large numbers in the Brownian model ([plan](../notes/random-candidates-monotone.md#7-a-shorter-proof-for-linear-densities)). For f only in H¹ no plan of this kind is known, and the paper proof follows the branch of a random point. Case 3 needs case 2 and the critical points. | XL | none |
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
