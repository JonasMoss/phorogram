# What to put in Lean next

**The rule.** Every claim in the entries should be in Lean in the end, except perhaps bounds that rest on large numerical searches. When a row is done, delete it here and put the declaration in the entry. When a row turns out to be wrong or much harder, say so here.

## What is not in Lean

Ten entries and the survey were read on 31 December 2026, and every claim was collected whose mark is not plain **Lean**. A theorem with several parts counts once for each part that is missing. A table of simulated values counts once. So the numbers depend a little on how one counts. The entry `fixed-bins` was written later that day and counted by its author.

| Entry | Paper | Lean, conditional | Computer-assisted | Simulation | Conjecture | No mark | Sum | Of these on hold |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| [attainment](../entries/attainment.md) | 5 | 0 | 0 | 3 | 0 | 0 | 8 | 0 |
| [best-partition](../entries/best-partition.md) | 7 | 1 | 0 | 2 | 3 | 1 | 14 | 0 |
| [bin-number](../entries/bin-number.md) | 14 | 2 | 3 | 9 | 0 | 1 | 29 | 0 |
| [fitted-trees](../entries/fitted-trees.md) | 1 | 1 | 2 | 7 | 0 | 2 | 13 | 5 |
| [fixed-bins](../entries/fixed-bins.md) | 8 | 0 | 0 | 0 | 1 | 0 | 9 | 0 |
| [freedom](../entries/freedom.md) | 4 | 0 | 0 | 5 | 0 | 3 | 12 | 0 |
| [greedy](../entries/greedy.md) | 5 | 0 | 0 | 8 | 0 | 0 | 13 | 0 |
| [oracle-loss](../entries/oracle-loss.md) | 2 | 0 | 3 | 14 | 0 | 1 | 20 | 7 |
| [regular](../entries/regular.md) | 1 | 0 | 0 | 4 | 1 | 2 | 8 | 0 |
| [taut-string](../entries/taut-string.md) | 8 | 0 | 0 | 10 | 3 | 0 | 21 | 0 |
| [width-and-price](../entries/width-and-price.md) | 11 | 0 | 9 | 3 | 0 | 1 | 24 | 15 |
| [survey](../survey.md), sections 1, 2, 3 and 6, beyond the entries | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **Sum** | 66 | 4 | 17 | 65 | 8 | 11 | 171 | 27 |

"No mark" means a claim in the text without a mark that no Lean theorem covers. Arithmetic, definitions and open questions are not counted. "On hold" are the constants for CART, the constant for a price per bin and the bounds for $C$. No human has read this list.

## How to read the rows

Each row is one Lean theorem, or a few that share a proof. A row has status **Paper** unless it says otherwise. There are 47 rows: 2 of size S, 7 M, 28 L and 10 XL.

**Sizes.** S: deterministic or short. M: a few weeks of human work with tools that exist. L: needs new probability machinery. XL: larger still. The sizes are guesses, not measurements.

**IDs.** They are names only and are never changed. B, T, G, C, A, W and S stand for the first seven entries, P for `best-partition`, R for `regular`, N for `freedom`, K for `fixed-bins` and V for the survey. L is for claims found in earlier audits. Z is for rows of [THREADS.md](../../THREADS.md).

**Limits.** The names in "Lean has" were found in the source; Lean was not built. "Nothing direct" means that searches found nothing, not that nothing exists.

**Threads without a claim in an entry.** D1 and Z8 of [THREADS.md](../../THREADS.md) are listed there only. So is what is left of Z7, the lower bound for infinite split menus.

**Claims without a row.** These have no mark in the entries and are remarks or classical facts: a menu costs at most the logarithm of its length, the miss of a tree in terms of nats per cut, and the effect of adding 50 to 40 and 60 ([freedom](../entries/freedom.md)); the best fixed bins for a general density, which is classical ([oracle-loss](../entries/oracle-loss.md)); the formal analogues of AIC and BIC ([width-and-price](../entries/width-and-price.md)); a grid as a price per bin ([best-partition](../entries/best-partition.md)); the size of $n$ from which one proof says something ([fitted-trees](../entries/fitted-trees.md)).

**Running now.** What is left of P2, and stronger statements in [Survey](Survey/README.md).

Done so far: one theorem for the shares of rules on equal bins, with share zero for an estimated $m_0$, K1, K2, K3, L12 and L13, C6, W11, V1, R1, R2, B15, N1, P1, P3, one theorem for budgets of bins and runs, L26, L27, L28, the oracle for weighted losses, S5 for the line and the half line, S3, L8 up to refinements, most of B9, L18, L22, L24, most of L21, S6, A3, S4 and parts of S3, 11 claims from the audit, most of Z7, A5, T10, C8, B6 on most of the range, S1, A4, S2 for piecewise Lipschitz $f'$, W6, W7 for samples, C5, T7c, T2, T13 up to three numerical bounds, G6, most of G7, W3, W10, T7b, T12, T6, C4, B8, B12, most of B13, T9, G12, case 1 of G10 and case 2 for linear densities, W1b, W9, A2, G9, T8, G11b, G2b, T5, T3b, T3, W1, W2b, B5, C7, the lowest range of C6, B3, B4, G5, C3, B7, W5, T7a, G2a, G11a, T1, T4, C1, G1, G4, F2, F3 for a unique regular optimum, F7, B1, G3, C2, B2, W2 and A1.

## Shared machinery

| Machinery | Unlocks | Start from |
|---|---|---|
| Trees grown by a greedy rule, with pruning (**built**) | (done) | [`Grown`](Greedy/Grown.lean) for finite trees, [`Greedy`](Greedy/RateTree.lean) for splitting with $f$ known |
| The noise at the ends of a bin, for CART (**built**) | (done) | [`no_floor_order`](Greedy/GrownMatch.lean) |
| A Brownian local limit for several fitted cuts (**built**) | (done) | [`general_law`](CutLaw/Main.lean) for the law, [`limits`](FactorFour/Ratio.lean) for means |
| The loss curve at an exact number of bins (**built** for differences of gaps; the limits of the scores and the loss are not) | B13, B6 | [`perfect_matches`](CountCurve/Main.lean), [`Profile.support`](CountCurve/CurveEnds.lean) |
| Renewal for random cuts (**built** for cuts independent of the noise) | G10 | [`random_cuts_constant`](RandomCuts/Main.lean) |
| Scans at the Poisson scale, with clusters of short bins | B6, B9, B10 | [`exceptional_levels`](HistogramAIC/ClusterScale.lean) |

### Proofs that stand more than once

Cleanup, no new claims. The line counts are of shared lines between the files named, so they are upper bounds for what can be saved. Largest first within each part. The last column says how many modules import the files to be changed, directly or not, and so have to be built again.

| Copies | Shared lines | How to merge | Modules |
|---|---|---|---|
| `LineUpper` (Near, NearBlock, NearLower, NearMain) and `H1Counts` (Local, Force, Inject, Block, Lower) | about 600 | Prove the block bounds in `H1Counts` for a density near a line on $[A,B]$ only, and take $[0,1]$ as a case. Keep [`Dens.lower`](H1Counts/Main.lean). | 6000 |
| `GeneralPilot` (LossExpand, KernelMoment, PairKernels) and `KernelCv` (Expand, Moment, Pairs) | about 300 | The version in `KernelCv` with a σ-finite measure is the general one. | 5000 |
| [`uniform_majorant`](LineUpper/Uniform.lean) and [`Dens.majorant`](H1Counts/Bound.lean) | 176 | The first implies the second. | 6000 |
| `BorelCounts` and `SharpCount` | 444 | Start with `SampleCharge` and `BorelCharge`, 142 lines, with few users. | 3000 |
| `Budget`, `PseudoRegular`, `SharpRisk`, `MenuLower` | 200 to 640 for each pair | Five copies of the comparison of prices on one block. State it for a general price. Compare L29. | 5000 |
| `JumpRisk` and `SharpRisk` | 228 | The densities with jumps are the general case. | 5400 |
| `GridH1` and `PilotLower` | 680 | `fit_force` is the case of no error. The constants differ. | not counted |
| `GridH1` and `PilotFine` | 670 before the merge of the visited cells | `UpperBound` and `Upper`, 142 lines. | not counted |
| `GridH1` and `Tolerance` | 640 before the same merge | `RareTube` and `RareEvent`, 90 lines; `RareChain` and `RareTwice`, 72. | not counted |
| `GridCounts` and `GridFine` | 792 | Not inspected. | not counted |
| `Penalised` and `PriceSides` | 538 | Not inspected. | not counted |
| `RegularSecond`, within the library | 1650 | Pairs of 75 to 103 lines: `LineFormula/Sample` and `SampleRate`, `FarXi` and `Upper/Main`, `Cheap` and `Upper/Local`, `Far` and `LineGap/Floor`. | not counted |
| `GridCounts`, `GridH1`, `Penalised`, each within the library | 916, 772, 745 | Not inspected, apart from `FastFree` and `FastCentered`, 85 lines. | not counted |
| `GridFine` and `GridMiddle`, `HaarRisk` and `Patterns`, `StringLine` and `TautString`, `Greedy` and `SharpRisk` (window moments) | 248, 217, 146, 143 | Not inspected. In the last pair only 42 lines are identical. | not counted |
| `TameBins` (NearEvents, NearGlobal, NearCut, WindowImage, WindowLaw, FewCount, FewPiece, SureFlat) and `LineCount` (Events, Cut, Window, PieceCount, FlatPiece) | about 800 | The versions in `TameBins`, for every density and sums over bins, are the general ones. `LineCount` has the same loss plus $\int f^2$, for densities on $[0,1]$. Put the basic facts of `CountInterface` and `NearBasic` below `LineCount.Window` first. In `inside_law`, the case where the window starts at the left end of the domain must be added. | not counted |
| `TameBins` (NormalOutside) and `CountClt` (WindowChar) | 71 | `part_sq`, `part_point` and `part_dom`, for some of the windows, contain `sum_sq`, `pointwise` and `domination`, for all of them. Move them to `WindowChar`. The gain is near the limit of 60 lines. | not counted |
| The law of the observations in a window: `sub_law` in [NearLaw](TameBins/NearLaw.lean), `part_law` in [SparseProbSample](TameBins/SparseProbSample.lean), `restricts_of` in [HalfCond](TwoNormal/HalfCond.lean) | 25 to 37 for each pair | Three proofs of 58 to 69 lines. Only the statements were compared. `part_law` looks like the general one, with a factor in place of a probability. | not counted |
| Other pairs of `TameBins` with `TwoNormal`, `CantorBins`, `StepCounts`, `Greedy`, `CountClt` | at most 47 for each pair | Leave them. A merge saves fewer than 60 lines. | |

## Rates at poles

The plan of 1 January 2027 for [How rough may the density be?](../entries/roughness.md), sections 4 and 5. The limits for tame densities are [done](TameRisk/Final.lean). The letter E stands for this entry. These rows are not in the counts above.

**One change first.** The entry uses a [known theorem](https://doi.org/10.1016/j.jspi.2010.05.017) on thresholded Haar coefficients. Its proof needs tail bounds for U-statistics and moment inequalities, and the estimate is not a histogram. This rule is simpler, and it is one:

> Cut $[0,1]$ into halves, quarters and so on, down to width about $n^{-2}$. An interval $I$ with $N_I$ observations, $N_I^-$ and $N_I^+$ in its halves, has the gain and the price
> $$g_I=\frac{(N_I^+-N_I^-)^2}{n^2|I|},\qquad\hat v_I=\lambda\,\frac{N_I\log n+\log^2n}{n^2|I|}.$$
> Take the tree of cuts with the largest sum of $g_I-\hat v_I$. Put count over length on its leaves.

It is CART with halving, pruned with a price that depends on the count. What it should satisfy (**Conjecture**, with the sketch below): for a large fixed $\lambda$, every density $f\in L^2[0,1]$ and $n\ge2$,
$$\mathbb EL\le A\min_T\Bigl\{\int(f-f_T)^2+\sum_{I\in T}v_I\Bigr\}+\frac An\Bigl(1+\int f^2\Bigr),\qquad v_I=\frac{P(I)\log n}{n|I|}+\frac{\log^2n}{n^2|I|},$$
over all such trees $T$, where $f_T$ has the averages of $f$ on the leaves.

*Sketch.* With probability $1-n^{-4}$ every $N_I$ is near $nP(I)$, and $|\hat b_I-b_I|^2\le\varepsilon v_I$ for all Haar coefficients at once. This is a binomial tail bound and a sum over $O(n^2)$ intervals. On this event compare the chosen tree with any $T$. The intervals in both cancel, and the rest is algebra. Off the event the loss is at most of order $n^2+\int f^2$. Two facts make it fit:

* *Ancestors are free.* A tree must hold all intervals above a cut. But $\sum_{I\in T}\frac{P(I)}{|I|}\le2\sum_Q\frac{P(Q)}{|Q|}$ over the leaves $Q$, since the lengths double on the way up. So the price is the usual noise of the bins times $\log n$, and the small term.
* *The class of Theorem 8.* Take the best $N$ intervals at a level, with all ancestors. By Hölder's inequality their mass is at most $CN^{1-b}2^{-j(1-b)}$ up to logarithms. The best $N$ gives exactly the bound for one level in the proof of Theorem 8.

*Simulation* at $(1-\beta)x^{-\beta}$, $\lambda=0.3$, $n=10^3$ to $10^6$, 12 to 40 samples: the exponent between the last two $n$ is $0.55$ for $\beta=0.3$ and $0.29$ for $\beta=0.4$. The rate $M_n$ has $0.571$ and $0.333$, and equal bins $0.286$ and $0.167$.

If this holds, a histogram computed from the sample has the rate at poles up to logarithms. That would settle the main part of Open question 2 of the entry.

| ID | Claim | Size | Lean has | To do |
|---|---|---|---|---|
| E0 | The rule above: full proof on paper, checked by a second agent. It replaces the Haar rule in Theorem 8 and section 4 | S | | Before E4 |
| E1 | Theorem 7: the best equal bins at $(1-\beta)x^{-\beta}$ have the order $n^{-(1-2\beta)/(2(1-\beta))}$. Then for tame $f$ with poles | M | [`pow_dens`](TameRisk/Shape/Power.lean), [`fixedLoss`](TameRisk/Interface.lean), [`mono_pieces`](TameRisk/Shape/Main.lean) | Bias of equal bins at a power, above and below |
| E2 | Theorem 8, lower bound: a block of mass $\frac1n$ cannot be seen, so no estimator beats $n^{-(1-2b)/(1-b)}$ on the class | S | The form of the statement in [`local_bound`](Survey/TautString.lean) | The class as a definition; two densities with likelihood ratio at least $(1-\frac1n)^n$ |
| E3 | Theorem 8, the classical lower bound $n^{-2\alpha/(2\alpha+1)}$ | M | Perhaps the proof of [`local_bound`](Survey/TautString.lean) | Many bumps at once. Can wait |
| E4 | The inequality above for the pruned tree | M | The moment step in [`chernoff`](TameBins/SparseProbCount.lean) | Tail bound for a count; comparison of trees; the bad event |
| E5 | The pruned tree has the rate $M_n$ up to logarithms at $(1-\beta)x^{-\beta}$, without knowing $\beta$ | M | E4, [`pow_deriv`](TameRisk/Shape/Power.lean) | One tree: at level $j$ cut the first $K_j$ intervals |
| E6 | Theorem 8, upper bound | L | E4 | Haar coefficients and masses of the class, also for $p<1$ |
| E7 | Theorem 5: the order of the best bins is $M_n$. First for $(1-\beta)x^{-\beta}$, then for tame $f$ | L | [`piecesCheap`](TameRisk/Pieces/Cheap.lean), [`lowerInfinite`](TameRisk/Infinite/Main.lean), [`block_limit`](TameRisk/Infinite/Patch.lean) | A bound below on each $(x,2x]$, uniform in $x$ (Lemma 7 of [square](../explore/square.md#5-tame-densities-with-jinfty)) |
| E8 | Theorem 6: the constants $\kappa$ | XL | | On hold, as other constants |

**Order.** E0, E1 and E2 do not depend on each other. Then E4, E5, E6, and E7 beside them. E3 last.

**In the survey** there would be two statements. *At a pole:* equal bins lose half the exponent, and one rule reaches the exponent of the best bins (E1, E5, E7). *Over a class:* no estimator does better, and the same rule does as well, up to logarithms (E2, E3, E6). Each needs the density $(1-\beta)x^{-\beta}$ as its example.

## Group 1: short and useful for the survey

In this order.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| L29 | [oracle-loss](../entries/oracle-loss.md#from-a-price-to-a-budget), Theorem B | A cleanup, no new claim. The limit of the least loss plus a price per item, for any charge that adds up over neighbouring bins, with bins and runs as cases. The step from prices to budgets is done. | [`priced_tendsto`](Budget/PriceLimit.lean) for bins, [`priced_sample_l1`](PseudoRegular/StageD.lean) for runs, [`count_budget`](PseudoRegular/BudgetCases.lean) for the last step | One block argument for both charges. In the run proof one step of the optimum is a whole run of equal bins, in the bin proof it is one bin. **May be dropped**: the common proof may not be shorter. | L | none |

## Group 2: long

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| B13 | [bin-number](../entries/bin-number.md) §5, last two bounds, **Paper** and **Computer-assisted** | Lean has the claim for c up to 1/25. Left, for f = 1/2 + x: the largest number of bins is a strict local minimum of the limiting loss at every c. Hindsight avoids the largest number for 1/25 < c ≤ 1/12. | [`hindsight_leaves`](CountCurve/Avoid.lean), [`lin_dual`](CountCurve/LinDual.lean), [`Dual`](CountCurve/Settle.lean), [`top_loss`](CountCurve/TopLoss.lean), [`count_bound`](HistogramAIC/CountRange.lean) | For the local minimum: by `Dual` and concavity the loss at z is at least C(p,q) - pz - S(z), divided by q, for every q > 0. At q = 1 the noise drops out, and only the bias and the cross term are left. So it is enough that the best tiling for bias minus noise gains more over equal bins than the best one for the cross term alone. Both gains are of order √(1-z). Untested plan: flip the path near the cuts where the noise reverses the sign of the coefficient, which gives a gain larger by a fixed factor on short blocks, and bound the other gain by the same blocks from any starting point. For 1/12: the method of `lin_dual` gives nothing above about 1/19, so an Airy estimate is needed. | L | none |
| S2 | [taut-string](../entries/taut-string.md) §4, "The same for more densities" | Straight lines through averages of the string reach the constant C for piecewise monotone $f\in H^1$ with $f'\ne0$ almost everywhere. Done if $f'$ is also piecewise Lipschitz (finitely many pieces); peaks, dips, corners and zeros of $f$ are allowed. | [`lines_rule`](StringLines/Risk.lean), [`point_dom`](StringLines/Risk.lean) (the pilot is not much worse than the string at any point), [`block_near`](StringLines/Lines.lean); [`face_region`](StringLines/Mean.lean) (Lemma 1 of the [note](../notes/string-pilot-samples.md), constant density) | $f'$ only in $L^2$. The proof of `lines_rule` stops at `join_err`: it needs $k\gg(\log n)^3$ for `avg_err`, so a block is much longer than $n^{-1/3}$, and for $f'\in L^2$ the error of a line over a length $\Lambda$ is only $o(\Lambda)$, not $o(n^{-1/3})$. So $k$ must grow slowly, at a rate that depends on $f$. Follow the note with fixed $k$: bound the mean in `face_region`, go over to $f$ with a free factor instead of the $e^K$ of `run_rare`, then the vertices on each side of $x$. | L | none |
| S4b | [taut-string](../entries/taut-string.md) §5 | The procedure of `pmden` with local squeezing has the constant $G$ in probability, and the program with its grid step does not. | [`any_tube`](TautString/AnyTube.lean) for a radius that is constant in $x$ and chosen from the sample, on $[0,1]$ with ties at $0$ and $1$ | The string through the interpolated $F_n$, tied at the first and the last observation, and a radius that varies with $x$: Theorems 2 and 3 and Proposition 4 of the [note](../notes/taut-string-tube.md). `string_errors` and `slope_fits` would have to be redone for this string first. | L | none |
| S5 | [taut-string](../entries/taut-string.md) §1 | What is left of Theorem 1 off $[0,1]$: the string on $[0,\infty)$ that starts at the first observation, when $f(0)>0$; ties to the wall; and the semicircle, where the limit inferior is above $GJ$. **Done** for the line with the string tied at the first and last observation, or outside them ([`string_line`](StringLine/Risk.lean)), and for the half line with the string started at $(0,0)$ ([`string_half`](StringLine/Half.lean)). | [`inner_limit_of`](StringLine/Inner.lean) for a compact part, [`tail_mean`](StringLine/TailLimit.lean) for a tail; [`end_loss`](StringEnds/Rough.lean) for steep ends | [Proof](../notes/taut-string-line.md). *First observation:* the strings from $0$ and from $X_{(1)}$ must be shown to meet near $0$, or the first bin bounded. If $f$ rises at $0$ or is flat there, the tail lemmas do not apply. *Semicircle:* it needs [`string_above`](TautString/NearString.lean) at inner points, Fatou and `end_loss`, but `string_above` assumes $H^1[0,1]$ and would have to be stated with $H^1$ near the point only. | M | none |
| G7 | [greedy](../entries/greedy.md) §4, "Lines from the sample on each block" | The rule without $f$ is done ([`greedy_rule`](Greedy/RuleTheorem.lean)). Left: a variant, with each line fitted to the observations in its own block. | [`fit_bound`](Greedy/RuleBound.lean) (the choice of the number of blocks, no test needed), [`local_lines_uniform`](Greedy/BlockTheorem.lean) (any lines with small error) | A version of `local_lines_uniform` for lines whose squared error on a block is of order $1/n$, not small against $1/n$. The error of a line in a window of length $d$ in a block of length $w$ is smaller by a factor of order $d/w$. The conditions `Close` on whole [blocks](Greedy/BlockClass.lean) must become conditions on windows, from [`BlockCut`](Greedy/BlockCut.lean) up. | L | none |
| G10 | [greedy](../entries/greedy.md) §5, Theorem 5, cases 2 and 3 | The constant for M candidates holds for samples from one starting bin. Done: case 1 (many equal bins), and case 2 for linear densities. | [`one_bin`](OneBin/Main.lean), [`one_bin_linear`](OneBin/Main.lean), [`descent`](OneBin/Descent.lean), [`falls_of_cut`](OneBin/Step.lean), [`random_cuts_uniform`](RandomCuts/Starting.lean) | Case 2: `one_bin` leaves only `Steps`, the error of one forced cut, to be shown. For f' continuous and not zero, force the cut that is best without noise. In short bins bound the chance of near ties. In bins of fixed length ties are possible, so `descent` must run on the mean of \|loss - target\|, with a law of large numbers in the Brownian model ([plan](../notes/random-candidates-monotone.md#7-a-shorter-proof-for-linear-densities)). For f only in H¹ no plan of this kind is known, and the paper proof follows the branch of a random point. Case 3 needs case 2 and the critical points. | XL | none |
| L6 | [oracle-loss](../entries/oracle-loss.md) §3, "All sets of allowed edges" | Nearly best sets of allowed cuts have nearly equal gaps in the local model. | [`menu_gap`](MenuSharp/Gap.lean), [`menu_count`](SmallClaims/MenuCount.lean) for the number of points | A version of [`pattern_loss`](MenuSharp/Reference.lean) with a gain for unequal gaps, then `menu_mean` with it. The gain has to start in [`equal_spacing`](EqualSpacing/Main.lean), from the strict concavity of tanh, and must survive the limit of many steps in [`gaps_best`](MenuSharp/Places.lean). Then it goes through `pattern_mean`, `pattern_loss` and `menu_mean`, and the points added in `menu_gap` must be counted. [Corollary 2](../notes/uneven-menus.md#1-results). | L | none |
| P2 | [best-partition](../entries/best-partition.md) §3 | $\liminf\operatorname{Var}m^\pm/n\ge v\,P\{f'\ne0\}$ for every $f\in H^1[0,1]$. | [`variance_lower_all`](VarLower/Final.lean): every density, with the part of $\{f'\ne0\}$ near which $f$ is $C^1$. For rough $f$ the probability of a cut, [`cut_near_point`](VarRough/CutPoint.lean), and the variance on one cell, [`exists_cell_variance`](VarRough/RoughVar.lean) | Points near which $f$ is not $C^1$. One step is missing: the sum over the cells. See [how to go on](../notes/variance-h1.md#12-theorem-1-in-lean). | L | none |
| N2 | [freedom](../entries/freedom.md#trees-with-few-nats), table | The first gain of a tree from few nats: halving, 40/60, 50 with 25/75, and 50 with 40/60. Four claims. | [`risk_rate`](OneCut/Samples.lean) for one dense cut | [Proofs](../notes/menu-rate.md). A separate argument for each menu. | L | none |
| V2 | [regular](../entries/regular.md#aic-at-real-sample-sizes), "What is not covered" | Without (S) there are densities for which the ratio for AIC has more than one limit point. | [`limit_points_unit`](RegularSecond/Values/Main.lean) and [`sharp_unit`](RegularSecond/Counter/Unit.lean) for squared error | [Section 14](../notes/regular-ranking.md#14-how-much-smoothness-does-aic-need). The expansion of the likelihood without (S), then the two subsequences. | L | none |
| Z5 | [best-partition](../entries/best-partition.md) §5, and [THREADS](../../THREADS.md) row Z5 | The greatest number of bins has the order $n^{4/15}M^{1/5}$ also for $n^{3/4}\le M\le Dn^2$, if the density has finitely many pieces with slope bounded away from zero. For all $f\in H^1$ this is open. | [`grid_count_order`](GridH1/CountOrder.lean) and [`grid_quadratic_order`](GridH1/FineUpper.lean) for the other ranges | [Equal heights and what remains](../notes/grid-subdivisions.md). Proof not inspected. | L | none |
| W8 | [width-and-price](../entries/width-and-price.md) §3 | The shape of the loss, with a Bessel function. | [`positive_scan`](Penalised/FastScanCompact.lean) | A full limit law in the window. | XL | W7 |
| B6 | [bin-number](../entries/bin-number.md) §1, §2 (Theorem 2, part 2), §5 (Theorem 6) | The perfect correction below width n^(-1/3) and its threshold. **Done** for nw/log n → ∞ and C¹ densities, so for w = n^(-β) with 0 < β < 1, and for n^κ ≤ n²w ≤ n^(3/5-κ), so for 7/5 < β < 2. Left: widths from n^(-7/5) up to a constant times log n/n; n²w → ∞ slower than every power; jumps of f' for β < 1; failure for every f when n²w does not tend to infinity; the size of the gap at w = 1/n (§1). | [`perfect_dense`, `equal_dense`](ScanCount/Main.lean), [`select`](ScanCount/Select.lean), [`perfect_short`](ShortBins/Main.lean), [`equal_beat`](ShortBins/Equal.lean), [`noise_le`](ShortBins/Ceiling.lean), [`gain_var`](ShortBins/Spread.lean), [`perfect_fails`](ClosePair/Main.lean), [`selected_mean`](HistogramAIC/Clusters.lean) | The argument of `ScanCount` rests on Gaussian tails for the count of a bin of width w, which fail once nw is of order log n. For 1 < β < 7/5: replace pairs in `noise_le` by clusters of r points. Triples then matter, and [`exceptional_levels`](HistogramAIC/ClusterScale.lean) says when. Do β strictly between two exceptional values first. For w = n^(-1+o(1)): a price inequality as in [`Reg.facts`](ScanCount/Facts.lean) with Poisson tails, and the matching trial. The selection step in [`Stage`](ScanCount/Stage.lean) uses only such facts and can be kept. For slow n²w: sharper tails than the polynomial ones in `calm_prob`. | XL | none |
| B9 | [bin-number](../entries/bin-number.md) §3 | A small validation set, for n²w > n^(1/8). **Done** for plain hold-out, which returns the fit to the training part: nw/log n → ∞ with w → 0 and C¹ densities, and n^κ ≤ n²w ≤ n^(3/5-κ). Also done: the charge on the shortest bins, for n²w ≤ n^(1/8), with no validation set. Left: the rule of the note, which returns the full-sample fit; widths from n^(-7/5) up to a constant times log n/n; widths that do not tend to zero. | [`hold_out`](HoldOut/Main.lean), [`hold_out_short`](HoldOut/Short.lean), [`selection`](HoldOut/Choose.lean), [`charge_matches`](ShortBins/ChargeMain.lean) | For the widths in between only the stability of hindsight in n is missing, since `selection` holds at every width. It follows from the count curves of B6. For the full-sample fit: inequality (20) of the note, by averaging over subsets, and a lower bound for all scores with many bins at size b. | L | none for the full-sample fit where B6 is done, B6 for the widths in between |
| B10 | [bin-number](../entries/bin-number.md) §4 | The perfect correction for likelihood at polynomial widths. Nothing in Lean yet for real cuts at these widths. The [steps](../notes/likelihood-count.md#steps-for-a-lean-proof) are listed; start with steps 1 to 3. | [`reduced_pilot_attains`](HistogramAIC/LikelihoodExchange.lean) | Scans over all short bins, and a bound on empty gaps after selection. The least-squares proof of B6 does not carry over. | XL | none |
| B11 | [bin-number](../entries/bin-number.md) §4, **Computer-assisted** | Full RMG at least width 1/n. | [`pair_scan`](HistogramAIC/LikelihoodScan.lean), [`reduced_pilot_attains`](HistogramAIC/LikelihoodExchange.lean) | 114 interval checks with gamma tails. | L | none |
| G8 | [greedy](../entries/greedy.md) §2 | The constant with a phase; averages converge. | [`scaled_binLoss`](Greedy/Affine.lean) | Rests on two drafts that must be settled first. | XL | none |
| L25 | [greedy](../entries/greedy.md) §5, "Many candidates" | $C_M\to\int_0^1P$. | [`random_cuts_constant`](RandomCuts/Main.lean) | Rests on the two drafts of G8. | XL | G8 |
| T11 | [fitted-trees](../entries/fitted-trees.md) §3 | Leading constants with a phase. [Draft 1](../note/priced-trees.tex), [draft 2](../note/adaptive-trees.tex). | [`Renewal`](Patterns/Renewal.lean) | Limit laws for priced trees. | XL | none |
| Z3 | [best-partition](../entries/best-partition.md) §5, and [THREADS](../../THREADS.md) row Z3 | Bin counts of a pilot and the oracle on finer grids. **Lean, conditional** on (J), no jump at price zero, called `NoJump` in the entry. | More than ten equivalent forms of (J) | (J) has no proof on paper either, so this is research. | XL | none |

What is left of B9 needs the count curves of B6 only for widths between $n^{-7/5}$ and $\log n/n$.

## Group 3: not worth it

The claims are side remarks, refinements or special cases. For most of them it is simpler to drop the sentence from the entry than to prove it in Lean.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| L14 | [bin-number](../entries/bin-number.md) §2 | At $w=\frac1{100n^2}$ the perfect correction loses by a factor of at least 19. | [`factor_twenty`](ClosePair/Main.lean) for $w\le\frac1{1000n^2}$ | Sharper constants in [`bound_mean`](ClosePair/Mean.lean). **May be dropped**: the same failure is in Lean at smaller widths, and only the number differs. | S | none |
| P4 | [best-partition](../entries/best-partition.md) §2 | Every density with a tail of the type $1/(x\log^px)$ has index $p$. | [`ex_index`](TameBins/ProfileExample.lean) for one such density | Compare the moments of $\ell(X)$. **May be dropped**: the example carries the point. | S | none |
| L9 | [attainment](../entries/attainment.md), §6 | The version of the tree average used in the simulation, with binned data and shifts of a longer root. | [`lik_pilot`](JumpRisk/Weights/Main.lean) | [Proof](../notes/practical-first-estimate.md). Low value: a variant of a proved theorem. | M | none |
| L20 | [fitted-trees](../entries/fitted-trees.md) §4, "Even a little choice hurts" | The limits of the two changes divided by $\sqrt\varepsilon$. | [`window_cuts`](WindowCuts/Main.lean) has the order | [Formulas](../notes/window-cuts.md#the-theorem). **May be dropped**: the order carries the message, and the formulas are for a fixed length only. | M | none |
| L23 | [width-and-price](../entries/width-and-price.md) §3, "It needs $f$ bounded away from zero" | The stated price also fails for other polynomial densities and powers. | [`price_fails`](NearZero/Price.lean) for $2x$ | [Proof](../notes/critical-optimum.md#counterexample-for-polynomial-densities), checked for $2x$ only. **May be dropped**: one counterexample is enough. | M | none |
| B14 | [bin-number](../entries/bin-number.md) side topic | The best-subset example (not refereed). | Nothing direct | Referee first. Low value. | M | none |
| R3 | [regular](../entries/regular.md), "One number describes a rule" and the idea of Theorem 3 | The second best loss is within order $\gamma_n/\log n$ of the best, and about $m_0^{3/4}$ values of $m$ have a mean within $\gamma_n$ of the best. No mark in the text. | [`second_rare`](RegularSecond/Gap/Final.lean) for the lower bound on the gap | An upper bound on the gap, and a count from the expansion of the mean. Only explains the theorems. | M | none |
| S8 | [taut-string](../entries/taut-string.md) §4, "Averaging over long windows" | A rule whose pilot is within $o(n^{-1/3})$ on all of $\mathcal N_n(f,B)$ has no bound as $B\to\infty$. Not refereed. | Nothing direct | Referee first. [Proof](../notes/string-optimality.md#43-the-worst-case-of-the-string). | M | none |
| L8 | [attainment](../entries/attainment.md) §7 | With weak trends: the loss of the oracle converges in law, grids with $b_nG\to\infty$ have the limit of free cuts, and on grids with $n\mid G$ and $b_nG\to c>4$ the oracle beats one bin. | [`shape_limit`](WeakTrend/ShapeLimit.lean), [`gaps_bridge`](WeakTrend/BridgeMean.lean) and [`bridge_loss`](WeakTrend/BridgeMean.lean) for free cuts, [`grid_one`](WeakTrend/Grid.lean) for $b_nG\le4$ | [Proof](../notes/weak-trends.md), sections 2 and 5. All three need the empirical process and the bridge on one probability space, or grid points near each crossing where the two distribution functions nearly agree. **May be dropped**: the limits of the mean, the place of the cuts and the coarse grids are in Lean, and these are refinements. | L | none |
| L11 | [bin-number](../entries/bin-number.md) §1 | The factor $2p$ for samples when the loss has power $p$ at the best cut, and the factor two at a jump that shrinks slowly. | [`power_factor`](HistogramAIC/PowerFactor.lean) for Brownian motion, [`factor_four`](FactorFour/Main.lean) | Looked at, not started: longer than first thought, with no error found on paper. For $p>\frac32$ all of `FactorFour/` (4000 lines) must be generalised: `Density` without $C^1$, `Coercive` and `Approx` with the power $p$, and the scale $n^{1/(2p-1)}$ in place of `widthScale` in the comparison with Brownian motion. For $p\le\frac32$ the density with a cusp is not in $H^1$. The case $p=1$ is a separate theorem for densities that change with $n$: there the fitted heights count to the same order $\frac1n$ as the cut. **May be dropped**: it is a side remark, and the reason for the factor is in Lean for Brownian motion. | L | none |
| A6 | [attainment](../entries/attainment.md) §5 | At jumps the loss of the kernel pilot is $\frac{c_1}{nb}+c_2b\sum\Delta_j^2$ to first order. | [`jump_order`](PilotJump/Main.lean) and [`jump_floor`](PilotJump/Main.lean) | The cut near a jump sits at a median of the kernel; then a mean over its place. **May be dropped**: the order carries the message. | L | none |
| W7 | [width-and-price](../entries/width-and-price.md) §6 | [Proposition A](../notes/price-per-bin.md): three times the best loss below the jump **in the local model**. For samples it is done, with the RMG price ([`price_below`](PriceSides/BelowMain.lean), [`rmg_below`](PriceSides/BelowMain.lean)). Little is gained. | [`local_above`](PriceSides/AboveLocal.lean), [`scan_sure`](PriceSides/BelowScan.lean) | Two neighbouring short bins gain at most about $\Lambda$ together, summed over all runs (Lemma 4 of the note). Then the improvement at a good cell for $W$ on $[0,L]$. | L | none |
| W12 | [width-and-price](../entries/width-and-price.md) §4 | After dropping cuts with a second sample the constant is $\frac13C_{\rm fix}\lvert2q-1\rvert^{2/3}$. | The order, [`second_sample_ratio`](SecondSample/Main.lean) | [Theorem 2](../notes/drop-cuts.md#1-statements). **May be dropped**: the logarithm is the message, and it is in Lean. | L | none |
| S7 | [taut-string](../entries/taut-string.md) §4, "A larger constant" | As $B\to\infty$ the constant $0.34$ can be replaced by $M$, the largest Bayes risk in the local model. | See Theorem 6 in the entry | [Proof](../notes/string-optimality.md). **May be dropped**: $M$ has no explicit value. | L | none |
| P5 | [best-partition](../entries/best-partition.md) §5 and its [note](../notes/grid-count-conjecture.md#more-on-the-order), "Zeros" | Wilder zeros can ruin the order of the greatest number. | [`grid_count_order_zero`](GridH1/SpotOrder.lean) for tame zeros | A counterexample, [grid law](../notes/grid-law.md). **May be dropped**. | L | none |
| P6 | [best-partition](../entries/best-partition.md) §5 and its [note](../notes/grid-count-conjecture.md#more-on-the-order), "Near $M=n^2$" | For positive linear densities and $M/n^2\to d$ both counts have limits, which differ for small $d$ and agree for large $d$. | Orders only, [`grid_quadratic_order`](GridH1/FineUpper.lean) | [Phases](../notes/grid-phase.md), [ties](../notes/grid-ties.md). A law for ties at the scale of single observations. **May be dropped**. | L | none |
| P7 | [best-partition](../entries/best-partition.md) §6 | For $f=\frac12+x$ a tolerance of order $n^{-7/3}$ is too large for the limit of the count. | [`needed_small_order`](Tolerance/Order.lean) for the order | Theorem 2 of the [note](../notes/tolerance.md): a positive share of places where one bin fewer costs a small multiple of $1/n^3$. **May be dropped**. | L | none |
| Z6 | [THREADS](../../THREADS.md) row Z6 | The rest of the regular-grid proofs, six items. | See the issue linked in THREADS | Proofs not inspected. | L | none |
| K4 | [fixed-bins](../entries/fixed-bins.md) §3 | The limit laws for smooth densities with finitely many targets of any orders, for every $k$ and also likelihood, with a least width that tends to zero. | [`two_rates`, `argmax_laws`](FixedBin.lean) for one density and two bins, [`ae_maximizer_even`](FixedBin/Maximizer.lean) | [Proof](../note/fixed-bin/README.md#different-orders-at-the-winning-cut), [plan](../note/fixed-bin/README.md#beyond-two-bins). | L | none |
| K5 | [fixed-bins](../entries/fixed-bins.md) §2, Theorem 2, two rows of its table, and infinitely many targets | One Brownian motion minus the loss describes the fit for every shape of the loss. The report on Theorem 2 was not kept. | [`exists_density_kmt`](Penalised/EmpiricalKMT.lean), [`zoom`](FixedBin/Zoom.lean) | [Proof](../note/fixed-bin/README.md#relative-accuracy-on-all-scales). The bound for near ties must be uniform in the drift. First case: finitely many regular targets. [`place_law`](CutLaw/Weak.lean) has one target and a loss that grows away from it. Missing are the joint law of the scores at the targets and the local motions, their independence, and a bound that keeps the fit near the targets. | XL | none |
| K6 | [fixed-bins](../entries/fixed-bins.md) §3, Theorem 3 | One rate exists if and only if $d_n/d_{2n}$ is bounded. | Nothing direct | [Note II](../note/fixed-bin/histogram-margin-rates.tex). | L | none |
| K7 | [fixed-bins](../entries/fixed-bins.md) §3 and §5, Theorem 5 | Prescribed orders and probabilities, and every law as a limit. The report was not kept. | Nothing direct | [Prescribed orders](../note/fixed-bin/README.md#prescribing-the-orders-together), [Note VI](../note/fixed-bin/histogram-universal-laws.tex). A smooth density is built in stages. | XL | K5 |
| K8 | [fixed-bins](../entries/fixed-bins.md) §1 | The regular case holds for almost every polynomial perturbation and on an open dense set in $C^1$, but not for the typical density in $H^1$. | Nothing direct | [Note I](../note/fixed-bin/histogram-curvature.tex): the area formula and a Baire argument. | L | none |

## On hold

The constants for CART, the constant for a price per bin and the bounds for $C$. Leave these alone unless asked.

| ID | Entry and section | Claim | Lean has | Missing | Size | Needs |
|---|---|---|---|---|---|---|
| T13 | [fitted-trees](../entries/fitted-trees.md) §5, **Lean, conditional** | CART in blocks costs at least 3.020 at any depth. Done from three numerical bounds, the hypothesis `Charges`. | [`any_depth`](DeepCut/Local.lean), [`local_blocks`](MiddleCut/Local.lean) and [`middle_half_sample`](MiddleCut/Sample.lean) for the step to samples | The three bounds: formula (1) of the [note](../notes/cart-two.md) and the sums. The sums are too large for the kernel, more than 10^10 evaluations, so a cheaper bound is needed first. Also the step to samples, from Brownian blocks to blocks of a sample, for two generations. | L | none |
| L21 | [width-and-price](../entries/width-and-price.md) §1, "About the minimum" | At a minimum of the loss, $P_d+2dP_{dd}=3\lambda\mu_d$ and $\partial_d(d\mu)\ge0$. The continuous derivatives of $P$ in the width and price are done. | [`width_deriv`, `binRate_continuous`](BestWidth/WidthDeriv.lean) | [Proof](../notes/knot-noise.md#a-test-at-a-possible-minimiser). Needs the loss and $\mu$ to be differentiable in the width, by a [change of the path law](../notes/knot-noise.md#smoothness-in-the-floor), for which nothing is in Lean. No error found on paper. **May be dropped**: it is only a filter for a numerical search. | L | none |
| W4 | [width-and-price](../entries/width-and-price.md) §1 | Pooling jumps, a given number of bins, local tests, the four-lattice bound. | See the [simpler problems](../notes/homogeneous-gap.md#simpler-problems-where-the-loss-is-larger) | Thread Z1, frozen. Low value. None of the parts is short (looked at in the notes only). The first step could be the inequality (PR) for [pooling downward jumps](../notes/knot-stein.md#the-cost-of-pooling-downward-jumps): Gaussian integration by parts for the winner of a finite menu, as in [`KnotIdentity`](HaarRisk/KnotIdentity.lean), then the residual of isotonic regression as a monotone Lipschitz map, then the limit to all cuts. | L | none |

Also on hold are the bounds in the next table that are marked so.

## Computer-assisted bounds

| Bound | Lean by a verified calculation? |
|---|---|
| On hold: blocks at least 3.020 (T13) | No in the present form. The child sum needs more than 10^10 evaluations. All the rest for Brownian blocks is in Lean, [`any_depth`](DeepCut/Local.lean). |
| Exclusion up to c = 1/12 (B13) | Perhaps. Needs an Airy estimate in Lean. |
| Full RMG at width 1/n, also when RMG chooses the number of bins (B11) | Perhaps. 114 checks with gamma tails. |
| On hold: 0.172709 < C < 0.238192 | No. The margin is 1.5e-7 and it uses five meshes. |
| On hold: sample-size factor 6.45 to 10.45; 0.034318 < c < 1.16475; K > 0.58871; price and width exclusions, and the range for the number of bins | No. They rest on the bounds for C or on similar searches. |
| On hold: three bins against two on the lattice ([note](../notes/knot-noise.md)) | Not inspected. Probably no. |
| On hold: CART on one long interval, 1.059 and 2.10 | No. Large grids. |

Lean already checks finite sums this way, with `decide +kernel` in [Adaptive.lean](HaarRisk/Adaptive.lean) and [Angular.lean](HaarRisk/Angular.lean).

## Simulation only

These are numerical evidence and cannot be Lean theorems as they stand.

* [oracle-loss](../entries/oracle-loss.md): C near 0.220, its 95% interval, C < 0.237763 with a stated error; c near 0.153; the sample factor 7.3; the constant near 0.84; the table of $E(r)$; how sharp the best sharing of edges is.
* [width-and-price](../entries/width-and-price.md): K at least 0.83; the lower bound 0.853543 at (1.9, 0); the RMG and BIC table; local repairs.
* [bin-number](../entries/bin-number.md): The gap values and tables at n = 1000; the slow convergence of the perfect correction; rounding and several splits; near-tie values; the factor 1.6 to 2.0 for jumps of fixed size; 0.93 for equal bins against hindsight.
* [fitted-trees](../entries/fitted-trees.md): All CART tables at finite n; the global fit against CART at price 2; the tables in M. The value 1.15 for one random cut is a numerical solution.
* [greedy](../entries/greedy.md): The constant near 0.29; the bound 2.9e-5 on the first harmonic; numbers of bins; pooled starts; spline pilots; the tables in M.
* [attainment](../entries/attainment.md): The spline benchmark; the table of ratios; averages of trees with jumps.
* [best-partition](../entries/best-partition.md): $\kappa$ near 0.52 and $v$ near 0.375.
* [freedom](../entries/freedom.md): the constants for menus of fractions; the ripple of halving; the excess near $0.5/q$; the rule at n = 2000.
* [regular](../entries/regular.md): the gains of hindsight and of the spline rule at finite n.
* [taut-string](../entries/taut-string.md): the constants of the string and of pilots made from it; the 2.6 percent; $M$ at least 0.73; all of §5.
* [regular](../entries/regular.md#aic-at-real-sample-sizes): the table for AIC, and the earlier run for cross-validation.

## Conjectures

* [best-partition](../entries/best-partition.md): the factor in $n^{4/15}M^{1/5}\int\theta^{4/5}$ tends to a constant; `NoJump` (Z3); the variance of the least loss has order $n^{-5/3}$.
* [fixed-bins](../entries/fixed-bins.md#open): a positive nonconstant analytic density has finitely many targets.
* [regular](../entries/regular.md#open): no rule matches hindsight to first order in $\gamma_n$ for every $f\in H^1$.
* [taut-string](../entries/taut-string.md): the string has at most $2G$ bins per unit; the shares in samples tend to one third and two thirds; averages over many pieces of the string have no bound as $B\to\infty$.
