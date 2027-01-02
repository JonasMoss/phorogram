# Open threads

*State of 1 January 2027. The verdicts were proposed by an AI agent and approved by Jonas. No human has
read the proofs behind them. The register was made from the 15 open issues, [HANDOFFS](HANDOFFS.md), the old table of
stragglers, and the sections on open questions in about 140 notes.*

**How to use this page.** Agents work only on threads under *Finish*. To change a verdict, name the thread,
for example "freeze F6" or "finish Z1". A question that is not here is not to be worked on. New questions get one row here.
Smaller questions stand only under *Open* in the [entries](oracle/entries). Row O14 covers them.

| Verdict | Meaning |
|---|---|
| **Finish** | Little work left, or the book needs it |
| **Done** | Was under *Finish*, and the question is settled. Agents do no more work on it unless asked |
| **Decide** | Jonas has to choose first |
| **State as open** | Goes in the list of open problems in the entry and the survey. No work now |
| **Freeze** | A half-built proof is kept, with a note on where to resume. No work now. The book states what is proved and the simulation |
| **Drop** | No further work, and not listed as an open problem. What is proved stays |

This page covers the oracle project and forests. [Splines](splines/README.md) and
[Cantor histograms](cantor/notes/cantor-histograms.md) are projects of their own.

## Finish

The numbers are names, not an order. F2 to F8 and F11 are settled and have moved to [Done](#done).

Every claim in the entries should be in Lean in the end, except perhaps bounds that rest on large numerical searches.
What is missing, and in which order to do it, is in the [Lean queue](oracle/lean/QUEUE.md). "Done" means that the result is settled, not that it is in Lean.

| | Question | How far | Why it matters | What is left |
|---|---|---|---|---|
| F1 | How do all the rules compare on the same samples? | **Simulation**, in pieces: [penalties](oracle/sim/lscount/README.md), [splines](oracle/entries/attainment.md#finite-samples-and-open-questions), [tree averaging](oracle/notes/practical-first-estimate.md), [CART](oracle/sim/cart/README.md), [forests](forest/README.md). Different densities and sample sizes | The one table every reader will look for. It covers three separate requests for simulations in the notes and in issue 8 | One paired study: equal bins with AIC and CV, the penalty of Rozenholc, Mildenberger and Gather, CART, taut string, pilot fits, forests, corrected AIC (F11), and the oracle as a lower limit. The set of densities for it is made: [benchmark](oracle/benchmark/README.md), frozen as version 1.0.1. No rule has been run on it yet. There is a [plan](oracle/comparison/README.md), waiting for approval |
| F9 | What was known before? | Every entry has a check: [rough densities](oracle/entries/roughness.md#earlier-work), [bins and penalties](literature/bins-and-penalties.md), [trees and hindsight](literature/trees-and-hindsight.md), [the taut string](literature/taut-string.md) and [the bin count](literature/irregular-count/README.md). Nothing contradicts a theorem of ours. Not found: $C$, the factor 3, and the constants for AIC and cross-validation. Known: the rate over classes with poles (Sart 2021), the law of the number of bins for the uniform density (Dwass 1974), the second order for kernel bandwidths (Grund, Hall and Marron 1994), $G$ for monotone densities, that the loss explodes below half the critical price (regression), and the law above that price for choosing variables. Later papers that cite the closest ones were searched too | Nothing can be called new without it | Two book chapters and some old papers, see [papers to fetch](literature/to-fetch.md) |
| F10 | Do the Lean statements say what we claim? | [Statements of the survey](oracle/lean/Survey/README.md) | Lean checks proofs, not statements | The folder has the main theorems, each with an example density. Jonas reads it |

## Done

| | Question | Answer | Why it matters | What is left |
|---|---|---|---|---|
| F2 | How much worse is AIC for equal bins than the best number of bins fixed in advance, in expected likelihood loss? | By half of the expected hindsight gain, so by one and a half gains against hindsight itself. **Lean**, over [all positive counts](oracle/notes/regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean), for a fixed nonconstant density on $[0,1]$ that is bounded away from zero and satisfies (S), with uniform mass $\frac1n$ mixed into the loss when a bin is empty. The same for [cross-validation in squared error](oracle/notes/regular-ranking.md#154-unconditional-squared-error-comparison-in-lean), with the constant $(1+3r)^{-1/2}$. [Checked](oracle/lean/RegularSecond/AIC/Example.lean) for $\frac12+x$. The limit is slow. **Simulation**: for $\frac12+x$ AIC still loses [1.2 gains](oracle/entries/regular.md#aic-at-real-sample-sizes) at $n=10^5$ | Completes the clearest result about a rule people use: in the limit, AIC loses half of what hindsight gains | Nothing. Jonas has still to review the survey |
| F3 | What is the limit law of the cuts and heights when the number of bins is fixed? | The highest point of Brownian motion minus the loss, see the [entry](oracle/entries/fixed-bins.md). **Lean** for the [regular limit law](oracle/entries/fixed-bins.md#1-the-regular-case) at a unique optimum (least squares and likelihood) and for the [degree-six example](oracle/entries/fixed-bins.md#4-two-rates-for-one-density). **Paper** for the rest: [Notes I to V](oracle/note/fixed-bin/README.md#files) are [AI-refereed](oracle/reviews/fixed-bin-referee.md), the report on Note VI and on several tied optima was not kept | The classical case, and the base for AIC with a fixed number of bins | Jonas has still to review the entry. Paper claims are K4 to K8 in the [queue](oracle/lean/QUEUE.md) |
| F4 | When does CART have the rate $n^{-2/3}$? | **Lean**. For positive nonconstant $C^1$ densities and cuts midway between observations, even the best pruning has the rate if and only if each bin must have width of order $n^{-1/3}$ or order $n^{2/3}$ observations ([entry](oracle/entries/fitted-trees.md#1-all-cuts), [survey](oracle/survey.md#fewer-cuts-on-offer)). The orders at smaller sizes are there too, except in two ranges (see O14) | A practical answer about CART. The lower bound for smaller leaves is asymptotic and says nothing at ordinary sample sizes. It is not advice to use a least leaf width: stopping on a least gain is [known](literature/trees-and-hindsight.md#does-anything-contradict-us) to reach the rate up to logarithms and adapts better | Nothing |
| F5 | Which smaller families of partitions avoid the logarithm? | **Lean**: [similar neighbours](oracle/entries/width-and-price.md#5-fewer-partitions), [balanced trees at a high price](oracle/entries/fitted-trees.md#a-high-price), and one prescribed cut per bin with its [critical price](oracle/entries/fitted-trees.md#3-how-high-must-the-price-be). **Paper**, [AI-refereed](oracle/reviews/allowed-bins-referee.md): the leading constants for [prescribed trees](oracle/note/priced-trees.pdf) | The constructive half of `width-and-price`, stated there in section 5 | Nothing |
| F6 | Does greedy splitting with known $f$ reach $n^{-2/3}$ from one single bin? | **Lean**: [yes](oracle/entries/greedy.md#1-the-rate-from-one-bin), for continuous densities with finitely many regular pieces. For growing on data and then pruning, the constant for $M$ random cuts is **Lean** ([`prune_constant`](oracle/lean/RandomCuts/PruneMain.lean)). Other parts of [that note](oracle/notes/grow-and-prune.md) are **Paper**, AI-refereed. Whether the constant is one number is O4. All densities in $H^1$ are in O14 | The main theorem of the [`greedy`](oracle/entries/greedy.md) entry | Nothing |
| F7 | Can one shift of the whole dyadic grid, chosen with hindsight, beat the bound for halving? | **Lean**, [`translated_haar`](oracle/lean/HaarRisk/TranslatedHaar.lean): [no](oracle/notes/translated-haar.md). The limiting constant is at least 0.685, the same floor as for a tree fixed in advance. Whether the best shift beats a fixed grid at all in the limit is open ([entry](oracle/entries/freedom.md#open)) | One line in the survey, with the warning that the limit is slow | Nothing |
| F8 | Are the proved bounds on $C$ and $c$ right? | Yes. **Lean**: $0.118<C<0.326$ ([entry](oracle/entries/oracle-loss.md#1-the-least-loss)). Sharper: **Computer-assisted**, AI-refereed: $0.172709<C<0.238192$ and $0.034318<c<1.16475$ ([first review](oracle/reviews/histogram-constants.md#independent-review-of-the-histogram-bounds), [upper bound on $C$](oracle/reviews/upper-constant-referee.md)) | The survey quotes these numbers | Nothing. No sharper bounds, see X1 |
| F11 | Can AIC choose the number of fitted bins as well as hindsight, with a correction computed from the sample? | Yes, to first order. **Lean** for [least squares at all widths](oracle/entries/bin-number.md#one-score-for-every-width). For [likelihood](oracle/entries/bin-number.md#4-likelihood) with cuts at observations, $w=\frac1n$ and $f(x)=\frac12+x$, **Lean**, with a pilot that knows that $f$ is linear | The generalized AIC in its cleanest form. Hindsight itself still loses to equal bins at small widths | A place in F1. Jonas has still to review the [entry](oracle/entries/bin-number.md) |

## Decide

| | Question | Situation | My suggestion |
|---|---|---|---|
| D1 | Are [forests](forest/README.md) a chapter? | Four theorems on paper, AI-refereed. The rest is not refereed. The pilot missed a fine ripple at $n=10^4$ | Yes, a short chapter with the four theorems, and forests in F1. No new theory |
| D4 | Merge the branch `codex/cart-packing`? | 103 commits. It raises the CART bound from 1.059 to about 2.10 and has a register of failed approaches | Merge, then freeze (Z2) |
| D5 | For which densities does the loss follow $n^{-2/3}J$, and is there a largest class? | One rule has the limit $CJ$ whenever $V_p(f^2)<\infty$ for some $p>\frac23$ (Lean). At $p=\frac23$ no rule has it for all (Lean). Now an entry, [How rough may the density be?](oracle/entries/roughness.md). Condition (A) is not necessary. For densities between two positive bounds the exact class before the data is [known](oracle/explore/which-densities.md#not-the-largest-class) (Paper). Open: after the data | Jonas chose the class $\mathcal F$ of [square.md](oracle/explore/square.md#the-class-mathcal-f) on 1 January 2027. One rule for all of it is in [Lean](oracle/lean/SquareRisk/Final.lean) and in the survey (Theorem 8.1). Left: the results marked Paper in the entry |
| D6 | What goes into version 2 of the [benchmark](oracle/benchmark/README.md), for kernels and splines? | There is a [draft plan](oracle/benchmark/v2/README.md). Most of its densities can be used. Missing: the loss of a smooth estimate, a reference like $V_n$ for pieces of degree 1 and 3, and densities for smoothness above 3, slopes at ends and logarithmic poles. By a scaling argument, [checked numerically](oracle/sim/pole_bandwidths.py), a pole $x^{-\beta}$ with $\beta\ge\frac14$ gives the exponent $\frac{1-2\beta}{1-\beta}$ to free bins and to kernels of any order with the best local bandwidths, and half of it to one bandwidth (**Conjecture**, literature not checked) | Review the plan, then build the eight problems marked *yes* |

## State as open

These are easy to state and look hard. [Section 9 of the survey](oracle/survey.md#nine-open-problems) has nine: O1, O4, O5, O6, O10, O12 from here, Z1, Z2 from *Freeze*, and one on the [pruned tree at poles](oracle/entries/roughness.md#open).

| | Question | What is known | Entry |
|---|---|---|---|
| O1 | Is the number of bins asymptotically normal for every $f\in H^1[0,1]$ that is constant on no interval? Is its variance at most $Cn$? | **Lean** for [tame densities](oracle/lean/TameBins/NormalAudit.lean), with flat pieces, zeros, jumps and poles. The variance divided by $n$ [need not converge](oracle/notes/variance-constant.md) (**Lean**). It is at least of order $n$: [**Lean**](oracle/entries/best-partition.md#3-how-random-the-number-is) if $f$ is smooth enough, **Paper** for all $H^1$ | `best-partition` |
| O2 | What is the best price per bin when $f$ has stationary points? | **Lean** for the loss near them and for scans of growing bins. The step to [selected cuts](oracle/notes/critical-optimum.md#from-scans-to-selected-cuts) is missing | `width-and-price` |
| O3 | What happens at least width $1/n$ with a price per bin? On which side of the jump is the usual penalty of Rozenholc, Mildenberger and Gather for squared error? | **Paper** in the local model: the bad side. At width $1/n$ the counts are not close to normal | `width-and-price` |
| O4 | Is the constant of plain greedy splitting really constant? | **Simulation**: a first harmonic is [at most about $3\cdot10^{-5}$](oracle/notes/greedy-profile-constancy.md) | [`greedy`](oracle/entries/greedy.md) |
| O5 | How fast does the cost of a tree with $q$ allowed split fractions approach that of free cuts? Which $q$ fractions are best? | **Lean**: [between](oracle/entries/freedom.md#3-cuts-at-a-few-fractions) $q^{-2}$ and $q^{-1/2}$ up to logarithms. [Simulation](oracle/notes/split-rate.md): near $q^{-1}$ | `freedom` |
| O6 | Are equally spaced allowed edges best at every density of edges, and does the cost decrease with that density? | **Lean**: best [to first order](oracle/entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data) for many edges. Twice as many edges cost strictly less ([`phi_double`](oracle/lean/GridGeneral/BestStrict.lean)) | `oracle-loss` |
| O7 | Can a rule match hindsight for equal bins for every $f\in H^1$, to second order? | **Lean** under the smoothness condition (S), which is [sharp for the spline rule](oracle/lean/RegularSecond/Counter/Failure.lean) | `regular` |
| O8 | What is the order of the unavoidable relative excess over an $H^1$ ball of radius $\rho$, as $\rho\to0$? | **Lean**: [at least of order $\rho^2$](oracle/entries/attainment.md#7-can-one-sample-size-work-for-a-whole-class), so positive for every ball. **Paper**, AI-refereed: [at most of order $\rho^{1/3}$](oracle/notes/uniformity.md), and larger lower bounds for some centres | `attainment` |
| O9 | Is there a rule that is sharp for densities with jumps and also good at $n\le10^6$? | **Lean**: [a sharp rule exists](oracle/entries/attainment.md#5-tails-and-jumps). A kernel pilot with one fixed width is not sharp. **Simulation**: with two jumps [tree averaging](oracle/entries/attainment.md#finite-samples-and-open-questions) costs 4 to 8 times the best fine-grid loss | `attainment` |
| O10 | At what rate does the scaled oracle loss converge? | Nothing | `oracle-loss` |
| O11 | Does a rule have to estimate the slope well to be sharp? | **Lean**: a consistent slope [is enough](oracle/lean/SlopeRule/Main.lean) (`slope_sharp`), and for slopes that are tight in $L^2$ it [is needed](oracle/lean/SlopeNeeded/Iff.lean) (`slope_iff`). For all slowly varying slopes: **Paper**, AI-refereed, [note](oracle/notes/slope-necessary.md) | `attainment` |
| O12 | What is the least worst case of a histogram rule over the monotone densities within $Bn^{-1/3}$ of $f$? Can one rule also have the constant $C$ at every fixed $f$? | **Lean**: $G$ is not the best among [sample rules with $O(n^{1/3})$ bins](oracle/entries/taut-string.md#3-compared-with-other-histograms). For all estimators the worst case is [at least $0.34\int(f\vert f'\vert)^{2/3}$](oracle/entries/taut-string.md#4-the-string-as-a-pilot), above $C$. **Simulation**: $0.73$ or more for any estimator and about $0.75$ or more for histograms, so it is not $G\approx0.664$. It is $0.885$ for the string | `taut-string` |
| O13 | Does the *risk* of `pmden` converge, and does it keep the constant of the taut string on the line? | With a given tube, **Lean** on $[0,1]$ and [on the line](oracle/entries/taut-string.md#1-the-constant). So is any radius chosen from the sample in the allowed range, [in probability](oracle/lean/TautString/AnyTube.lean) on $[0,1]$. The procedure of `pmden` on $[0,1]$, in probability: [**Paper**](oracle/notes/taut-string-tube.md) | `taut-string` |
| O14 | The smaller questions under *Open* in the entries. Examples: greedy splitting from one bin for every $f\in H^1$, all real cuts at least width near $\frac1n$, the perfect correction for likelihood at wider bins, the number of bins of the taut string | See there | all |

## Freeze

| | Question | How far | Why stop | Resume at |
|---|---|---|---|---|
| Z1 | Do equal bins beat the penalized best fit for every least width and price? That is, $K_*>C_{\rm fix}\approx0.8255$ | **Simulation** at 99 percent confidence. **Computer-assisted** $K_*>0.58871$ | The answer is known by simulation. The note has 184,000 words and the last steps are large computations | [Where to resume](oracle/notes/homogeneous-gap.md#where-to-resume) |
| Z2 | Does CART with cuts in the middle half lose to equal bins from one long interval? | **Lean** for [one split per block](oracle/entries/fitted-trees.md#5-cuts-in-the-middle-half-against-equal-bins), and **Lean, conditional** on three numerical bounds for any depth. From one interval the proved bound is about 2.10 (on `codex/cart-packing`) and 3 is needed. **Simulation**: above 3 | The branch lists many approaches that cannot reach 3. F4 answers the practical question | [Propagation note](oracle/notes/cart-propagation.md), and `cart-status.md` on the branch |
| Z3 | Does the bin count of a pilot match that of the oracle on finer grids? The missing step is (J), no jump at price zero | **Lean** for $G\le n^{22/51-\epsilon}$. **Lean, conditional** on (J) for $G\le n^{7/11-\epsilon}$ | More than ten equivalent forms of (J) are in Lean, and none has been settled. It concerns the number of bins, not the loss | [Where to resume](oracle/notes/ratio-one-general.md#where-to-resume) |
| Z4 | What is the constant in the count $n^{4/15}G^{1/5}$ between $n^{1/3}$ and $n^2$ cells? | The order is **Lean** for every positive nonuniform $f\in H^1[0,1]$. The constant is **Conjecture** | Close to Z3, and of interest only to the count chapter | [Pinned bridge criterion](oracle/notes/micro-bridge.md) |
| Z5 | Do the largest and smallest count agree on fine grids, and does the largest have the same order for all $f\in H^1$? | The order of the largest: **Lean** for every positive nonuniform $f\in H^1$ [with $M\le n^{3/4}$ or $M\ge Dn^2$ cells](oracle/entries/best-partition.md#5-edges-on-a-grid). In between, **Paper** for densities with finitely many sloped pieces. The ratio of the two: **Paper** near $M=n^2$ for linear densities | A question about ties | [What remains](oracle/notes/grid-subdivisions.md#what-remains) |
| Z6 | The rest of the regular-grid proofs in Lean, six items | **Paper**, checked by AI agents | Last in the [Lean queue](oracle/lean/QUEUE.md) | [Issue 18](https://github.com/JonasMoss/phorogram/issues/18) |
| Z7 | One paper proof not in Lean: the lower bound for infinite sets of split patterns | **Paper**, AI-refereed | Not worth proving, since no entry uses it. The rest of this row is now **Lean**: many allowed edges with [uneven gaps](oracle/entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data) ([`menu_order`](oracle/lean/MenuOrder/Menus.lean)), the pruning recursion ([`best_pruning`](oracle/lean/Patterns/Pruning.lean)), the upper bound for infinite sets ([`infinite_upper`](oracle/lean/Patterns/Infinite.lean)) and a fixed count with several cuts ([`factor_four`](oracle/lean/FactorFour/Main.lean)) | [Split patterns](oracle/notes/split-patterns.md#lean-work-remaining) |
| Z8 | How hard is it to compute the oracle for $f(x)=2x$ exactly? | **Paper**, not refereed | On hold since before the clean-up | [Ramp computation](oracle/notes/ramp-computation.md) |

## Drop

| | Question | Why |
|---|---|---|
| X1 | Sharper bounds on $C$ and $c$ after F8, and proved values of $\kappa$ and $v$ | The simulated values are good enough for every use we have |
| X2 | Floating-point guarantees ([issue 17](https://github.com/JonasMoss/phorogram/issues/17)) | A different project |
| X3 | Other losses and fitting powers across all widths | [Theorem 2](oracle/entries/width-and-price.md#2-the-jump-at-the-critical-price) already covers all fitting and evaluation powers at the critical price |
| X4 | A rule that drops single cuts from a cheap fit | Answered: [the natural rule fails](oracle/notes/drop-cuts.md). Perfect dropping works, but any dense set of cuts would do |
| X5 | Whether the count constant at a finite bandwidth is [strictly larger](oracle/notes/strict-excess.md) | Nothing depends on it |
| X6 | A better use of the taut string: the shortcut for $k$, averages, flat stretches | [Pilot fits](oracle/notes/knot-density-slope.md#6-open) do at least as well |
| X7 | Conditions on bumps for $M=2,3,4$ random candidates, and $M$ growing with $n$ | Edge cases of a rule nobody uses |
| X8 | Edge cases for counts, contents and ties: infinitely many poles or modes, wild tails, named densities, all fixed $n$ | The tame case is in Lean. The entry can name the excluded cases in one sentence |
| X9 | The [critical window](oracle/notes/free-cuts.md#8-the-critical-window-conjecture) near the uniform density | A side question |
| X10 | How accurate a pilot must be, beyond the present theorems | [Parked already](oracle/notes/implied-pilots.md) |
| X11 | Finer questions about exact AIC: smoothed likelihood at tiny widths, the set of $c$ where the largest count wins, joint limits | The main theorem and its limits are clear without them |
| X12 | Second-order details for equal bins: sharp tail conditions, exact rates, values in $H^s$ for $1<s<\frac32$ | O7 is the question worth stating |
| X13 | Deciding when a new split pattern helps, for arbitrary sets of patterns | The finite case of Theorem 10 is in Lean |

## Already solved, but some text still says open

Each needs a small edit in the old text. Do it when the entry is written.

| Text | What it says | What is true |
|---|---|---|
| [Issue 12](https://github.com/JonasMoss/phorogram/issues/12) | "The theorem for samples" is a conjecture | **Lean** for a price per bin ([Theorem 2](oracle/entries/width-and-price.md#2-the-jump-at-the-critical-price)). The question about single cuts is answered too (X4) |
| [Issue 8](https://github.com/JonasMoss/phorogram/issues/8) | Asks whether a finite information rate can attain the oracle | **Lean**: [no](oracle/entries/freedom.md#1-nats) |
| [Issue 39](https://github.com/JonasMoss/phorogram/issues/39) | First priority is a check of (22) | [Done](oracle/reviews/histogram-constants.md#independent-review-of-the-histogram-bounds) by an AI agent. Nothing is left |

## The issues

Nothing has been changed on GitHub.

| Issue | Proposal |
|---|---|
| [1](https://github.com/JonasMoss/phorogram/issues/1), [2](https://github.com/JonasMoss/phorogram/issues/2) | Close. The results are in `oracle-loss`. What is left is O1, Z4, Z5 |
| [3](https://github.com/JonasMoss/phorogram/issues/3) | Keep, widened to F9 |
| [5](https://github.com/JonasMoss/phorogram/issues/5) | Close. O1, O6, Z3 to Z5 |
| [8](https://github.com/JonasMoss/phorogram/issues/8) | Close. F1, F7, Z7 |
| [11](https://github.com/JonasMoss/phorogram/issues/11) | Close. O5, Z7, X13 |
| [12](https://github.com/JonasMoss/phorogram/issues/12) | Close. F5, O3, Z1, X3, X4 |
| [13](https://github.com/JonasMoss/phorogram/issues/13) | Close. F4, F6, O4, Z2, X6, X7 |
| [14](https://github.com/JonasMoss/phorogram/issues/14) | Wait for D1 |
| [15](https://github.com/JonasMoss/phorogram/issues/15), [18](https://github.com/JonasMoss/phorogram/issues/18), [19](https://github.com/JonasMoss/phorogram/issues/19) | Close 15 and 19. Keep 18 as the list for Z6. F2, F9, F10, O7, X12 |
| [16](https://github.com/JonasMoss/phorogram/issues/16) | Close. Z8 |
| [17](https://github.com/JonasMoss/phorogram/issues/17) | Close. X2 |
| [39](https://github.com/JonasMoss/phorogram/issues/39) | Close. F8 is done |
