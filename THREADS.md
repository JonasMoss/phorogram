# Open threads

*State of 31 December 2026. The verdicts were proposed by an AI agent and approved by Jonas. No human has
read the proofs behind them. The register was made from the 15 open issues, [HANDOFFS](HANDOFFS.md), the old table of
stragglers, and the sections on open questions in about 140 notes.*

**How to use this page.** Agents work only on threads under *Finish*. To change a verdict, name the thread,
for example "freeze F6" or "finish Z1". A question that is not here is not to be worked on. New questions get one row here.

| Verdict | Meaning |
|---|---|
| **Finish** | Little work left, or the book needs it |
| **Decide** | Jonas has to choose first |
| **State as open** | Goes in the list of open problems in the entry and the survey. No work now |
| **Freeze** | A half-built proof is kept, with a note on where to resume. No work now. The book states what is proved and the simulation |
| **Drop** | No further work, and not listed as an open problem. What is proved stays |

This page covers the oracle project and forests. [Splines](splines/README.md) and
[Cantor histograms](cantor/notes/cantor-histograms.md) are projects of their own.

## Finish

The numbers are names, not an order. F3 to F8 are referee jobs that need only paper and can run at the same time.
F2 is done: it is proved in Lean and stated in the [survey](oracle/survey.md).

Every claim in the entries should be in Lean in the end, except perhaps bounds that rest on large numerical searches.
What is missing, and in which order to do it, is in the [Lean queue](oracle/lean/QUEUE.md). "Done" below means that the result is settled, not that it is in Lean.

| | Question | How far | Why it matters | What is left |
|---|---|---|---|---|
| F1 | How do all the rules compare on the same samples? | **Simulation**, in pieces: [penalties](oracle/sim/lscount/README.md), [splines](oracle/entries/attainment.md#finite-samples-and-open-questions), [tree averaging](oracle/notes/practical-first-estimate.md), [CART](oracle/sim/cart/README.md), [forests](forest/README.md). Different densities and sample sizes | The one table every reader will look for. It covers three separate requests for simulations in the notes and in issue 8 | One paired study: equal bins with AIC and CV, the penalty of Rozenholc, Mildenberger and Gather, CART, taut string, pilot fits, forests, corrected AIC (F11), and the oracle as a lower limit |
| F2 | How much worse is AIC for equal bins than the best number of bins fixed in advance, in expected likelihood loss? | By half of the expected hindsight gain, so by one and a half gains against hindsight itself. **Lean**, over [all positive counts](oracle/notes/regular-ranking.md#1515-the-expected-likelihood-cost-over-all-counts-in-lean), for a fixed nonconstant density on $[0,1]$ that is bounded away from zero and satisfies (S), with uniform mass $\frac1n$ mixed into the loss when a bin is empty. The same for [cross-validation in squared error](oracle/notes/regular-ranking.md#154-unconditional-squared-error-comparison-in-lean), with the constant $(1+3r)^{-1/2}$. [Checked](oracle/lean/RegularSecond/AIC/Example.lean) for $\frac12+x$. The limit is slow. **Simulation**: for $\frac12+x$ AIC still loses [1.2 gains](oracle/survey.md#what-the-numbers-mean-in-practice) at $n=10^5$ | Completes the clearest result about a rule people use: in the limit, AIC loses half of what hindsight gains | Done. In the [survey](oracle/survey.md#equal-bins-aic-and-hindsight), awaiting review by Jonas |
| F3 | What is the limit law of the cuts and heights when the number of bins is fixed? | **Paper**, [AI-refereed](oracle/reviews/fixed-bin-referee.md): [Notes I to VI](oracle/note/fixed-bin/README.md#where-to-resume). **Lean** for the [regular limit law](oracle/note/fixed-bin/README.md#the-regular-limit-in-lean) at a unique optimum (least squares and likelihood) and for the degree-six example | The classical case, and the base for AIC with a fixed number of bins | Done |
| F4 | When does CART have the rate $n^{-2/3}$? | That the floor is enough, and that it is needed: **Lean**. In full: for positive nonconstant $C^1$ densities and cuts midway between observations, even the best pruning has the rate only if each leaf must have width of order $n^{-1/3}$ or order $n^{2/3}$ observations ([entry](oracle/entries/fitted-trees.md#1-all-cuts), [draft](oracle/note/cart-width.pdf)). Two companions, on [global fits](oracle/note/adaptive-trees.pdf) and [all real cuts](oracle/note/cart-limits.pdf) | A practical answer about CART. The lower bound for smaller leaves is asymptotic and says nothing at ordinary sample sizes. It is not advice to use a least leaf width: stopping on a least gain is [known](literature/trees-and-hindsight.md#does-anything-contradict-us) to reach the rate up to logarithms and adapts better | Done |
| F5 | Which smaller families of partitions avoid the logarithm? | **Lean**: [similar neighbours](oracle/notes/allowed-bins.md). **Paper**, [AI-refereed](oracle/reviews/allowed-bins-referee.md): [prescribed trees](oracle/note/priced-trees.pdf) | The constructive half of `width-and-price`, stated there in section 5 | Done |
| F6 | Does greedy splitting with known $f$ reach $n^{-2/3}$ from one single bin? | **Lean**: [yes](oracle/entries/greedy.md#1-the-rate-from-one-bin), for continuous densities with finitely many tame pieces. [Grow and prune](oracle/notes/grow-and-prune.md) is **Paper**, AI-refereed. The formula with a phase (Theorem 3) is conditional on drafts | The main theorem of the [`greedy`](oracle/entries/greedy.md) entry | Done |
| F7 | Can one shift of the whole dyadic grid, chosen with hindsight, beat the bound for halving? | **Lean**, [`translated_haar`](oracle/lean/HaarRisk/TranslatedHaar.lean): [no](oracle/notes/translated-haar.md). The limiting constant stays above 0.686, the same floor as for a tree fixed in advance | One line in the survey, with the warning that the limit is slow | Done |
| F8 | Are the proved bounds on $C$ and $c$ right? | Yes. **Computer-assisted**, AI-refereed: $0.172709<C<0.238192$ and $0.034318<c<1.16475$ ([first review](oracle/reviews/histogram-constants.md#independent-review-of-the-histogram-bounds), [upper bound on $C$](oracle/reviews/upper-constant-referee.md)) | The survey quotes these numbers | Done. No sharper bounds, see X1 |
| F9 | What was known before? | Every entry has a check: [bins and penalties](literature/bins-and-penalties.md), [trees and hindsight](literature/trees-and-hindsight.md), [the taut string](literature/taut-string.md) and [the bin count](literature/irregular-count/README.md). Nothing contradicts a theorem of ours. Not found: $C$, the factor 3, and the constants for AIC and cross-validation. Known: $G$ for monotone densities, and that the loss explodes below half the critical price (regression) | Nothing can be called new without it | Later papers that cite the closest ones. Then the rest of the [papers to fetch](literature/to-fetch.md) |
| F10 | Do the Lean statements say what we claim? | [A start](oracle/lean/StatementAudit.lean) | Lean checks proofs, not statements | `Survey.lean`, with one example density per theorem. Jonas reads that one file |
| F11 | Can AIC choose the number of fitted bins as well as hindsight, with a correction computed from the sample? | Yes, to first order. **Lean** for [least squares at all widths](oracle/entries/bin-number.md#one-score-for-every-width). For [likelihood](oracle/entries/bin-number.md#4-likelihood) with cuts at observations, $w=\frac1n$ and $f(x)=\frac12+x$, **Lean**, with a pilot that knows that $f$ is linear | The generalized AIC in its cleanest form. Hindsight itself still loses to equal bins at small widths | The [entry](oracle/entries/bin-number.md) is written and awaits review by Jonas. Left: a place in F1. No new theorems |

## Decide

| | Question | Situation | My suggestion |
|---|---|---|---|
| D1 | Are [forests](forest/README.md) a chapter? | Four theorems on paper, AI-refereed. The rest is not refereed. The pilot missed a fine ripple at $n=10^4$ | Yes, a short chapter with the four theorems, and forests in F1. No new theory |
| D4 | Merge the branch `codex/cart-packing`? | 103 commits. It raises the CART bound from 1.059 to about 2.10 and has a register of failed approaches | Merge, then freeze (Z2) |

## State as open

These are easy to state and look hard. They suit the last section of the survey.

| | Question | What is known | Entry |
|---|---|---|---|
| O1 | Is the number of bins asymptotically normal for every $f\in H^1[0,1]$ that is constant on no interval? Is its variance at most $Cn$? | **Lean** for [tame densities](oracle/lean/TameBins/NormalAudit.lean), with flat pieces, zeros, jumps and poles. The variance divided by $n$ [need not converge](oracle/notes/variance-constant.md) (**Lean**) | `fluctuations` |
| O2 | What is the best price per bin when $f$ has stationary points? | **Lean** for the loss near them and for scans of growing bins. The step to [selected cuts](oracle/notes/critical-optimum.md#from-scans-to-selected-cuts) is missing | `width-and-price` |
| O3 | What happens at least width $1/n$ with a price per bin? On which side of the jump is the usual penalty of Rozenholc, Mildenberger and Gather for squared error? | **Paper** in the local model: the bad side. At width $1/n$ the counts are not close to normal | `width-and-price` |
| O4 | Is the constant of plain greedy splitting really constant? | **Simulation**: a first harmonic is [at most about $3\cdot10^{-5}$](oracle/notes/greedy-profile-constancy.md) | [`greedy`](oracle/entries/greedy.md) |
| O5 | How fast does the cost of a tree with $q$ allowed split fractions approach that of free cuts? Which $q$ fractions are best? | **Lean**: between $q^{-2}$ and $q^{-1/2}$ up to logarithms. [Simulation](oracle/notes/split-rate.md): near $q^{-1}$ | `split-trees` |
| O6 | Are equally spaced allowed edges best at every density of edges, and does the cost decrease with that density? | **Lean**: best [to first order](oracle/entries/oracle-loss.md#3-allowed-edges-fixed-before-the-data) for many edges | `oracle-loss` |
| O7 | Can a rule match hindsight for equal bins for every $f\in H^1$, to second order? | **Lean** under the smoothness condition (S), which is [sharp for the spline rule](oracle/lean/RegularSecond/Counter/Failure.lean) | `regular` |
| O8 | How large is the unavoidable loss over a small $H^1$ ball? | **Lean**: [positive for every ball](oracle/entries/attainment.md#7-can-one-sample-size-work-for-a-whole-class) | `attainment` |
| O9 | Is there a rule that is sharp for densities with jumps and also good at $n\le10^6$? | **Lean**: a sharp rule exists. **Simulation**: with two jumps [tree averaging](oracle/entries/attainment.md#finite-samples-and-open-questions) costs 4 to 8 times the best fine-grid loss | `attainment` |
| O10 | At what rate does the scaled oracle loss converge? | Nothing | `oracle-loss` |
| O11 | Does a rule have to estimate the slope well to be sharp? | A [heuristic](oracle/notes/knot-density-slope.md) says yes | `attainment` |
| O12 | What is the least worst case of a histogram rule over the monotone densities within $Bn^{-1/3}$ of $f$? Can one rule also have the constant $C$ at every fixed $f$? | **Lean**: $G$ is not the best among [sample rules with $O(n^{1/3})$ bins](oracle/entries/taut-string.md#3-compared-with-other-histograms). For all estimators the worst case is [at least $0.34\int(f\vert f'\vert)^{2/3}$](oracle/entries/taut-string.md#4-the-string-as-a-pilot), above $C$. **Simulation**: $0.73$ or more for any estimator and about $0.75$ or more for histograms, so it is not $G\approx0.664$. It is $0.885$ for the string | `taut-string` |
| O13 | Does the *risk* of `pmden` converge, and does it keep the constant of the taut string on the line? | With a given tube, **Lean** on $[0,1]$ and **Paper** [on the line](oracle/notes/taut-string-line.md). The procedure of `pmden` on $[0,1]$, in probability: [**Paper**](oracle/notes/taut-string-tube.md) | `taut-string` |

## Freeze

| | Question | How far | Why stop | Resume at |
|---|---|---|---|---|
| Z1 | Do equal bins beat the penalized best fit for every least width and price? That is, $K_*>C_{\rm fix}\approx0.8255$ | **Simulation** at 99 percent confidence. **Computer-assisted** $K_*>0.58871$ | The answer is known by simulation. The note has 184,000 words and the last steps are large computations | [Where to resume](oracle/notes/homogeneous-gap.md#where-to-resume) |
| Z2 | Does CART with cuts in the middle half lose to equal bins from one long interval? | **Lean** for one split per block. From one interval the proved bound is about 2.10 (on `codex/cart-packing`) and 3 is needed. **Simulation**: above 3 | The branch lists many approaches that cannot reach 3. F4 answers the practical question | [Propagation note](oracle/notes/cart-propagation.md), and `cart-status.md` on the branch |
| Z3 | Does the bin count of a pilot match that of the oracle on finer grids? The missing step is (J), no jump at price zero | **Lean** for $G\le n^{22/51-\epsilon}$. **Lean, conditional** on (J) for $G\le n^{7/11-\epsilon}$ | More than ten equivalent forms of (J) are in Lean, and none has been settled. It concerns the number of bins, not the loss | [Where to resume](oracle/notes/ratio-one-general.md#where-to-resume) |
| Z4 | What is the constant in the count $n^{4/15}G^{1/5}$ between $n^{1/3}$ and $n^2$ cells? | The order is **Lean** for every positive nonuniform $f\in H^1[0,1]$. The constant is **Conjecture** | Close to Z3, and of interest only to the count chapter | [Pinned bridge criterion](oracle/notes/micro-bridge.md) |
| Z5 | Do the largest and smallest count agree on fine grids, and does the largest have the same order for all $f\in H^1$? | **Paper** for piecewise sloped densities (order) and near $G=n^2$ for linear ones (ratio) | A question about ties | [What remains](oracle/notes/grid-subdivisions.md#what-remains) |
| Z6 | The rest of the regular-grid proofs in Lean, six items | **Paper**, checked by AI agents | Last in the [Lean queue](oracle/lean/QUEUE.md) | [Issue 18](https://github.com/JonasMoss/phorogram/issues/18) |
| Z7 | Other paper proofs not in Lean: many allowed edges that are not an equal grid, and the lower bound for infinite split menus | **Paper**, most refereed by AI agents | The pruning recursion ([`best_pruning`](oracle/lean/Patterns/Pruning.lean)), the upper bound for infinite menus ([`infinite_upper`](oracle/lean/Patterns/Infinite.lean)) and a fixed count with several cuts ([`factor_four`](oracle/lean/FactorFour/Main.lean)) are **Lean**. The lower bound for infinite menus is not worth proving, since no entry uses it. Many edges: in the [Lean queue](oracle/lean/QUEUE.md) | [Many edges](oracle/notes/many-knots-rate.md), [split patterns](oracle/notes/split-patterns.md#lean-work-remaining) |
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
| X13 | Deciding when a new split pattern helps, for arbitrary menus | The finite case of Theorem 10 is in Lean |

## Already solved, but some text still says open

Each needs a small edit in the old text. Do it when the entry is written.

| Text | What it says | What is true |
|---|---|---|
| [`handoff.md`](oracle/notes/handoff.md), [`fine-grid-counts.md`](oracle/notes/fine-grid-counts.md), [`grid-general.md`](oracle/notes/grid-general.md), [`grid-middle-lean-plan.md`](oracle/notes/grid-middle-lean-plan.md) | The order of the count is open for $n^{8/9}\ll G\ll n^2$, or known only up to a logarithm | **Lean** for all grids ([`grid_count_full`](oracle/lean/GridH1/FullCount.lean)) |
| [`recursive-phase.md`](oracle/notes/recursive-phase.md) | Strict improvement from a larger menu, and the cycle for midpoints, lack formal proofs | **Lean** ([MenuStrict](oracle/lean/MenuStrict.lean), [Halving](oracle/lean/Halving.lean)) |
| [`normal-limit-lean.md`](oracle/notes/normal-limit-lean.md) | `ArmSmall` and `FlatCompare` are open | **Lean** ([NormalLimitAll](oracle/lean/TameBins/NormalLimitAll.lean), [FlatTheorem](oracle/lean/TameBins/FlatTheorem.lean)) |
| [`score-knots.md`](oracle/notes/score-knots.md) | Hypothesis (H) is open | **Lean** ([`phi_limit`](oracle/lean/PhiFinite/LawFinal.lean)) |
| [Issue 12](https://github.com/JonasMoss/phorogram/issues/12) | "The theorem for samples" is a conjecture | **Lean** for a price per bin ([Theorem 2](oracle/entries/width-and-price.md#2-the-jump-at-the-critical-price)). The question about single cuts is answered too (X4) |
| [Issue 8](https://github.com/JonasMoss/phorogram/issues/8) | Asks whether a finite information rate can attain the oracle | **Lean**: [no](oracle/notes/finite-rate-gap.md) |
| [Issue 39](https://github.com/JonasMoss/phorogram/issues/39) | First priority is a check of (22) | [Done](oracle/reviews/histogram-constants.md#independent-review-of-the-histogram-bounds) by an AI agent. What is left is F8 |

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
| [39](https://github.com/JonasMoss/phorogram/issues/39) | Close after F8 |
