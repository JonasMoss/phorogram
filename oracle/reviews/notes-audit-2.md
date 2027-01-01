# Which notes still serve a purpose

*By an AI agent, 1 January 2027. No human has read this.*

`oracle/notes` had 354 notes with 1,466,879 words (commit `bfec2986`). It now has 338 notes with 1,288,914 words. 16 of these notes are deleted, and one more in `wip/`. The [ledger](../ledger.tsv) says where the content of each went.

## How the comparison was made

* Statements opened in Lean and compared with the notes, hypotheses included: `sharp_oracle_risk`, `oracle_count_ae`, `oracle_contents_ae`, `pilot_count_ae`, `oracle_sharp_count`, `gapLaw_tame`, `normalLimit_tame`, `line_count_law`, `count_clt_smooth`, `variance_lower`, `grid_count_full`, `grid_count_order`, `grid_quadratic_order`, `menu_excess`, `menu_upper`, `string_slope_consistent`, `translated_haar`, `smoothLargeGap`.
* In all other rows the third column repeats what the note or its entry says about Lean. That the names exist was checked.
* Deleted notes and the parts that were cut were read before they went. Of most notes marked "keep" only the top was read.
* No Lean file was built. "Nothing" in the fourth column means that no claim of a theorem is missing. Simulations and remarks may be.
* Not inspected, by decision: CART, the constant for a price with a least bin width, and the value of $C$.

## The notes by entry

### oracle-loss (17 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [sharp-risk-lean](../notes/sharp-risk-lean.md) | sharp loss of the oracle on $[0,1]$ | yes, `sharp_oracle_risk` | nothing | keep: the one proof, others cite its steps |
| [sharp-honest-oracle](../notes/sharp-honest-oracle.md) | the same with Brownian motion | yes, `sharp_oracle_risk` | each start of a block, merging short bins | keep: cited by other proofs |
| [any-knots](../notes/any-knots.md) | any fine set of knots | yes for sections 1 and 2 | the median and IQR stay bounded | keep, short |
| [bin-budget](../notes/bin-budget.md) | loss with a bin budget | yes, see its status | see its status | cut |
| [threshold](../notes/threshold.md) | how many bins are enough | yes, `bin_threshold`, `threshold_iff` | nothing but remarks | **cut next** |
| [many-knots-rate](../notes/many-knots-rate.md) | excess loss with many allowed knots | order: yes, `menu_excess`, `menu_upper` | constant depends only on $Q$, one variable for all $d$-fine sets | cut, upper proof kept |
| [grid-excess-upper](../notes/grid-excess-upper.md) | order $1/G$ for $G\ge n$ | order: yes, `menu_upper` | constant depends only on $Q$, measurability | keep |
| [mesh-excess](../notes/mesh-excess.md) | excess of a mesh, order $r^{-1/2}$ | yes, `mesh_excess_upper`, `mesh_excess_lower` | explicit constant in Theorem 1 | can be cut, see below |
| [phi-law-finite](../notes/phi-law-finite.md), [price-law-lean](../notes/price-law-lean.md) | limit laws for meshes and prices | yes, `phi_limit`, `lawC_pos`, `exists_priceLaw` | nothing | cut |
| [uneven-menus](../notes/uneven-menus.md) | equal spacing is best among menus | on a mesh, `menu_gap` | real points, Brownian motion, Corollaries 2 and 4 | keep |
| [placement](../notes/placement.md) | where to put grid points | sections 4 and 5 | heuristics, stress test of pilots | keep |
| [score-knots](../notes/score-knots.md) | knots placed by an estimated score | Theorems 1 and 11 and marked parts | the rest | keep |
| [parabolic-excursions](../notes/parabolic-excursions.md) | Airy formula and bounds for $C$ | not compared | value of $C$ | not touched |
| [brownian-constant](../notes/brownian-constant.md), [constant-c](../notes/constant-c.md), [limit-constants](../notes/limit-constants.md) | value of $C$ and related constants | not compared | - | not touched |

### best-partition (91 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [sharp-count-lean](../notes/sharp-count-lean.md) | sharp count and contents on $[0,1]$ | yes, `oracle_sharp_count`, `cv_sharp_count` | nothing | cut: the one proof |
| [almost-sure-lean](../notes/almost-sure-lean.md) | the same almost surely | yes, `oracle_count_ae`, `oracle_contents_ae`, `pilot_count_ae` | nothing | cut |
| [tame-almost-sure](../notes/tame-almost-sure.md) | the same for tame densities | yes, `tame_total_ae`, `tame_contents_ae` | nothing | cut |
| [one-formula](../notes/one-formula.md), [contents-proof](../notes/contents-proof.md) | count and contents for tame densities | yes, `total_law`, `tame_contents_ae` | nothing | cut |
| [contents-tame](../notes/contents-tame.md) | contents for tame densities, other proof | main result yes | Lemma 11 and side results | keep |
| [flat-rayleigh](../notes/flat-rayleigh.md) | flat intervals | yes, `flat_limit`, `flat_compare` | nothing | cut |
| [sparse-lean](../notes/sparse-lean.md) | greedy rule far out | yes, `sparse_law` | simulations | cut |
| [clt-lean](../notes/clt-lean.md) | variance and normal limit, smooth densities | yes, `count_clt_smooth`, `variance_lower` | nothing | rewritten, three notes in one |
| [normal-limit](../notes/normal-limit.md), [tame-variance-soft](../notes/tame-variance-soft.md) | normal limit for tame densities | yes, `normalLimit_tame` | Theorem 2 and Proposition 3 of normal-limit | keep |
| [variance-clt](../notes/variance-clt.md), [variance-general](../notes/variance-general.md), [variance-h1](../notes/variance-h1.md), [variance-all](../notes/variance-all.md), [variance-tails](../notes/variance-tails.md), [variance-one-point](../notes/variance-one-point.md), [unbounded-densities](../notes/unbounded-densities.md) | normal limit under weaker conditions | only the tame case | the wider classes | keep |
| [variance-constant](../notes/variance-constant.md), [cantor-lean](../notes/cantor-lean.md) | two limits for one density | yes, `twoVariances`, `noVarianceLimit`, `two_limits` | $|f'|\le\eta$ | cut |
| [gap-lean](../notes/gap-lean.md), [gap-smooth](../notes/gap-smooth.md) | greatest minus least count | yes, `gapLaw_tame` and the theorems of gap-smooth section 6 | nothing | keep, short |
| [count-gap](../notes/count-gap.md) | the same, first proof | Theorem 1, `gapLaw_tame` | Theorem 2, visible bins, Proposition 3 | keep |
| [smooth-gap-lean](../notes/smooth-gap-lean.md), [notched-density](../notes/notched-density.md) | large gaps | yes, `smoothLargeGap`, `exists_density_large_gap` | nothing | keep: the one proof of each |
| [free-cuts](../notes/free-cuts.md), [ties](../notes/ties.md) | when best histograms are not unique | parts, `ties_exist` | most of both | keep |
| [unique](../notes/unique.md), [unique-ends](../notes/unique-ends.md), [unique-poles](../notes/unique-poles.md) | uniqueness | `one_histogram`, `one_list`, `ramp_unique` | Theorem 3 of unique, all of unique-poles | keep |
| [borel-law](../notes/borel-law.md) | Borel law, linear density | yes, `oracle_contents_ae` | sections 8 and 9 | blocked: others use sections 3 to 7 |
| [mean-constant](../notes/mean-constant.md), [general-densities](../notes/general-densities.md), [limit-theorem](../notes/limit-theorem.md) | sharp count, weaker conditions | for $H^1[0,1]$ and the line with monotone tails | conditions (M), (S), (T) | blocked: others use the lemmas |
| [tolerance](../notes/tolerance.md), [tolerance-general](../notes/tolerance-general.md), [tolerance-extension](../notes/tolerance-extension.md) | fits within a tolerance | parts of the first two, see their status | the third, and the constants | keep |
| [limit-law](../notes/limit-law.md), [tube-scaling](../notes/tube-scaling.md), [attainment](../notes/attainment.md), [one-rule](../notes/one-rule.md), [asymmetric-kernels](../notes/asymmetric-kernels.md), [pilot-tail-upper](../notes/pilot-tail-upper.md) | count and contents for pilots | only for $\|g-f\|=o(n^{-1/3})$, `pilot_count_ae` | wide bandwidths | keep |
| [step-counts](../notes/step-counts.md) | step densities | upper bound, uniform density | the rest | keep |
| [compact-h1-counts](../notes/compact-h1-counts.md), [heavy-tail-counts](../notes/heavy-tail-counts.md), [tail-criterion](../notes/tail-criterion.md), [tail-order-criterion](../notes/tail-order-criterion.md) | order of the count, tails | `line_count_law` for monotone tails | the criteria | keep |
| [count-upper-gap](../notes/count-upper-gap.md) | least count on every grid | yes, `grid_count_full` | nothing | keep: the one proof |
| [grid-general](../notes/grid-general.md) | risk and count on grids | Theorems A and B, and more, see its status | the rest | cut |
| [grid-law](../notes/grid-law.md) | count on critical grids | `grid_critical_count`, order of the means | the rest | keep |
| [grid-quadratic](../notes/grid-quadratic.md) | $G\ge Dn^2$ | order yes | the kink | keep |
| [grid-pilots](../notes/grid-pilots.md) | count of a pilot on grids | Theorems 1 and 2(b), Corollary 3, 2(a) for $f>0$ | the rest | keep |
| [fine-grid-counts](../notes/fine-grid-counts.md), [grid-middle](../notes/grid-middle.md), [grid-four-thirds](../notes/grid-four-thirds.md) | order of the count on fine grids | least count of the oracle, `grid_count_full` | greatest count, pilots | keep |
| [ratio-one-general](../notes/ratio-one-general.md), [ratio-one](../notes/ratio-one.md) | pilot and oracle have equally many bins on grids | parts, see the top of ratio-one-general | the rest | keep: cited by 1611 Lean files |
| [grid-count-conjecture](../notes/grid-count-conjecture.md), [grid-phase](../notes/grid-phase.md), [grid-ties](../notes/grid-ties.md), [grid-subdivisions](../notes/grid-subdivisions.md), [grid-ratio-upper](../notes/grid-ratio-upper.md), [grid-gap](../notes/grid-gap.md), [gap-chain](../notes/gap-chain.md), [intermediate-transfer](../notes/intermediate-transfer.md), [linear-cv-grid](../notes/linear-cv-grid.md), [normal-grid-count](../notes/normal-grid-count.md), [pilot-intermediate](../notes/pilot-intermediate.md), [pilot-second](../notes/pilot-second.md), [poisson-transition](../notes/poisson-transition.md), [ratio-intermediate](../notes/ratio-intermediate.md), [renewal-fifth](../notes/renewal-fifth.md), [renewal-transfer](../notes/renewal-transfer.md), [return-branch](../notes/return-branch.md), [tube-arithmetic](../notes/tube-arithmetic.md), [tube-chain](../notes/tube-chain.md), [tube-drift](../notes/tube-drift.md) | counts near the second grid transition | single lemmas only | nearly all | keep |
| [constant-audit](../notes/constant-audit.md), [constant-bridge](../notes/constant-bridge.md), [count-short-tail](../notes/count-short-tail.md), [micro-bridge](../notes/micro-bridge.md), [micro-excursions](../notes/micro-excursions.md), [micro-locality](../notes/micro-locality.md), [strict-excess](../notes/strict-excess.md), [local-model](../notes/local-model.md), [phi-values](../notes/phi-values.md) | values of $\kappa$, $v$ and $\Phi$ | no | all, mostly simulation or drafts | keep |
| [count-law](../notes/count-law.md), [theorems](../notes/theorems.md), [three-ways-to-sample-a-bin](../notes/three-ways-to-sample-a-bin.md), [typical-location](../notes/typical-location.md) | overview, inventory, corollaries | see the rows of theorems | remarks | keep |

### attainment (33 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [slope-budget](../notes/slope-budget.md), [slope-series](../notes/slope-series.md) | a slope fit attains the budget curve | yes, see their status | nothing but remarks | slope-budget: **cut next** |
| [bounded-variation](../notes/bounded-variation.md) | one rule for bounded variation | sections 1 to 5 | section 6 | keep |
| [bounded-variation-proofs](../notes/bounded-variation-proofs.md) | rules without a first estimate fail at jumps | no | all | keep |
| [penalized-sharp](../notes/penalized-sharp.md) | penalized fit with the oracle constant | Theorems 1, 4, 5 | Theorems 2 and 3 | keep |
| [knot-density-slope](../notes/knot-density-slope.md) | the search needs only the slope | main results | constants of section 3 | keep |
| [practical-first-estimate](../notes/practical-first-estimate.md) | a first estimate for real sample sizes | a close variant of the rule | the rule itself | keep |
| [intrinsic-histogram](../notes/intrinsic-histogram.md), [general-pilots](../notes/general-pilots.md), [two-theorems](../notes/two-theorems.md), [full-sample-counts](../notes/full-sample-counts.md), [linear-time-sharp](../notes/linear-time-sharp.md), [linear-time-line](../notes/linear-time-line.md) | attaining the oracle on $[0,1]$ or the line | the main limits on $[0,1]$, for variants | other rules and the line | keep |
| [adaptive-trends](../notes/adaptive-trends.md), [block-counts](../notes/block-counts.md), [block-price](../notes/block-price.md), [implied-pilots](../notes/implied-pilots.md), [knot-price](../notes/knot-price.md), [large-pilot-class](../notes/large-pilot-class.md), [linear-time-benchmarks](../notes/linear-time-benchmarks.md), [note-pilot](../notes/note-pilot.md), [penalized-intrinsic](../notes/penalized-intrinsic.md), [pilot-averaging](../notes/pilot-averaging.md), [pilot-expansion](../notes/pilot-expansion.md), [pilot-jumps](../notes/pilot-jumps.md), [pilot-ranking](../notes/pilot-ranking.md), [pooled-pilot-sharp](../notes/pooled-pilot-sharp.md), [relaxed-cuts](../notes/relaxed-cuts.md), [search-df](../notes/search-df.md), [sj-cusp](../notes/sj-cusp.md), [whole-line-pilot](../notes/whole-line-pilot.md) | other rules, failures and simulations | examples only | nearly all | keep |
| [uniformity](../notes/uniformity.md), [weak-trends](../notes/weak-trends.md) | uniform limits over classes | parts of uniformity | most | keep |

### bin-number (4 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [one-sample-cic](../notes/one-sample-cic.md) | one split estimates the optimism | yes, `halves_match`, `joint_match` | see its section on Lean | keep |
| [count-optimism](../notes/count-optimism.md) | AIC and CIC for irregular histograms | parts, `spline_count` | the rest | keep |
| [fit-then-count](../notes/fit-then-count.md) | choosing the count after the fit | parts, see bin-number | the rest | keep |
| [likelihood-count](../notes/likelihood-count.md) | CIC for likelihood at tiny widths | the final statement, `Mean.cic_consistency` | the steps marked Paper | cut |

### freedom (27 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [finite-rate-gap](../notes/finite-rate-gap.md), [high-information](../notes/high-information.md), [information-lean](../notes/information-lean.md), [haar-risk-lean](../notes/haar-risk-lean.md) | information and loss | yes | nothing | keep: short, one proof each |
| [information-theorem](../notes/information-theorem.md), [geometry-information](../notes/geometry-information.md) | the information threshold | Theorem 1 | lemmas and context | keep |
| [small-rate](../notes/small-rate.md) | the first bits | yes, by another proof | numerical checks | can be cut |
| [translated-haar](../notes/translated-haar.md) | shifted dyadic trees | yes, `translated_haar`, `menu_floor` | nothing | took in wavelet-oracle |
| [split-rate](../notes/split-rate.md), [split-strict](../notes/split-strict.md) | sets of split fractions | yes, `counting_bound`, `fraction_price`, `net_price` | remarks | can be cut |
| [split-constants](../notes/split-constants.md), [split-patterns](../notes/split-patterns.md), [dictionary-gap](../notes/dictionary-gap.md), [recursive-phase](../notes/recursive-phase.md), [menu-rate](../notes/menu-rate.md) | menus of splits | parts, see their status | the rest | keep |
| [halving-rate](../notes/halving-rate.md), [menu-arithmetic](../notes/menu-arithmetic.md), [equal-spacing](../notes/equal-spacing.md), [recursive-haar](../notes/recursive-haar.md) | menus of splits, spacing | not completely | most | keep |
| [pseudo-boundaries](../notes/pseudo-boundaries.md), [pseudo-menu](../notes/pseudo-menu.md), [pseudo-ratio](../notes/pseudo-ratio.md), [pseudo-regular](../notes/pseudo-regular.md), [pseudo-window](../notes/pseudo-window.md), [regular-runs](../notes/regular-runs.md) | runs of equal bins | the thresholds and price limits | critical curve, numbers | keep |
| [split-literature-kakutani](../notes/split-literature-kakutani.md), [split-literature-trees](../notes/split-literature-trees.md) | earlier work | no claim | all | keep |

### regular (13 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [regular-formula](../notes/regular-formula.md), [regular-formula-line](../notes/regular-formula-line.md) | hindsight at second order | yes, `formula_unit`, `formula_line`, `hindsight_line` | remarks | cut: the one proof |
| [regular-exact](../notes/regular-exact.md) | exact recovery on $[0,1]$ | yes | nothing | blocked: regular-exact-line cites its sections |
| [regular-exact-line](../notes/regular-exact-line.md), [regular-eight-exact](../notes/regular-eight-exact.md), [regular-finite-phase](../notes/regular-finite-phase.md) | exact recovery elsewhere | nearly all | see their tables | keep |
| [regular-second-order](../notes/regular-second-order.md) | first proof of the second order | parts 1 and 2, weaker part 3 | the decay in P6 | blocked: notation and P1 to P8 are cited |
| [regular-second-order-line](../notes/regular-second-order-line.md), [regular-second-order-tails](../notes/regular-second-order-tails.md) | the same on the line, tails | most, with orders for constants | limit constants | keep |
| [regular-second-order-lean](../notes/regular-second-order-lean.md), [regular-results](../notes/regular-results.md) | lists of Lean results | index | nothing | could be one note |
| [regular-ranking](../notes/regular-ranking.md) | ranking the selectors | sections 1 to 12 on $[0,1]$, mostly | parts marked Paper | cut |
| [regular-without-pilot](../notes/regular-without-pilot.md) | rules without a pilot | the shares | sketches, simulations | keep |

### taut-string (10 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [taut-string-limit](../notes/taut-string-limit.md), [taut-string](../notes/taut-string.md) | loss of the taut string | yes, `taut_string_risk` | Remarks 3 to 5, section 7 | keep |
| [taut-string-line](../notes/taut-string-line.md) | the same on the line | tie D on $\mathbb R$, tie Z on $[0,\infty)$, `string_line`, `string_half` | the other ties | keep: section 4 has them |
| [string-slope](../notes/string-slope.md) | the slope of the string | yes, `string_slope_consistent`, `string_sharp` | nothing | cut |
| [string-pilot-samples](../notes/string-pilot-samples.md), [string-pilot](../notes/string-pilot.md), [string-pilot-k](../notes/string-pilot-k.md) | the string as a pilot | `adaptive_string` for a variant | the rest | keep |
| [string-budget](../notes/string-budget.md), [string-optimality](../notes/string-optimality.md), [taut-string-tube](../notes/taut-string-tube.md) | comparison, optimality, tube | parts | the rest | keep |

### ramp (7 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [ramp-bits](../notes/ramp-bits.md), [ramp-computation](../notes/ramp-computation.md), [ramp-cones](../notes/ramp-cones.md), [ramp-decisions](../notes/ramp-decisions.md), [ramp-gap](../notes/ramp-gap.md), [ramp-implementation](../notes/ramp-implementation.md), [ramp-runs](../notes/ramp-runs.md) | computing the best histogram for $2x$ | arithmetic cost, recovery | bit cost of the other methods | keep |

### project (1 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [three-intervals](../notes/three-intervals.md) | table of core theorems | yes, all rows | nothing | keep |

### greedy (30 notes)

| Notes | What they prove | In Lean, at least as general? | Only in the note | Now |
|---|---|---|---|---|
| [greedy-finite-gap](../notes/greedy-finite-gap.md), [greedy-many-general](../notes/greedy-many-general.md), [greedy-many-theory](../notes/greedy-many-theory.md) | greedy trees from several starts | main limits, `few_starts`, `reaches_best_iff`, `greedy_rule`, `greedy_starts` | fitted slopes, running time | keep |
| [greedy-one-bin](../notes/greedy-one-bin.md), [greedy-refinement](../notes/greedy-refinement.md) | greedy splitting from one bin | main claims | limits | keep |
| [greedy-amise](../notes/greedy-amise.md), [greedy-bins](../notes/greedy-bins.md), [greedy-cancellation](../notes/greedy-cancellation.md), [greedy-certificate](../notes/greedy-certificate.md), [greedy-entrance-audit](../notes/greedy-entrance-audit.md), [greedy-entrance-rates](../notes/greedy-entrance-rates.md), [greedy-general](../notes/greedy-general.md), [greedy-initialization](../notes/greedy-initialization.md), [greedy-many](../notes/greedy-many.md), [greedy-period](../notes/greedy-period.md), [greedy-profile-analysis](../notes/greedy-profile-analysis.md), [greedy-profile-constancy](../notes/greedy-profile-constancy.md), [greedy-redraw](../notes/greedy-redraw.md), [greedy-risk](../notes/greedy-risk.md), [greedy-starts](../notes/greedy-starts.md), [greedy-thirds](../notes/greedy-thirds.md), [greedy-thirds-analysis](../notes/greedy-thirds-analysis.md), [greedy-thirds-coupling](../notes/greedy-thirds-coupling.md), [greedy-thirds-empirical](../notes/greedy-thirds-empirical.md), [greedy-transfer-audit](../notes/greedy-transfer-audit.md), [random-candidates](../notes/random-candidates.md), [random-candidates-bumps](../notes/random-candidates-bumps.md), [random-candidates-memory](../notes/random-candidates-memory.md), [random-candidates-monotone](../notes/random-candidates-monotone.md), [random-candidates-samples](../notes/random-candidates-samples.md) | profile, comparisons, random candidates | not compared, no cover claimed by the notes | all | keep |

### width-and-price (56 notes) and fitted-trees (49 notes)

Not audited and not changed, apart from links to deleted notes.

## Deleted notes

| Note | Where the content is |
|---|---|
| cantor-densities.md | merged into oracle/notes/cantor-lean.md: Theorem A there is the theorem; Lemmas 1 and 2, the simulation and the heuristics are in its sections 5 to 7 |
| clt-class-lean.md | oracle/notes/clt-lean.md section 11 |
| contents-critical.md | oracle/notes/contents-proof.md section 9 |
| contents-high.md | oracle/notes/contents-proof.md section 8 |
| contents-lean.md | oracle/notes/one-formula.md section 9 |
| count-almost-sure.md | Almost sure limit: Lean (AlmostSure/FinalMain.lean), idea in oracle/notes/almost-sure-lean.md. Almost sure order and envelope moments (part A): oracle/notes/compact-h1-counts.md section 5 |
| gap-critical-lean.md | oracle/notes/gap-lean.md section 9 |
| grid-excess-lower.md | oracle/notes/many-knots-rate.md section 5.5 (Lean menu_excess_ranges) |
| grid-h1-sites.md | oracle/notes/count-upper-gap.md |
| grid-research-leads.md | oracle/notes/many-knots-rate.md section 5.5 and oracle/notes/count-upper-gap.md (Lean menu_excess_ranges, grid_count_full) |
| honest-oracle.md | merged into oracle/notes/sharp-honest-oracle.md, section 6 (the order is a case of sharp_oracle_risk) |
| normal-limit-lean.md | oracle/notes/normal-limit.md section 5 |
| tame-cuts.md | oracle/notes/tame-variance-soft.md |
| tame-lean-plan.md | oracle/COUNT-LEAN.md, oracle/notes/normal-limit.md |
| variance-limit-lean.md | oracle/notes/clt-lean.md section 10 |
| wavelet-oracle.md | merged into oracle/notes/translated-haar.md (fixed basis as the case of origin 0, recursion, earlier work) |
| wip/almost-sure.md | finished work list; the result is oracle/notes/almost-sure-lean.md |

## What can go later, and what blocks it

* **Cut next, nothing blocks it:** threshold, slope-budget, small-rate, split-rate and split-strict. Their theorems are in Lean. Read them whole first and keep the idea of each proof.
* **mesh-excess:** both halves are in Lean by the proofs in `wip/mesh-upper.md` and `wip/mesh-lower.md`. Keep the explicit constant of Theorem 1 and Lemma 0.
* **regular-exact and regular-second-order:** regular-exact-line, regular-formula and others cite their sections and P1 to P8. Move these lemmas first.
* **regular-second-order-lean and regular-results:** two lists of Lean theorems that overlap. Join them.
* **borel-law, mean-constant, variance-clt:** the main theorems are in Lean. The notes on weaker conditions use their lemmas. They can go only when those notes can.
* **general-densities, limit-theorem, variance-general:** need Lean for the conditions (M), (S), (T) and for the variance without tame tails.
* **count-gap, unbounded-densities:** need Lean for Theorem 2 of each.
* **ratio-one-general:** 1611 Lean files cite it. It stays. Its top says which parts are in Lean.
