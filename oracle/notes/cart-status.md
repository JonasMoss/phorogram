# CART and Kakutani histograms — research status

## Research map

**Conjecture.** Start from one free Brownian interval of physical length $R$. At each node choose the best empirical split over the continuous middle half. An oracle sees the truth and the entire path and may prune any subtree, keeping the locations of surviving cuts. Write $C(R)$ for expected optimal pruning cost per unit length, including the common root noise once. With $L=2\sqrt[3]6$, the question is whether
$$
                         \liminf_{R\to\infty} L C(R)>3 .
$$
Optimal equal bins cost 3 per $L$. Earlier winners constrain the noise on both children. **The missing step is to lower-bound the average cost of the selected subtrees under those constraints.**

| Setting | Strongest comparison used here | Scope |
|---|---|---|
| Fresh block, one split | [Lean](cart-blocks.md#lean-scope-and-reproduction) ≥ 3.006 | Matched length $L$ with block boundaries kept |
| Fresh block, full pruning | [Computer-assisted](cart-walls.md#a-full-mass-calculation) ≥ 3.322337 | Matched length. Restarting this law at selected children needs justification. |
| One free root, full pruning | [Computer-assisted](cart-propagation.md#8-one-long-root) > 2.097 for every $R>0$ | Best deterministic draft here. The asymptotic lower bound is ≥ 2.101. |
| Continuous ancestor test | [Simulation](cart-ancestry.md#tests-of-the-bridge-bounds) 3.06258 | One-sided 99.9% confidence bound under the stated sampling and numerical assumptions |

The long-root inequality is open. No human has read this. The paper and numerical arguments await independent review except where a source reports a check. The [verification list](#what-to-verify-next) separates the Lean implications from the probability and numerical inputs.

## Long-root handoff

**Computer-assisted, conditional.** Start with [the test using the parent pin (14)](cart-gate.md#using-the-parent-pin-in-the-terminal-test). It uses the upper payments to reduce the whole claim to one uniform conditional mean on $[16,48)$. Only the inherited endpoint needs a charge. Proving this inequality would give $LC(R)>3.0003$ for every $R\ge48$. The [steep walls](cart-gate.md#steep-incoming-walls-already-pass) already pass at inward derivative $-3.8$ or below. The [seventy mesh checks](../sim/cart/gate/README.md#more-distant-cuts) do not settle the mean. For the [near-24 family](cart-gate.md#a-continuous-calculation-near-length-24), use [the centered tests (21)–(23)](cart-gate.md#changing-the-payment-again-near-length-12). The parent payment and the payments on both children near a central pin are computed with continuous searches. The [pointwise continuation at 6](cart-gate.md#a-pointwise-obstruction-at-length-6) fails with the two payments in (24). Average the length-3 deficits over the two length-6 pins instead. Use [the two raised searches (27)](cart-gate.md#upper-bounding-the-savings-through-all-later-cuts) to separate immediate savings and the descendant correction. Other pins and incoming states remain open.

**Computer-assisted.** Use [the two-curve reduction (61)](cart-barrier.md#only-two-curves-down-to-48) down to the first length below 48 on each branch. Keep the exact incident test at each endpoint, including its reach and the change of chord. Terminal lengths are in $[12,48)$. The normalized error below $1.5\cdot10^{-12}$ covers dropping the other constraints and switching to signed splits above the stopping line. Price full pruning under the retained tests at that line. Inside this terminal calculation further cuts still impose their tests. The estimate awaits independent AI review.

Work in this order. Use the [restored inputs and checks](../sim/cart/recovery/README.md) and consult the [obstruction register](#obstruction-register) before extending a computation.

1. **Price both signs of the surplus.** The [ceiling at 48](cart-propagation.md#a-ceiling-using-all-nearer-candidates) rules out the current terminal table on $36\cdot2^k$. Even granting all labels, the required improvement exceeds 0.131 per block along this sequence. Use [the two-sided update](cart-walls.md#a-band-that-pays-for-favorable-locations), the [short price](cart-signed.md#7-a-short-terminal-price-from-the-absolute-maximum) below 1.5 and [one pair of images](cart-signed.md#8-integrating-a-crossing-without-a-location-for-the-negative-peak) below 5. The [residual diagnostic](../sim/cart/gate/README.md#residuals-on-reached-states) gives 3.04342 at length 48 with a guard on thin samples. Establish [the signed sum of residuals](cart-walls.md#what-the-residual-calculation-estimates) deterministically or replace the large-node steps by a direct payment bound. The largest measured debits occur above length 8. The [shorter test](cart-gate.md#the-payment-on-the-upper-tree) handles the exterior restrictions and the payment above 48 directly.
2. **Control the curves at the far endpoint.** Compare [lowered pins and full-interval tests](cart-walls.md#when-a-lower-parabola-misses-the-far-endpoint) first at lengths 2.5 to 5. Record the loss from rounding the slopes and from shortening or extending the domains separately. Compare the total with the [margin on the original mesh trees](../sim/cart/gate/README.md#conditional-crossing-at-the-signed-pin).
3. **Certify the mean.** If the comparison keeps a positive margin, enclose the band masses, payments and both child updates at the same pin. Aim for $L(1+E K_R)/R$ above 3 by a fixed positive margin for all sufficiently large $R$. The 1 restores common root noise. Passing [derivative bounds](cart-walls.md#two-inward-derivative-bounds) on the full history needs no deletion allowance. For two incident curves down to 48 include the error in (61). A few favorable pins or root lengths cannot certify the liminf.

If the state space is too large, the [bounded length test](cart-barrier.md#a-bounded-length-range-is-enough) and [ancestor averages](cart-ancestry.md#ending-the-calculation-without-finding-the-last-winner) below have separate sufficient conditions.

## Obstruction register

The [research protocol](../../AGENTS.md#research-protocol) defines the five decisions. The last column gives the type of evidence **for that row**. Each ceiling limits a specified lower-bound method. None puts an upper bound on CART risk. Local prices are raw unless normalized by $L/R$.

### Ruled out

| Approach | Aim | Outcome | Obstruction | Revisit when | Evidence |
|---|---|---|---|---|---|
| Repeat the centered charge at length 6 with the prices in (24) | Verify (23) pointwise even pooling both winners | At two central noiseless pins the four deficits exceed 3.210 against less than 3.191 | One absolute split saves too much on the four length-3 laws | Average over these pins, credit switches or raise the two computed payments | [Computer-assisted](cart-gate.md#a-pointwise-obstruction-at-length-6) |
| Pointwise prices with two quarter lines | Handle every earlier upper restriction | Below 2.856 along $16\cdot2^n$ | The test pays for almost every signed location separately, even for artificial restrictions | Average over pins or restrict to reachable histories | [Computer-assisted](cart-walls.md#why-pointwise-prices-alone-cannot-reach-three) |
| Scalar continuation above 384 | Extend the free/free table on $[96,384)$ | Best asymptotic rate $L\alpha\approx2.07021745$ | Repeated halves return to cell 2333 with payment 0.494384 per split | Change the entering prices, payment or worst-split rule | [Computer-assisted](cart-propagation.md#the-exact-limit-of-this-last-step) |
| Larger truncated payments above 12 | Keep the physical slopes and prices below 12 | Below 2.972599 even with $(7/4)^2$, [below 2.953374](cart-propagation.md#a-stronger-test-for-the-actual-truncation-rule) with the extra pin test | Near-halves force cell 2300, including a last split near noise $1/\sqrt2$ in the stronger test | Integrate child prices or raise the input prices | [Computer-assisted](cart-propagation.md#why-improving-the-truncated-payments-alone-cannot-reach-three) |
| Exact upper averaging with the current terminal table | Stop at first length below 76 or adapt within $[26,384)$ | Below 2.998947 or 2.997453 respectively | Even full squared noises and the best terminal labels fall short | Reach shorter lengths or improve terminal costs | [Computer-assisted](cart-propagation.md#a-test-on-the-entire-table) |
| Average signed CART with the current terminal table and any labels | Trade more pin integrations for smaller terminal lengths | Below 2.869 at 48 and 2.985 at 44 along $(T-12)2^k$ | A distant winner must beat all nearer candidates. The resulting tail bounds the average credit even allowing hindsight labels. | Replace terminal prices or change the score | [Computer-assisted](cart-propagation.md#a-ceiling-using-all-nearer-candidates) |
| Average with physical slopes respecting the incident tangents from length 12 | Let the current table run below 44 | Below 2.752 at 48 and 2.996 at 40 on the signed tree | The same cut supplies opposite derivatives on its two sides | Change terminal prices, use different information or price shorter lengths | [Computer-assisted](cart-propagation.md#a-ceiling-using-all-nearer-candidates) |
| Uniform bound given all initial minorant vertices | Control the continuum correction for every shape | Conditional mean of $F$ below $-0.0135$ on a set of positive probability | Even one completed face per side permits bad shapes | Weight shapes by their probability or condition on less | [Computer-assisted](cart-ancestry.md#why-a-bound-for-every-set-of-vertices-fails) |
| Increasing a linear midpoint allowance indefinitely | Transfer payment for every incoming upper test at large lengths | Supremum $H(0)/J$ for constant slopes and $1/J$ for limiting slopes | The worst incoming laws constrain the transfer. Equality is undecided here. | Use more state or transfer over several generations | [Paper](cart-barrier.md#how-large-an-allowance-is-possible) |
| Substitute 16-cell contact monitoring | Recover the continuous continuation probability | Disjoint probability intervals in all four restored states | A grid misses crossings. This comparison gives no ordering of total risk. | Enclose crossings between grid sites | [Computer-assisted](cart-contact-sign.md#1-result) |

### Exhausted computationally

These trials test particular inputs. Their minima or losses can change with the model or resolution.

| Approach | Aim | Outcome | Obstruction | Revisit when | Evidence |
|---|---|---|---|---|---|
| Repeat the displacement charge at length 12 | Pass on .745 per child from (20) | At the noiseless midpoint the next deficit was above 1.74 against 1.548 on two meshes | Too little credit at central pins with this bound | Use the changed charges (21)–(23) or prove a larger mean | [Simulation](../sim/cart/gate/README.md#grandchildren-of-the-length-24-example) |
| Running maximum in the paired 82-range trial | Improve the two-extrema table without a common cap | 66,270 entries rose, all three minima stayed fixed | The weakest cells 799, 6335 and 13823 still give the old 1.0590 bound. The scratch fix is unproved. | A change reaches those cells or changes the objective | [Computer-assisted](cart-propagation.md#verification-still-needed) |
| Extra interior probes with the parent line | Raise the earlier offset minimum | Still 1.021464 at cell 13819 | The added tests leave the limiting cell unchanged to six decimals | A probe changes the bound at the minimum | [Computer-assisted](cart-parent.md#results) |
| Two height tests at cell 1368 | Improve two conditional prices with zero starting credit | Raw gains 0 and 0.002173 | The first box crosses $p=1/3$ and loses the short line. Both next millionths fail for these inputs. | Change inputs, e.g. the [partial line](cart-walls.md#applying-the-short-line-at-an-actual-cut) gains 0.048364 in the first box | [Computer-assisted](cart-walls.md#two-height-tests-on-the-brownian-density) |
| Near-midpoint prefixes only | Sum a tractable family of histories | About $1.29\cdot10^{-37}$ against 3.040 | Narrow restrictions compound over 16 or 17 cuts in this conditional calculation | Group much wider histories and bound their mass | [Paper](cart-central.md#4-product-and-scope) |
| Freely placed mesh tiles | Discard parent compatibility | Four means 2.687–2.924, single roots above 3 | Extra placement choices consume the observed gap. Continuum error unknown. | Require the winning parent or control placement at a [larger scale](#how-much-can-unrestricted-placement-save) | [Simulation](#measured-gain-from-allowing-every-mesh-endpoint) |
| Restart with two quarter lines at every split | Retain enough information for the location average | At 48 the synthetic direct image mean was 2.87774 | Long active tests are lost. Even a direct average in this trial missed 3. | Retain extended domains and check the actual slope gaps | [Simulation](../sim/cart/gate/README.md#two-sided-averaging) |
| Final gap on each arm without lines | Bound a crossing from two remote sites at the signed pin | Means below 2.83 in all four runs | Misses too many interior crossings | Use reflected terms to include interior crossings | [Simulation](../sim/cart/gate/README.md#conditional-crossing-at-the-signed-pin) |
| Common payment at the signed pin alone | Avoid integrating a negative test above length 1.5 | Means 2.35–2.37 on the four meshes | Misses switches that pay the entire gain | Condition on the probability of crossing or witness it explicitly | [Simulation](../sim/cart/gate/README.md#short-terminal-price) |
| Uniform small-node credits | Simplify the capped branch score | 2.9203 fell to 1.4117 | Large loss on the coarse mesh at length 33, state 9 | Integrate the conditional small-node payments | [Simulation](../sim/cart/gate/README.md#where-the-uniform-bound-loses-credit) |
| Drop children that need more walls | Limit the number of walls | Loss about 0.070–0.106 with endpoints, below 0.00013 with one extra wall | Dropping the entire child costs more in these pilots. They do not measure deletion of a constraint. | Bound the probability and payment of discarded children | [Simulation](cart-walls.md#4-mesh-evidence) |

### Blocked

| Approach | Aim | Outcome | Obstruction | Revisit when | Evidence |
|---|---|---|---|---|---|
| Restart with the fresh block bound | Transfer 3.322337 to a selected frontier | The fresh starting calculation integrates over the initial law | Selection imposes inherited tests and changes child mass | Prove a comparison or average over the law of arrival | [Computer-assisted](cart-walls.md#a-full-mass-calculation) |
| Paired 82-range implementation | Propagate both endpoint slopes | `price_regions` stops at cell 998 | Positive radii need not be monotone across layers | Prove a safe envelope and explain why the minimum could now move | [Computer-assisted](cart-propagation.md#verification-still-needed) |
| Charge four restored subtrees | Recover small-node payments | At least 99.81% of bias with fresh horizons | Frequencies unknown, path 4 needs five cuts with only two left in the pilot | Bound arrival mass and use the actual remaining horizon | [Computer-assisted](cart-subtree.md) |
| Starting octave without sampling | Certify the capped mean uniformly | [Joint test](cart-peaks.md#5-outcome) passed under sampling assumptions | A deterministic lower sum covering the octave is missing | Bound whole groups of histories above the [audited threshold](cart-audit.md) | [Simulation](cart-peaks.md#5-outcome) |

### Promising

| Approach | Aim | Outcome | Obstruction | Revisit when | Evidence |
|---|---|---|---|---|---|
| Raise both searches to bound savings | Average at length 6 with child prices covering all later splits | Inequality (27) keeps the signed child law and prices the absolute winner by a tube | Both integrals still need enclosures | Compare the correction for later cuts with the available margin at length 3 | [Paper](cart-gate.md#upper-bounding-the-savings-through-all-later-cuts) |
| Lower the contrast by a proposed payment | Average a continuous winner without integrating its location density | Above 1.35714 and .959 for the centered prices at two successive scales | Test (23) is open and covers only near-central parent pins | Bound the average in (23) including savings after the first absolute split | [Computer-assisted](cart-gate.md#changing-the-payment-again-near-length-12) |
| Share the last payment with the two terminals | Ease the test at longer lengths and remove one endpoint charge | Sufficient test (14) excludes $\lvert z\rvert\ge6.6$ and, for an internal sibling, $\lvert z\rvert\ge5.1$ | Still requires the terminal integral | Enclose the [length 24 cases](../sim/cart/gate/README.md#more-distant-cuts) in a neighborhood of the price minimum | [Computer-assisted](cart-gate.md#using-the-parent-pin-in-the-terminal-test) |
| Use the initial slope to force cost in every pruning | Remove extreme incoming states from (8) | A derivative at or below $-3.8$ suffices, with (12) available for smaller magnitudes | The bound becomes small for moderate slopes | Combine both ends or improve the saved subtree prices | [Computer-assisted](cart-gate.md#steep-incoming-walls-already-pass) |
| Use upper payments to vary the terminal target by length and endpoint slopes | Prove the gap without integrating the distribution of arrival at 48 | A uniform inequality on 16 to 48 suffices. [Twenty mesh means](../sim/cart/gate/README.md#two-consecutive-cuts-above-the-shorter-test) cleared it. | Conditional prices under both exact curves remain open | Certify (8) or locate a state refuting the uniform test | [Computer-assisted](cart-gate.md#5-a-shorter-test-with-credit-for-the-upper-tree) |
| Pair the credits at each terminal cut | Reduce losses from two free endpoints at 84 | $LC(R)>2.097$ uniformly and asymptotic lower bound 2.101 | The limiting cell is now 2286 near length 47.63 | Improve terminal prices or condition on a smaller exterior without paying for each crossing twice | [Computer-assisted](cart-propagation.md#a-lower-bound-from-shared-cuts-at-84) |
| Share a Gaussian over a central window | Improve the scalar continuation above 384 | $LC(R)>2.077218$ at every length | The same prices near length 194.5 still limit this comparison | Improve the frontier or reduce the physical width lost to the exterior tests | [Computer-assisted](cart-propagation.md#a-gaussian-component-shared-by-a-central-window) |
| Price one-step errors on the reached states | Use a common trial price to separate local comparison losses from propagation | Guarded mesh means 3.04342–3.11043 at four roots | Thin tight samples, unknown continuum errors and state frequencies | Certify the sum in (111) with enough margin to pay for long ancestors | [Simulation](../sim/cart/gate/README.md#residuals-on-reached-states) |
| Carry inward derivative bounds for the favorable mass | Prevent a new arbitrary cap in each child | Two relative mass comparisons give a band price with both signs. [Synthetic test](../sim/cart/gate/README.md#two-sided-averaging) gave 3.0515 at 48. | Fixed slope gaps fail on the selected tree | Enclose the [measured positive margin](../sim/cart/gate/README.md#residuals-on-reached-states) accounting for actual arrival weights and numerical errors | [Paper](cart-walls.md#a-lower-envelope-for-every-older-test) |
| Reflected terms at a signed pin | Price continuous crossings using no additional integration variables | At least 0.257 of the gain throughout a central box, 0.442 with two nonpositive slopes | Need probabilities of the pin boxes | Enclose the average over heights and locations with loss below the [mesh margin](../sim/cart/gate/README.md#conditional-crossing-at-the-signed-pin) | [Computer-assisted](cart-signed.md#a-box-with-almost-no-direct-payment) |
| Short terminal price and local witnesses | Replace current prices below 48 | At least 93.7% of bias below 1.5. Nine witnesses gave [mesh means](../sim/cart/gate/README.md#short-terminal-price) above 3.13. | Must average current crossings and signed child values under the pin law | Bound the integrated witness payment with losses below the observed margin | [Computer-assisted](cart-signed.md#7-a-short-terminal-price-from-the-absolute-maximum) |
| Compare successive incident tests in their overlap | Reduce the upper tree to two curves down to 48 | Error below $1.5\cdot10^{-12}$ at 48 and .000015 at 40 | Leaves the price under two exact incoming tests to be certified | Bound the averaged terminal surplus with that error budget | [Computer-assisted](cart-barrier.md#only-two-curves-down-to-48) |
| Retain nearby curves with improved terminal costs | Average reachable histories from one root | Equation (60) controls omission and switching | Missing terminal costs and integral under the retained law | Run the [three tests above](#long-root-handoff) starting with a change below 48 | [Paper](cart-barrier.md#continuing-the-averaging-down-to-length-12) |
| Share surplus between locations | Avoid paying the worst location everywhere | A joint test permits compensation | Need simultaneous bounds on child prices at the same pin | Enclose a positive net surplus on a limiting cell after weighting | [Paper](cart-walls.md#allocating-the-initial-surplus-across-locations) |
| One bounded range with arbitrary incoming tests | Avoid all later doublings | Finite rounding and interpolation allowances available | The infimum includes rare contacts | Show capped residual cost per block above 3 uniformly on $[b,4b]$ in block units | [Paper](cart-finite.md#a-finite-test-with-arbitrary-incoming-laws) |
| Average over individual tile laws | Bound the mesh correction | Sufficient mean above $-0.00934167$ | Competing coverings can weaken marginal tail bounds | Enclose the two tails and group overlapping searches if needed | [Paper](cart-ancestry.md#pricing-all-coverings-from-single-tiles) |
| Signed ancestor trees | Avoid the last winner search | Paired mean at 0.22 above $-0.00923967$ suffices for mesh loss below 0.00947 | The paired test alone still needs the mesh mean | Bound the direct mean at 0.30 above 3.007462 for a standalone gap | [Paper](cart-ancestry.md#ending-the-calculation-without-finding-the-last-winner) |

### Superseded

| Approach | Aim | Outcome | Obstruction | Revisit when | Evidence |
|---|---|---|---|---|---|
| Original full-risk cutoff | Spend 0.002 over future doublings | $2^{512}$ reduced to [$2^{31}$ by late alignment](cart-align.md#1-bounds) | Initial cutoff makes integration impractical | Use the original proof only if the tilt argument fails review | [Paper](cart-tail.md) |
| Single anchor for the capped score | Test the first site at $2^{20}$ | [Joint sweep](cart-peaks.md#5-outcome) covers 4096 intervals | One length leaves the other phases open | Use the anchor as a check on a changed sampler | [Simulation](cart-anchor.md#4-observed-result-and-limits) |

## Bounds used in the long-root calculation

**Computer-assisted.** [Comparing the two derivatives](cart-barrier.md#changing-the-incident-cut) extends the original calculation to thresholds 36 through 48. At 48 the most recent ceiling covers the discarded test up to three quarters of the separating interval on good histories. The Gaussian error bound uses the remaining distance and the sum of cubed descendant lengths.

**Paper.** The [two-curve estimate](cart-barrier.md#a-quantitative-recursion-with-only-two-ancestral-cuts) retains the exact incident curves. The normalized error in the pin law and the switch to signed splits is at most $0.000181$ down to first length below 192 and $2\cdot10^{-94}$ below 384. No human has read this and it has not had independent AI review.

**Computer-assisted.** The [full-pruning calculation](cart-propagation.md#8-one-long-root) gives $LC(R)>2.097$ for every $R>0$ and an asymptotic lower bound of 2.101 in the Brownian model including the common root noise. It combines [averaging over continuous winning locations with two endpoint lines](cart-walls.md#averaging-the-two-line-prices), 82 signed noise ranges, [continuous winning heights](cart-walls.md#a-single-reference-law-for-a-box-of-locations) and a [common cap at the actual midpoint](cart-barrier.md#a-common-cap-at-the-actual-midpoint) at lengths from 7. It [carries curvature](cart-walls.md#carrying-curvature-to-a-smaller-interval) above length four and [both endpoint constraints](cart-propagation.md#above-the-location-table) up to length 384. From length 12 up to 384 it also [averages the two child prices with their split payment](cart-propagation.md#averaging-above-length-12). The [common Gaussian on a central window](cart-propagation.md#a-gaussian-component-shared-by-a-central-window) improves the earlier scalar continuation by averaging the payment from length 360 up. The [shared cut argument](cart-propagation.md#a-lower-bound-from-shared-cuts-at-84) moves this to 84 and pays for the slope corrections in pairs. The probability arguments and numerical lower sums still need review.

**Lean, conditional.** [Layers.restore_lines](../lean/HaarRisk/CartLayers.lean) checks the earlier scalar continuation, including the assumed extension from length 768. [Layers.window_lower](../lean/HaarRisk/CartLayers.lean) checks the final implication using the averaged window payment. The numerical bounds and the probability estimates are outside Lean.

**Paper.** Conditional on the fixed-root estimates, even after arbitrary incoming upper tests the [least full-pruning risk](cart-barrier.md#full-pruning-under-arbitrary-incoming-upper-tests) approaches the same periodic profile as the free law. The [additional cost of the inherited law](cart-barrier.md#the-excess-risk-from-the-incoming-mean-path) is, to leading order, the pruning cost of the conditional mean on the same random tree. A [deterministic energy test](cart-barrier.md#testing-the-conditional-mean-at-one-scale) at scale $R^{1/3}$ characterizes when that excess vanishes per unit length. A uniform strict gap on [some bounded length range](cart-barrier.md#a-bounded-length-range-is-enough) is therefore necessary and sufficient. Sufficiency uses only the signed recursion and pin law. The [finite test](cart-finite.md#a-finite-test-with-arbitrary-incoming-laws) gives explicit allowances for rounding the restrictions and interpolating lengths. Its expectation tests are open. No human has read this and it has not had independent AI review.

**Paper.** [Averaging many signed generations](cart-barrier.md#averaging-several-large-generations-at-once) identifies the worst limiting raw payment per split when the number of leaves and the average leaf length both diverge. In this regime the [worst lower tail](cart-barrier.md#the-large-deviation-rate-of-the-signed-payments) has the large deviation rate of independent squared normals. For $n$ leaves the [Gaussian comparison](cart-barrier.md#dilation-towards-the-nonpositive-cone) bounds the loss in the fixed-grid experiment by $\tfrac12\log n$ across all earlier upper tests together. At a [nearly cheapest parent](cart-barrier.md#what-a-cheap-parent-leaves-to-its-children) the two children together recover their full limiting free prices. The remaining subtrees still need to be priced at bounded lengths. No human has read this and it has not had independent AI review.

**Computer-assisted.** The [average change of both midpoints](cart-walls.md#averaging-the-change-at-both-midpoints) permits an extra term in the starting prices on lengths 96 to 384. Each may include 0.0635 times the negative expected doubled midpoint ordinate in physical units. The test against 3 on that range remains open. No human has read this and it has not had independent AI review.

**Paper.** The [sharp large-length transfer](cart-barrier.md#the-sharp-large-length-midpoint-transfer) identifies the critical constant and the optimal limiting coefficient over length-dependent allowances. Its worst case reduces to two equal quarter cutoffs. No human has read this and it has not had independent AI review.

**Paper.** [One midpoint allowance](cart-walls.md#one-allowance-for-an-entire-selected-frontier) controls the error from forgetting earlier tests at all members of a stopping frontier, keeping the observed signed pins fixed. The calculation also prices the two new contacts at a split. No human has read this and it has not had independent AI review.

**Paper.** [The change of the parent height density](cart-walls.md#how-much-can-the-child-law-change-at-a-given-parent-height) bounds the cost of forgetting earlier tests on both full child trees. In particular a constant density ratio over a band leaves those conditional child laws unchanged. The [differential inequality](cart-walls.md#a-differential-inequality-for-a-continuous-height-range) turns this into a scalar test on each height range.

**Computer-assisted.** [Two height tests at length 7.125](cart-walls.md#two-height-tests-on-the-brownian-density) increase a conditional price by 0.002173 in one location box and give no improvement in its neighbor. The [partial-line calculation](cart-walls.md#applying-the-short-line-at-an-actual-cut) gains 0.048364 in the neighboring box. Only the latter method enters the long-root bound.

## What the bounds say

In the Brownian model the best equal width is $h=\sqrt[3]6$. A fresh block has length $L=2h$ and costs **3** in expectation when bisected. The table gives total expected cost per block including the common root noise. Divide by $L$ for the risk constant. CART tests every fraction in $[1/4,3/4]$. Perfect pruning may use the truth and the whole path, but must keep the locations of retained cuts.

| Growth inside each prescribed block | Keep block boundaries | Allow merges of whole blocks | Evidence |
|---|---:|---:|---|
| One CART split, kept or undone | ≥ 3.006 | > 3.001 | [Lean in bridge coordinates](cart-blocks.md#lean-scope-and-reproduction) |
| First two generations by CART, arbitrary refinement thereafter | ≥ 3.020 | ≥ 3.015 | [Computer-assisted draft](cart-two.md), awaiting independent review |
| CART at all depths | ≥ 3.322337 | ≥ 3.317337 | [Computer-assisted draft](cart-two.md#6-cart-at-every-fixed-depth), awaiting independent review |

The second argument lets the oracle use more options. It gives a sharper bound by keeping the noise cost of the first two generations and allowing free refinement below them. The draft bounds the expected savings over stopping by $0.024+1.371+0.585=1.980$. Subtracting from 4 and restoring one unit of root noise gives 3.020.

The third argument integrates over the entire signed root law, then accounts for the mass of the selected child laws. Only the first node starts fresh. The [sample corollary](cart-two.md#4-samples-with-deterministic-starting-blocks) assumes a positive $C^1$ density with slope bounded away from zero. Starting blocks have equal mass under $(f'^2/f)^{1/3}$. For a squared positive affine density these are equal widths. In general the construction uses the density.

## One long root

A [paper argument awaiting review](cart-long.md) couples a tree of length $2R$ with two independent trees of length $R$. The mean cost per length approaches a continuous function of $\log_2 R$ with period one. The random cost per length concentrates around that same profile. To prove a strict gap we need its **minimum** over a full period to exceed $3/L$. Its variation with phase could be zero.

[Eight starting lengths](../sim/cart/README.md#one-root-across-a-doubling-of-length) from $128L$ to just below $256L$ gave full mesh pruning estimates of 3.276 to 3.323 per $L$ at roughly 4096 cells per $L$. These are simulations. The gap to 3 needs a quantitative bound for the continuum and control of the remaining doublings.

A [branch calculation](cart-local.md) gives a smaller target. Lean verifies that the local charges on any selected nodes sum to at most every pruning cost. On paper it suffices to bound the expected score of a branch through a uniform point. The score lies in $[0,8]$. [Finer-mesh means](../sim/cart/README.md#charges-along-a-branch) ran from 3.142 to 3.222.

**Recovery after disagreement.** A [new paper argument](cart-recovery.md) carries forward the exposed end strips and the total increment of the intervening gap. Repeated matching attempts give an $O_\alpha(R^{-\alpha})$ error in the mean profile and the same bound on the variance for every $0<\alpha<1$. This covers both the optimal risk and the spatially averaged capped score. [In a localized mesh experiment](../sim/cart/README.md#recovery-after-a-disagreement), 2,486 of 25,000 pairs had a cut mismatch in the first three steps. Just 23 of those remained unmatched at level 12.

**Cancellation on a common window.** A [one-pass proof draft](cart-cancel.md) couples both exterior totals together and compares the slopes of the two CART scores at their winning heights. The [local calculation](cart-window.md) integrates over the first height to keep its dependence on the Brownian path. The proposed errors in the limiting mean profiles are $O((\log R)/R)$ for the capped score and $O((\log R)^{5/3}/R)$ for the optimal risk.

In [single-pass simulations](../sim/cart/README.md#one-pass-with-shared-totals) at 12 levels on the finer mesh, 28 of 50,000 pairs failed to match. Eleven failed at the last shift, and another eleven retained an original endpoint. These simulations use a fixed terminal scale and localized searches.

**Final alignment.** A [new draft](cart-align.md) uses [Gaussian integration by parts](cart-tilt.md) to bound the probability of a change of winner directly under the conditional bridge law. This lets the branch run three more levels and reduces the charge for the final shift alone to $4.86T/R$, with $64(\log_2 R)^{1/3}\le T<128(\log_2 R)^{1/3}$. The bounds for the entire branch still have a logarithmic term from earlier comparisons.

| Budget over all future doublings | Earlier one-pass cutoff | With the tilt estimate |
|---|---:|---:|
| 0.0003 in the capped mean | $2^{42}$ | $2^{28}$ |
| 0.002 per $L$ in the full risk | $2^{46}$ | $2^{31}$ |

**Surviving gaps.** The [audit](cart-audit.md) reduces the capped-mean budget from 0.062 to $41820/1048576<0.040$ from physical length $2^{20}$. The next exterior increment has a known conditional second moment before testing whether the two trees agree. Discarding failed histories can only decrease the integral of its square. This sharpens the coupling estimate, and keeping the dyadic terminal length saves more when summing over scales. A certified lower bound of **3.08 throughout $[2^{20},2^{21}]$** for the capped mean would suffice. The [finite test](cart-finite.md) for the full risk and the continuum lower bound on the capped score both remain open.

**Testing the starting octave.** An [adaptive branch calculation](cart-branch.md) reuses one Brownian path for ancestor and child searches. It bounds the contribution of unresolved regions from below. [Floating-point pilots](../sim/cart/branch/README.md) gave means of 3.183 to 3.233 at four physical lengths $2^{20+j/4}$, $0\le j<4$, with standard errors about 0.026. [CartBranch.lean](../lean/HaarRisk/CartBranch.lean) checks the underlying deterministic cell and charge comparisons. These trials do not establish the mean at any length.

A [phase comparison](cart-grid.md) reduces coverage of the starting octave to 262,145 sites for the capped score. The [fixed-length test](cart-anchor.md) rejected $B(2^{20})\le3.08$ with a mean lower score of 3.154792 in 16,384 fresh trials. The test has a false positive bound of 0.0001 under the listed assumptions. [CartAnchor.lean](../lean/HaarRisk/CartAnchor.lean) verifies the statistical implication. The sampling and rounding analysis requires independent review. This experiment supplies evidence at the first site only.

**Intervals of lengths.** The [shared-path sweep](cart-sweep.md) divides the starting octave into 4096 closed intervals of width 256. Brownian scaling changes just the drift parameter in the reference score. One path can bound many lengths, splitting the search where competing peaks matter. In a floating-point pilot over the full octave, 576 paths gave interval means of 3.131 to 3.340 with marginal standard errors up to 0.075. These exploratory data leave the minimum unresolved. [CartSweep.lean](../lean/HaarRisk/CartSweep.lean) checks the scaling and witness comparisons, the joint test for a continuum of lengths, and the conditional gap above 3.018 given the full interval bounds and the doubling estimate.

**Full octave result.** All 4096 closed intervals passed the [joint randomized test](cart-peaks.md#5-outcome). The [first 128](cart-sweep.md#6-recorded-result-and-remaining-scope) and the [remaining 3968](../sim/cart/branch/README.md#recorded-octave-decision) each used 16,384 fresh paths. The lowest sample mean was 3.157071. The second part passed at the first of two allowed looks. Under the stated assumptions this rejects the existence of any $R\in[2^{20},2^{21}]$ with $B(R)\le3.08$ at level 0.0001.

If $B\ge3.08$ there and the sharper alignment estimate holds, then $LC\ge3.04011734$ for every $R\ge2^{20}$. This would put the optimally pruned CART cost **more than 1.33% above the equal-bin benchmark**. [CartPeaks.lean](../lean/HaarRisk/CartPeaks.lean) checks the decision rule. [CartAudit.lean](../lean/HaarRisk/CartAudit.lean) checks the stronger conditional risk implication. The statistical evidence does not establish the deterministic expectation inequality or validate the probability model, numerical implementation or sample transfer.

**Deterministic route.** For the sign alone, 3.040 on the starting octave suffices under the audited doubling estimate. The [one-branch calculation](cart-spine.md) omits the sibling's saving and credits capped payments on successively longer prefixes. A [short-interval argument](cart-short.md) stops the search at 0.67 and prices the terminal interval by length, with an expectation allowance of 0.000077. The resulting sufficient target is **3.0401 for the modified mean**, with at most 52 cuts. The [mesh pilots](../sim/cart/spine/README.md) gave 3.097 to 3.158 on shorter trees.

The [prefix probability draft](cart-spine.md#3-a-probability-calculation-for-a-prescribed-prefix) uses Brownian bridges between successive cut locations, keeping the constraints of every relevant ancestor. The [quadrature checks](../sim/cart/spine/README.md#conditional-mass-check) are approximate. A [rational lower sum](cart-central.md) through 16 or 17 near-midpoint cuts gives only about $1.29\cdot 10^{-37}$. Capturing enough of the earlier split distribution to reach the target remains open.

**Direct test on short trees.** A [second paper reduction](cart-gate.md) bypasses the starting octave and all later comparisons between trees. It would give $LC(R)>3.0005$ for every $R>96$ from a uniform bound of 3.001 on a bridge with at most two inherited upper constraints. The terminal lengths are 32 to 96 and at most 18 cuts on one branch are needed. The [contact limit](cart-contact.md) removes the strip and pin parameters. It suffices to count payments through eight cuts and drop any unfinished subtrees if that shorter score clears the same threshold. In [47 mesh runs](../sim/cart/gate/README.md) the lowest eight-cut mean was 3.123. That state gave 3.176 on a finer mesh. The uniform expectation inequality remains open.

**Deterministic lower sums.** A [signed auxiliary tree](cart-signed.md) gives a first uniform lower bound of 0.2953 on the eight-cut contact mean, improving to 0.4634 at length 33. Applied directly to full pruning, the paper argument gives $LC(R)\ge0.6028$ for every $R\ge1.5$. The [integer calculation](../sim/cart/gate/README.md#reproducing-the-uniform-lower-sums) bounds continuous searches. The estimates are far short of the equal-bin benchmark of 3. A [two-test alternative](cart-signed.md#6-a-sharper-integral-using-the-height-of-the-negative-peak) retains the height comparison with the competing negative peak. It gave means of 3.111 to 3.309 in [12 paired mesh runs](../sim/cart/gate/README.md#where-the-uniform-bound-loses-credit). The [joint extrema calculation](cart-wedge.md) now gives 0.3102 for those two tests and 0.3861 with a guaranteed partial payment on small negative wins, uniformly over the eight-level terminal states. The corresponding direct bound on full pruning is $LC(R)\ge0.7508$ for $R\ge1.75$. The desired 3.001 lower bound remains open.

**Using the midpoint.** A [distant signed split with little noise](cart-midpoint.md) forces a Brownian crossing even after earlier upper tests. The resulting computer-assisted paper argument gives **0.4747** uniformly for the eight-cut test and **0.6349** at length 33. A separate Gaussian calculation improves the latter to **0.6802** for the two consecutive-ancestor pilot states 9 and 12. The midpoint argument gives $L(C(R)-1/R)\ge0.785$ for $R\ge96$, excluding common root noise. Restoring it gives **$LC(R)>0.7919$ for every $R>0$** and $\liminf_{R\to\infty}LC(R)\ge0.7919$. These deterministic estimates await review and leave the comparison with 3 open.

**Combining thresholds.** [One history for all layers](cart-layers.md) uses how the probability of each upper cap affects several thresholds at once. The paper bound for the eight-cut test increases to 0.5836 uniformly and 0.7509 at length 33. With the original root noise included, $LC(R)>0.9228$ for all $R>0$ and $\liminf LC(R)\ge0.9228$. [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) proves the finite assignment inequality. The integral and numerical bound are still subject to review.

**Conditioning on a low midpoint.** A [two-sided barrier](cart-barrier.md) improves the large-node argument. Its eight-cut bounds are 0.6056 uniformly and 0.7662 at length 33. The full-pruning lower bound increases to 0.9464, including in the limit inferior.

**Accounting for both child lengths.** The [child-dependent bound](cart-shape.md) is $LC(R)>1.0016$ for every $R>0$ including root noise and $\liminf_{R\to\infty}LC(R)\ge1.0016$. Before testing a noise threshold, credit the extra cost already guaranteed by the candidate pair of children. With 256 layers the eight-cut estimate reaches 0.6589 uniformly, 0.8120 at length 33 and 0.8505 for pilot states 9 and 12 there. The Brownian argument and computation await review. The benchmark of 3 remains open.

**Keeping the parent constraint.** The [longer child](cart-parent.md) inherits an upper constraint from the winning split through its own midpoint. Even the part before its search begins changes the law on its search window. Retaining this constraint gives **$LC(R)>1.0214$ for every $R>0$** including root noise and $\liminf_{R\to\infty}LC(R)\ge1.0214$. The eight-cut lower sums are 0.6836 uniformly and 0.8420 at length 33. Four additional interior tests left the full minimum unchanged to six decimal places. [CartParent.lean](../lean/HaarRisk/CartParent.lean) checks the geometry and payment algebra. The conditional probabilities and integer computation are paper arguments awaiting review. The equal-bin question remains open.

**Splitting the parent noise into ranges.** The [82-range calculation](cart-ranges.md) in the Brownian model gives **$LC(R)>1.0420$ for every $R>0$**, including common noise, and $\liminf_{R\to\infty}LC(R)\ge1.0420$. Signed noise ranges give a sharper constraint on the longer child. The shorter child can use the first-quarter constraint too if it takes at least a third of the parent. At 42 ranges the full bound is 1.0347 with the longer child alone and 1.0418 with both eligible children. The latter gives 0.7107 uniformly for eight cuts and 0.8712 at length 33. The full 1.0420 uses 82 ranges. [CartRanges.lean](../lean/HaarRisk/CartRanges.lean) checks the wall, range and payment inequalities and the implication from the numerical bounds. The Brownian selection and computer-assisted lower sums await review. The benchmark of 3 remains open.

**Which ancestor constraints matter?** A [three-wall proposal](cart-walls.md) keeps the two endpoint constraints and at most one extra upper wall. It drops a child payment if more information would be needed. A stronger stopping rule handles nonpositive signed maxima. In [seven paired mesh runs](../sim/cart/gate/walls.csv), the observed mean score loss from this rule for discarding children was below 0.00013 with one extra wall and between 0.070 and 0.106 with endpoint walls alone. These data leave the deterministic lower bound unchanged. [CartSigned.lean](../lean/HaarRisk/CartSigned.lean) checks the stopping and omitted-wall payment inequalities.

**Integrating the last two cuts.** On [four selected incoming states](cart-integral.md), finite-grid integration agreed with direct bridge draws. An independent [integer calculation](../sim/cart/gate/enclose_four.md) encloses the one- and two-cut means on one four-cell example, even with small changes to the walls. The [continuous monitoring diagnostic](../sim/cart/gate/wall_contact.md) finds a discard missed at 16 cells and a substantial change in the probability of a positive signed maximum. [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the fixed-pin integrands given product laws, conditional mean bounds, and a polygon comparison given individual chord bounds.

**Continuous stopping probability.** The [computer-assisted sign bounds](cart-contact-sign.md) cover all four restored wall examples. The probability of a positive maximum is strictly smaller under continuous contact monitoring than on a 16-cell grid in each example. On path 1346 it is between 0.077459 and 0.078780, compared to 0.095371 to 0.095372 on the grid. The competing lower-wall event has conditional probability below $10^{-12}$ on all four rows. This bounds the entire stopping contribution. Lean checks several deterministic implications including the probability and payment intervals under mass and strip bounds. The probability analysis and the [integer calculation](../sim/cart/gate/certify_contact.py) await independent review. These four examples do not enter the uniform long-root bound.

**Positive winners.** The [joint height and location calculation](cart-positive.md) bounds two signed cuts under continuous monitoring. On all four restored examples the second cut adds strictly positive credit. With the three-wall rule the two-cut lower bounds are at least 95.45% of the respective starting biases. The increase also stays positive under [small envelope perturbations](../sim/cart/gate/contact_family.csv) at fixed lengths with full history retained. [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks several deterministic reductions. The probability and computational arguments await review. Extending these bounds to earlier generations and covering all reachable histories remain open.

**Full-history subtrees.** A [first-exception argument](cart-subtree.md) groups the first bad descendants after the initial two levels by the start of their search window. With a fresh horizon of two to five cuts and every inherited constraint retained, the draft bounds recover at least 99.81% of bias on the same four examples. The argument needs review. It gives no frequencies for these examples and cannot be substituted directly at the original remaining horizons.

**Competing peak.** A [separate price for a witnessed crossing](cart-witness.md) allows the location dependence and the negative peak to be integrated separately. In nine paired pilots, lengths from 2 up to 5 contributed roughly 80% of the score above the signed floor. The smallest mean with 512 subintervals for witnesses and a shorter horizon below length 2.25 was 3.071. These are mesh diagnostics. The gap between these diagnostics and a uniform expectation bound remains open.

**Continuous peak witnesses.** A [computer-assisted calculation](cart-witness-bounds.md) using [error bounds for cutoffs at knots](cart-knot-error.md) covers four selected contact states of lengths 2.5 to 4.5, including a gap between inherited walls. Testing the competing peak at 34 sites gives strictly positive local credit above the actual floor on every row. The direct gain lower bounds range from 0.1081 to 0.7000 in raw units. Two location tests improve each total lower bound. Lean checks five reductions. The analytic and numerical arguments await review.

**Both children.** [Using both endpoint lines](cart-propagation.md) gives lower bounds on the remaining signed score at all four starting laws, with separate bounds on immediate visits to lengths in $[2,5)$. At length 4.5 the child contribution rises from 0.7486 with neither line to 1.0411 with both. We still need control of which starting laws occur and how often.


## Tiling by selected intervals

**Paper.** The following reductions are by an AI agent, unrefereed. No human has read this. The strict inequality for one long root remains open.

Measure lengths in blocks of $L=2\sqrt[3]6$. On this scale write $W(t)$ for standard Brownian motion (the original motion at $Lt$ divided by $\sqrt L$). An interval $I=[s,s+r]$ has bias $4r^3$ and squared noise $X_I^2=(W(s+r)-W(s))^2/r$. At a split of fraction $p$ write
$$Z_I(p)=\frac{p(W(s+r)-W(s))-(W(s+pr)-W(s))}{\sqrt{rp(1-p)}}.$$
CART maximizes $(\sqrt{12r^3p(1-p)}+Z_I(p))^2$ on $[1/4,3/4]$. Let $C(I)$ be the infimum of the sum of leaf biases and squared noises over finite prunings, allowing the cheapest choice at ties. We seek
$$\liminf_{B\to\infty} E C([0,B])/B>3.$$

### A uniform cutoff

For $a>0$ define $K_a(I)=0$ if $r\le a$. Otherwise take the minimum of $4r^3$ and
$$Z_I(p)^2+K_a(I_l)+K_a(I_r)$$
over maximizing cuts $p$, with children $I_l,I_r$. Put $C_a(I)=X_I^2+K_a(I)$. Then for every path
$$0\le C(I)-C_a(I)\le 4a^2 r.$$
Indeed the two child squared noises sum to $X_I^2+Z_I(p)^2$. Dropping all remaining costs except the incoming squared noise gives the lower bound. Stopping at every surviving frontier node $J$ adds at most $4|J|^3\le4a^2|J|$ there. These nodes are disjoint. The bound holds for any fixed finite candidate sets with middle-half splits, taking the stopping bias at an unsplittable node above the cutoff. With $a=1/8$ the error is at most $1/16$ per block regardless of starting length.

### A finite window sufficient for all larger roots

Fix $R>a$ and $3<c\le 4R^2$. Give an interval $I$ of length between $R/4$ and $R$ the cost per block
$$q(I)=\min(c,C_a(I)/|I|).$$
On two-sided Brownian motion tile a window $[0,T]$ with consecutive intervals of these lengths. Allow the first and last tiles to extend beyond the window. Minimize over **all** such tilings, including ones selected after seeing the whole path, and put
$$A_T=\min\sum_I |I\cap[0,T]|q(I).$$
Only the path on $[-R,T+R]$ enters this quantity. Let $H_T$ be the minimum when both ends must match exactly, defined for $T\ge R/4$. Any length $s\ge R/4$ can be tiled exactly by $\lceil s/R\rceil$ equal pieces.

**Paper proposition.** For every $B\ge R$,
$$\frac{E C([0,B])}{B}\ \ge\ \gamma(R,a,c)
=\sup_{T>0}\frac{E A_T}{T}
=\inf_{T\ge R/4}\frac{E H_T}{T}.$$
For $T\ge R/4$ the two finite ratios differ by at most $5cR/(2T)$. For fixed $a,c$ the bound $\gamma$ is nondecreasing in $R$ on the stated domain. Thus **one** verified $E A_T>3T$ suffices for the long-root conjecture. Conversely $E H_T\le 3T$ would rule out this choice of $R,a,c$ for the test.

**Proof.** Follow each branch of a pruning to the first node of length at most $R$, or to an earlier stop. Every first node has length at least $R/4$ by balance. Its whole pruned subtree pays at least $C_a(I)$. In particular it pays the actual incoming squared noise, whose expectation at a selected node need not be one. An earlier stop of length $s>R$ costs at least $4s^3\ge cs$, enough to pay for any exact tiling of that interval. Together these give an exact tiling of the root, so $C([0,B])\ge H_B$ pathwise.

Concatenating exact tilings gives subadditivity of $E H_T$. Restricting a covering tiling to two subwindows, charging the straddling tile proportionally, gives superadditivity of $E A_T$. Both use stationarity of increments. For any fixed $s\ge R/4$ use copies of length $s$ and a remainder in $[R/4,R/4+s)$ to see that $E H_T/T$ tends to its infimum. For $A_T$ use copies of any positive length and discard the remainder to obtain convergence to the supremum.

Clearly $A_T\le H_T$. To go the other way, remove the portions of tiles crossing either boundary. If a resulting nonempty gap is shorter than $R/4$, absorb the adjacent whole tile, if available. Each end then needs at most $R+R/4$ of repair. If no whole tiles remain, retile the entire window, whose length in that case is at most $5R/2$. Every repair costs at most $c$ per block. Thus $H_T\le A_T+5cR/2$, proving the equal limits.

Finally compare two scales $R_1<R_2$. In an exact tiling at the larger scale keep tiles of length at most $R_1$. For any longer tile charged at the cap, retile at scale $R_1$. Otherwise follow its minimizing cutoff tree to the $R_1$ frontier or earlier stops as above. The frontier subtrees still include their incoming noises by the split identity, and the free cutoff cannot intervene before this frontier since $a<R_1$. This proves $H_T(R_1)\le H_T(R_2)$ and hence monotonicity.

All minima are measurable. Depth is bounded because lengths shrink by a factor at most $3/4$. The graph of maximizing cuts is closed under uniform path convergence and moving endpoints of positive limiting length. Minimizing lower semicontinuous costs over these compact choices preserves lower semicontinuity by subsequence extraction. At the cutoff the free value zero preserves this property for $K_a$. The tiling parameters also range over compact sets with at most $4(T+2R)/R$ tiles, admitting endpoint contacts of zero overlap.

### A finite approximation for the tiling test

Adapt the [Gaussian boxes for a prescribed root](cart-finite.md#4-one-sided-path-approximation-at-each-grid-point). We need convergence even when the minimizing tiling deliberately selects ties. Take rational parameters and divide the extended window of length $h=T+2R$ into $n$ equal cells. Anchor the path at the left endpoint. Round its grid values to multiples of $1/n$, declaring overflow beyond $[-n,n]$. Let $P$ interpolate the rounded values. Outside overflow and an event of probability at most $2n\exp(-2\sqrt n/h)$, the uniform error is at most $e_n=1/n+n^{-1/4}$. Indeed the unrounded interpolation residuals are bridges of duration $h/n$. Apply reflection in both directions and sum over cells.

For each nonoverflow vector minimize the window cost with these relaxations.

* For each proposed split, allow each path value to vary within $e_n$ of $P$ there. Keep the same endpoint values within one comparison. Test the maximizing inequality against just $n+1$ equally spaced fractions including the ends of the middle half. The proposed winner itself can be anywhere in the middle half.
* Keep the stopping option everywhere and allow free refinement at lengths at most $a$. Permit paid splits at lengths at least $a$, including equality for closed constraints. Within each tile add its incoming squared noise, all paid squared contrasts and the biases of ordinary stops, using independent bands for different terms. Then cap and weight as in $A_T$.

Call the minimum $V_n$, taking zero on overflow. This is a finite family of compact optimizations over real algebraic constraints. Tree size is bounded independently of $n$ and evaluated lengths are bounded away from zero. The actual path is feasible on the good event, so
$$E A_T\ge E V_n-cT\min(1,2n\exp(-2\sqrt n/h)).$$
The right side needs only Gaussian box probabilities and the finite minima.

This bound tends to $E A_T$. Almost surely overflow eventually ceases and the error events are summable. Along a subsequence attaining the lower limit extract converging tile endpoints, fixed tree shapes and converging cuts. The interpolants converge uniformly to the path. Thus every evaluated value converges to the true one at its limiting location. Approximate any competing fraction by grid fractions to see that every limiting split is a true maximizer. A paid split at equality can only increase cost compared with the free frontier. Hence the limiting cost is at least $A_T$. Eventual feasibility gives the reverse inequality, and $0\le V_n\le cT$ gives convergence in mean. This proves finite certifiability if the tiling test has a strict gap. Direct enumeration could be prohibitively expensive.

**Simulation.** The [shortest path calculation](../sim/cart/README.md#cheapest-tiling-on-the-same-path) compares a single root with the cheapest exact tiling of the same path at $a=1/8$, $c=8$. On a coarse mesh of 32 cells per block, $T=64$, allowing every mesh endpoint saved $1.088,0.802,0.539,0.346$ per block for $R=4,8,16,32$ respectively. Even the single root averaged only 2.942 on these 16 paths.

With 512 cells per block, $T=256$ and 32 paths the single root averaged 3.233. Restricting tile endpoints to multiples of eight blocks gave 3.112 at $R=32$ and 3.170 at $R=256$. The paired savings were $0.121\pm0.006$ and $0.063\pm0.006$ (one standard error). Allowing more endpoints can only reduce the tiling cost. Neither these restricted minima nor the coarse mesh results certify a continuum gap.

### How much can unrestricted placement save?

**Paper, conditional on the fixed-root estimates.** The argument below is by AI agents. Two other AI agents checked this reduction. The fixed-root estimates still need independent review. No human has read this. It reduces the strict inequality to a finite expectation in both directions. It does not evaluate that expectation.

Write $Q(s)=L P(\log_2 L+s)$ for the [periodic profile](cart-long.md#1-statement-and-consequence-for-equal-bins) in block units and $m=\min Q$. We use the following input for some $0<\rho\le 1/2$ and every $0<\eta<\rho$:
$$
 E|C([0,s])/s-Q(\log_2 s)|=O_\eta(s^{-\eta}),\qquad
 Q\text{ is Hölder of order }\eta.
$$
The [first coupling](cart-long.md) gives $\rho=1/8$ by Cauchy–Schwarz. The [recovery argument](cart-recovery.md#1-conclusions) gives $\rho=1/2$ by the variance bound. Both are paper drafts. At deterministic endpoints the [uniqueness argument](cart-finite.md#why-the-lower-approximation-converges) identifies the cheapest tie convention with the fixed-root convention.

**Uniform placement bound.** For every $0<\beta<\rho$ and $D>0$, except on an event of probability $O(R^{-D})$, simultaneously for all intervals $I\subset[-R,R]$ of length in $[R/4,R]$,
$$
 \left| C(I)/|I|-Q(\log_2|I|)\right|\le A_{\beta,D} R^{-\beta}. \tag{U}
$$
The [exponential estimate](cart-barrier.md#exponential-concentration-of-the-actual-pruning-cost) strengthens (U) for the recovery input and also controls the lower tail after arbitrary initial upper tests. To isolate the gain from placement alone, let $\mathcal I_R$ consist of the intervals in (U) containing zero. Then
$$
 0\le \inf_{I\in\mathcal I_R} E[C(I)/|I|]
       -E\inf_{I\in\mathcal I_R} C(I)/|I|
 \le O_\beta(R^{-\beta}).
$$
Indeed the length range covers a full period. Choose a deterministic interval at the minimizing phase for the first term and use (U) and nonnegativity for the second. The infimum is measurable by the same compactness argument as for the tiling, since the full cost is the limit of the cutoff costs with uniform error on compact length ranges.

**Whole tilings, with either boundary convention.** The same gain bound holds uniformly in the window length $T$ for the full cost. For a tiling $\pi$ put
$$
 Z_\pi=\frac1T\sum_{I\in\pi}|I\cap[0,T]|\frac{C(I)}{|I|}.
$$
Take either the covering or the exact tilings above, whenever feasible. Then
$$
 0\le\inf_\pi E Z_\pi-E\inf_\pi Z_\pi=O_\beta(R^{-\beta}).
$$
Indeed replace the cost per block by the deterministic profile at the tile length. At each point $x$ the error is at most the worst absolute deviation in (U) translated to $x$. This envelope has expectation $O_\beta(R^{-\beta})$. On the exceptional event use Cauchy–Schwarz and the bound by a constant times one plus the average squared local oscillation on $[x-R,x+R]$, from the [unit-scale pruning](cart-long.md#2-two-facts-about-large-nodes). Its second moment is uniformly bounded by Jensen. The supremum is universally measurable by projection of Borel sets over the compact endpoint domain. Integrate this single envelope over the window and divide by $T$. It bounds the error simultaneously for every tiling, hence also for either order of expectation and minimization. The deterministic profile gives the same answer in both orders. Capping each cost per block preserves the argument since clipping is 1-Lipschitz. Giving free refinement at $a$ can raise the placement gain by at most $4a^2$, since every tiling cost falls by between zero and that amount.

For fixed $c>m$ and sufficiently large $R$,
$$
 m-4a^2-O_\beta(R^{-\beta})\le
 E\inf_{I\ni 0,\ R/4\le|I|\le R} q(I)
 \le \gamma(R,a,c)\le m.
$$
The left inequality uses the cutoff bound. Integrating the pointwise infimum over a window and using stationarity gives the middle inequality. The last follows by taking arbitrarily large deterministic roots at the minimizing phase. Even the expected cost per block of a prescribed tile at a minimizing phase in $[R/4,R]$ exceeds the infimum by at most $4a^2+O_\beta(R^{-\beta})$, using the uncapped full cost for the prescribed tile. Comparison to a different phase can include the variation of $Q$.

Thus $m>3$ **if and only if** for some finite $R,a,c$ the pointwise expectation exceeds 3. The same equivalence holds for the window test $E A_T>3T$, even with $T=1$. Rational parameters suffice by the displayed bound. In the [finite approximation](#a-finite-approximation-for-the-tiling-test) one may minimize over a single tile containing zero instead. The constants here give no practical size for $R$.

#### Why a selected endpoint has a manageable cost

Use $V=-W$ in the present block coordinates. A contact of slope $k\ge0$ means a point $x$ with
$$V(y)-V(x)\le k|y-x|\qquad(|y-x|\le1).$$
Let $\mathcal A$ be the contact set. For two contacts $x<y$ more than four apart, erase the fluctuations on the first and last unit of $[x,y]$ by linear interpolation, keeping the total increments. Denote the resulting increment path starting at zero by $U_{xy}$. For every nonnegative Borel test $f$ of endpoints and this path, supported on bounded endpoint ranges with separation greater than four,
$$
 E\sum_{x,y\in\mathcal A,\ x+4<y} f(x,y,U_{xy})
 \le C E\int f(x,y,U_{xy})
 (1+k+|Z_l|)^2(1+k+|Z_r|)^2\,dx\,dy. \tag{C}
$$
On the right the endpoints are deterministic, and $Z_l,Z_r$ are the increments of $V$ on the two end units. The right interior strip is read backwards in the reflection calculation, which does not change the absolute value. In particular restrictions $|Z_l|,|Z_r|\le k$ cost only $O((1+k)^4)$ in density.

To prove this, cover each endpoint by a cell of length $d<1/4$. Conditional on its internal increments, let $u$ be their oscillation plus $kd$. A contact forces both outward paths from the two edges of this cell to lie below $u+kt$ up to $t=1-d$. These two motions have independent increments on disjoint strips, also disjoint from the corresponding strips at the other cell. For $b=1-d$ the density at $z$ on either strip under the restriction is, by bridge reflection,
$$
 \phi_b(z)\big(1-\exp(-2u(u+kb-z)/b)\big)_+
 \le 4u(u+k+|z|)\phi_b(z),
$$
where $\phi_b$ has variance $b$. Integrate out the exterior strip. For the interior strip retain only its total increment. Since $E u^j=O_j(d^{j/2})$ for $1\le j\le4$ as $d\downarrow0$ at fixed $k$ (take $k\sqrt d\le1$), the resulting density is bounded by $C d(1+k+|z|)^2\phi_b(z)$ with absolute $C$. The one-cell bound integrated in $z$ also proves local finiteness almost surely by counting occupied dyadic cells and Fatou.

For clarity, apply the two-cell bound first to bounded nonnegative continuous tests of compact endpoint support, rescaling path time to $[0,1]$. Evaluate at the inner cell edges, interpolating the two end strips of length $b$ and using the untouched increments in between. This test is independent of the discarded fluctuations given the retained increments. Each pair of occupied cells contributes once. By continuity and local finiteness the sums converge to the contact sum (use half-open cells). On the right the two factors $d$ give Riemann sums, converging by Brownian continuity and Gaussian moment bounds. Fatou gives (C), and domination of finite Borel measures extends it to all such Borel tests. The contacts are measurable from local increments by compactness, and can be enumerated in order on each compact interval.

#### Proof of the uniform placement bound

Put $h=\log R$. Work on the [oscillation event](cart-long.md#2-two-facts-about-large-nodes) on $[-2R,2R]$, taking its constant large enough for failure $O(R^{-D})$. The event bounds every increment over distance $t$ by $A\sqrt{h(1+t)}$. We use it for deterministic comparisons, never as a conditioning event. For every length at least a fixed positive power of $R$, simultaneously:

* The cost per block is $O(h)$ by stopping at lengths between $1/4$ and one. Stopping at the large node itself is too expensive.
* Every winning cut is within $O(h)$ of the midpoint and is a contact for $k=A' h$. Indeed the [large-node derivative estimate](cart-long.md#2-two-facts-about-large-nodes) bounds the derivative of the smooth part added to the Brownian path by $O(h)$ within one unit of any winner. This neighborhood lies in the search window. The estimates apply after the fixed change of units, using the node length as the large parameter since its logarithm is comparable to $h$. Increase $A'$ to cover the unit increments too.

For any interval of length $s$ comparable to a fixed positive power of $R$, replacing the two end units by straight lines changes its cost per block by at most $O(h/\sqrt s)$. Indeed the modified path obeys the oscillation bound with an enlarged constant. Through $\lfloor(\log_2 s)/2\rfloor$ levels every node must split and every length is its nominal dyadic length plus $O(h)$ by the geometric series of midpoint errors. The search windows miss both modified strips, and all node endpoint values agree. Thus the sets of possible split trees through these levels agree exactly. For each tree only the two extreme frontier intervals can differ in cost. Their combined length is $O(\sqrt s)$, so minimizing on both sides gives the assertion even at ties. On a fresh interval the same comparison holds off an event of probability $O(R^{-D})$ by the same oscillation bound.

Fix $0<\delta<1$, $N=2^{\lfloor\delta\log_2 R\rfloor}$ and $S=R/N$. For every root in (U) grow $\log_2 N$ levels. Each frontier length is $|I|/N+O(h)$ and each endpoint is within $O(h^2)$ of its nominal position by accumulation along an address. Round the original endpoints to integers. There are $O(R^2)$ rounded pairs. For each such pair the $N+1$ nominal positions, padded by $A'' h^2$, still contain all corresponding endpoints.

For each interior frontier interval (exclude the first and last), consider all pairs of contacts in its two pads with both unit totals bounded by $k$. Let $X_i$ be the maximum absolute deviation of interpolated cost per block from $Q(\log_2 s)$ at the pair's own length $s$, truncated at $C_0 h$, or zero for no pairs. Choose $C_0$ so the truncation never affects an actual pair on the oscillation event. In applying (C) compute cost with the sign reversed back from $V$ to $W$. The bound by the sum over pairs, (C), the fresh interpolation estimate and the assumed mean error give
$$
 E X_i=O_\eta(h^8 S^{-\eta}) \qquad (0<\eta<\rho).
$$
Here the two pads contribute $O(h^4)$ in area and the densities $O(h^4)$. The truncated cost deviation on exceptional fresh paths is at most $C_0 h$, and we can always take the oscillation failure exponent arbitrarily large. For each rounded pair the even indices are independent, as are the odd indices, since every variable uses only increments from the left pad minus one to the right pad plus one. None of these variables refers to the actual ancestry.

We now improve a uniform error exponent $b$ to any positive
$$
 b'<\min\{(1-\delta)\eta,\ \delta+(1-\delta)b\}.
$$
Start with $b=0$ and the bound $O(h)$, allowing a logarithmic factor also in the induction hypothesis. Assume the bound $O(h S^{-b})$ for all frontier intervals, with arbitrarily high polynomial probability. This follows from the preceding exponent at scale comparable to $S$ by covering $[-R,R]$ with $O(R/S)$ translated windows at each of finitely many scales (frontier lengths lie in $[S/8,2S]$). Use a sufficiently large failure exponent there. For the first step just use the oscillation event.

Replace $X_i$ by $Y_i=\min(X_i,U)$ with $U=C_1 h S^{-b}$. On the joint good event this still covers every actual pair by the preceding exponent and the interpolation estimate, since $b<1/2$. For either parity, independence and $E e^{Y_i/U}\le1+(e-1)E Y_i/U$ bound the sum by
$$
 (e-1)\sum_i E X_i+(D+4)U h
$$
except with probability at most $R^{-D-4}$. Take the union over rounded pairs and parities. Every root cost is the length-weighted average of its frontier costs for a minimizing tree. Each weight is $O(1/N)$, and the two extreme intervals have error at most $O(U)$ by the induction hypothesis. Periodicity and Hölder continuity change the profile at each frontier length by $O((h/S)^\eta)$ relative to the root. Restoring the end strips, the total error is therefore
$$
 O_\eta(h^8 S^{-\eta}+Uh/N+h/\sqrt S+(h/S)^\eta).
$$
This proves the improvement. Given $\beta<\rho$, first choose $\eta>\beta$, then $\delta>0$ with $(1-\delta)\eta>\beta$. As long as $b\le\beta$, the second limit exceeds $b$ by at least $\delta(1-\beta)$. Finitely many improvements reach $\beta$, proving (U).

### Measured gain from allowing every mesh endpoint

**Simulation.** The [paired sweep](../sim/cart/README.md#allowing-every-mesh-endpoint) uses the same paths, cap 8 and cutoff $a=1/8$ for both tilings. The column headed 8 restricts tile endpoints to multiples of eight blocks. The next allows every mesh endpoint. Both let CART search the full mesh inside each tile. The single root uses the cutoff without the cap. The saving is the difference between the two tilings with its paired standard error in parentheses.

| Cells per block | $T$ | $R$ | Paths | Single root | 8 | Every cell | Saving |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | 64 | 32 | 48 | 3.098 | 2.991 | 2.687 | 0.305 (0.009) |
| 128 | 64 | 32 | 16 | 3.129 | 3.003 | 2.710 | 0.292 (0.014) |
| 64 | 128 | 64 | 12 | 3.082 | 2.990 | 2.805 | 0.185 (0.011) |
| 256 | 32 | 32 | 8 | 3.203 | 3.123 | 2.924 | 0.199 (0.032) |

All four single-root means exceed 3. All four freely placed mesh tilings average less than 3. In the finest run the last refinement from every second cell to every cell still saved 0.0041 (0.0018). The means compare different rules on a mesh. The estimates have no certified error for the continuum, and the finest run has only eight independent paths. The earlier 512-cell experiment used a longer window and restricted endpoints. Its value above 3 cannot certify the unrestricted test.

**Simulation.** [Length cutoff runs](../sim/cart/README.md#free-refinement-below-a-fixed-length) at 2048 cells per block give 3.282 to 3.317 per block with $a=1/8$ on ten roots from 16 to 128 blocks, including lengths between powers of two. The equal-bin cost is 3. These are prescribed roots.

### Requiring the winning parent

**Paper.** [The ancestor test](cart-ancestry.md) gives a lower bound for every sufficiently long root up to an end correction. It uses a window of 256 blocks and allows every compatible endpoint. Lower tiles must come from a common CART tree within each larger group. The test needs no profile estimate. Two AI agents reviewed parts of the argument and code. No human has read it.

**Simulation.** [On a fixed mesh](cart-ancestry.md#test-on-fresh-paths) of 1,024 cells per block the test gives a 99.9% lower limit of 3.00947 for the long-root lower limit, assuming accurate independent samples. The [grouped score converges](cart-ancestry.md#convergence-of-the-grouped-experiment) as the mesh is refined, on paper. The [bridge experiment](cart-ancestry.md#tests-of-the-bridge-bounds) bounds the decrease in the expected grouped score by 0.004424 at 95% confidence, allowing for both runs and both questions. It also tests the continuous score directly. A deterministic lower bound on the [transformed mean](cart-ancestry.md#a-one-sided-comparison-with-continuous-cuts) remains open.

## What to verify next

1. Review [equation (1)](cart-two.md#2-a-one-sided-parent-boundary-and-a-two-sided-child-boundary), especially the limiting cell argument and how the parent constraint changes the child bridge.
2. Reproduce the [upper sums and error bounds](../sim/cart/two/README.md). The root and child bounds use different grids. The two reported sums were 1.369873011 and 0.584291245. Repeating the calculation reproduced the displayed digits.
3. Formalize the probability and numerical steps. [CartTwo.lean](../lean/HaarRisk/CartTwo.lean) checks the pruning reduction, the finite sum over child score bounds and the final comparison **assuming** the three expectation bounds. The sample transfer is on paper. From the repository root run

   ```sh
   lake build HaarRisk.CartAncestry HaarRisk.CartTwo HaarRisk.CartLong HaarRisk.CartFinite HaarRisk.CartLocal HaarRisk.CartRecovery HaarRisk.CartWindow HaarRisk.CartCancel HaarRisk.CartTilt HaarRisk.CartAlign HaarRisk.CartBranch HaarRisk.CartAnchor HaarRisk.CartGrid HaarRisk.CartSweep HaarRisk.CartPeaks HaarRisk.CartAudit HaarRisk.CartSpine HaarRisk.CartShort HaarRisk.CartGate HaarRisk.CartSigned HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
   lake env lean oracle/lean/CartCheck.lean
   ```

4. Check the [lattice jump estimate](cart-jumps.md), the marginal bridge laws under adaptive exposure and the two-address argument in [the recovery proof](cart-recovery.md). [CartRecovery.lean](../lean/HaarRisk/CartRecovery.lean) checks contraction from the two block bounds and the tail arithmetic.
5. Check [the height density envelope](cart-window.md#3-integrating-over-the-height) and [the last alignment step](cart-cancel.md#5-summing-over-histories). [CartWindow.lean](../lean/HaarRisk/CartWindow.lean) and [CartCancel.lean](../lean/HaarRisk/CartCancel.lean) verify deterministic comparisons and budget arithmetic under the stated bounds. The original one-pass proof uses this envelope.
6. Review the [Gaussian tilt argument](cart-tilt.md) and its [application to the conditional bridge](cart-align.md#3-a-tilt-bound-under-the-actual-conditional-law). This route bypasses the lattice tie count and height density envelope. [CartTilt.lean](../lean/HaarRisk/CartTilt.lean) and [CartAlign.lean](../lean/HaarRisk/CartAlign.lean) check finite sum identities, deterministic inequalities and a conditional gap certificate. The main numerical target is a certified continuum lower bound throughout an octave at a feasible length.
7. Check [the surviving-gap argument](cart-audit.md#3-the-surviving-gap) against the conditional bridge law at each fixed address. Lean checks the survival step given that law's second moment. Review the marginal path construction and the use of the good event when averaging addresses.
8. Reproduce the [rational checks and guarded fixtures](../sim/cart/branch/README.md#checks-without-drawing-new-paths). Review the [sweep enclosures and numerical allowances](cart-sweep.md#5-numerical-assumptions-and-checks). Review the [new sign comparisons and propagation across histories](cart-peaks.md#2-sharing-the-peak-search), and check the random input and floating-point assumptions independently. A deterministic replacement for the randomized mean test remains open.
9. Review the [fixed-grid tube bound](cart-short.md#3-a-fixed-grid-of-tests) and the simultaneous small-cell argument for the [prefix probabilities](cart-spine.md#justification-for-inner-corridors). [CartShort.lean](../lean/HaarRisk/CartShort.lean) and [CartSpine.lean](../lean/HaarRisk/CartSpine.lean) check the numerical implications and lower-sum rules given the probability inputs. An effective deterministic calculation will need to integrate or bound whole groups of high-level histories.
10. Review the [exterior conditioning](cart-gate.md#3-which-ancestors-can-still-constrain-the-path) and [contact limit](cart-contact.md#4-why-a-pointwise-limit-suffices). Check the [signed-tree reduction](cart-signed.md) and the [midpoint crossing bound](cart-midpoint.md). The uniform estimates still lose much of the small-node payment. Check the [coupled layers](cart-layers.md), [conditional barrier](cart-barrier.md) and [child-dependent thresholds](cart-shape.md). Review the [parent constraint and its entrance weight](cart-parent.md). Check the [signed noise ranges](cart-ranges.md), especially the use of both child constraints on the same split and the positive cap when the child value falls below the common floor. [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the finite-tree bound and the numerical implication assuming the probability estimates.

11. Check the [continuous contact laws](cart-contact-sign.md#4-error-of-integration), the [surviving mass recursion](cart-walls.md#carrying-the-surviving-mass-down-the-tree) and the [terminal table ceilings](cart-propagation.md#a-test-on-the-entire-table) including the [displacement argument at 48](cart-propagation.md#a-ceiling-using-all-nearer-candidates) against the [reproduction steps](cart-propagation.md#reproducing-the-calculation). Check that terminal maxima include every label before overwriting a cell.
12. Audit [the omission estimate (60)](cart-barrier.md#continuing-the-averaging-down-to-length-12), including exposure of earlier contacts and the change of pin law. Run `python3 -B -m unittest oracle.sim.cart.gate.test_cut_pressure.CutPressure.test_ancestral_deletion` from the repository root for the rational checks. These check constants and counts only.

## Related results

* [Pruning and coarsening](cart-width-literature.md) explains which earlier cuts an oracle may remove.
* [Kakutani and fixed hierarchies](haar-risk-lean.md) allow arbitrary pruning of prescribed balanced cuts. The lower bound near 0.686 is per unit length. It does not apply directly to empirical CART. [Finite menus](tree-histograms.md) also allow a global oracle to choose split locations using descendants.
* [Global fitting and CART](../note/adaptive-trees.tex) studies price pruning. [Minimum widths and counts](../note/cart-width.tex) searches midpoints of observation gaps. [Mirror and continuous cuts](../note/cart-limits.tex) treats tied fractions and absolute width floors. These unrefereed drafts address other growth rules. An absolute width floor allows fractions close to the ends of long nodes.
* [Earlier CART results](cart.md) cover divergence when cuts approach the ends and the effect of a shrinking window around the midpoint. Neither argument settles the fixed middle half on long intervals.
