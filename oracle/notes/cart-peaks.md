# A joint CART test on the starting octave

*Brownian model. This is a randomized test of a continuum of expectation inequalities. It relies on the sampling and rounding assumptions in the earlier experiments. Extending its interpretation to the risk gap also requires the alignment estimate.*

## 1. Target and design

Let $L=2\sqrt[3]6$ and $C(R)$ denote the mean per-length cost of optimal pruning in one middle-half CART tree of length $R$. Equal bins cost 3 per $L$. The [local charge argument](cart-local.md) gives a bounded score $Z_R\in[0,8]$ with $B(R)=E Z_R\le LC(R)$. The [alignment argument](cart-align.md) bounds the total possible loss of $B$ along subsequent doublings by less than 0.062 from $2^{20}$ onward. The later [audit](cart-audit.md) reduces the proposed loss to below 0.040. The probability arguments await review.

Test the single null
$$
 \exists R\in[2^{20},2^{21}]\quad B(R)\le3.08.
$$
Write $R=2^{20}a$ and use the fixed [closed intervals](cart-sweep.md)
$$
 D_i=[1+i/4096,1+(i+1)/4096]\qquad(0\le i<4096).
$$
The [first 128 intervals](cart-sweep.md#6-recorded-result-and-remaining-scope) already have a fixed test. Keep that decision. For the other 3968 intervals the following rule was set after the pilots and before generating the fresh paths.

| Indices | Physical lengths, including endpoints | Paths at each look | Threshold per product |
|---|---|---:|---:|
| 0–127 | $[1048576,1081344]$ | 16,384 | 10,000 |
| 128–4095 | $[1081344,2097152]$ | 16,384 and, only if needed, 32,768 total | 20,000 |

For each part use all its paths for all its intervals. Each score $X_{it}$ is a lower score for the **entire** interval on trial $t$, rounded down in units of $10^{-4}$. The decision product is
$$
 Q_i(n)=\prod_{t=1}^n[1+0.03(X_{it}-3.081)].
$$
Require every product of the first part to pass and every product of the second part to pass at a common look. If the first look for the second part fails, add at most one further batch of the same size, keeping all earlier paths in the product. A failure after that is a failure of this test.

## 2. Sharing the peak search

In [reference coordinates](cart-sweep.md#1-a-single-drift-parameter) the signed score is
$$
 S_\lambda(x)=\lambda l^2v_x/8+B_I(x)/v_x,\qquad
 v_x=\sqrt{1-4d_x^2/l^2},\qquad \lambda=a^{3/2},
$$
where $l$ and $d_x$ are the reference length and displacement from the midpoint, and $B_I$ is the chord residual. Work with the same endpoint boxes for all candidates within a search. Use the same reference Brownian path for every node, even when a later search overlaps observations from an earlier one.

**Picking witnesses.** Maximizing $|S|$ amounts to taking the upper envelope of the positive and negative score lines. Their winning slopes are ordered by drift for each fixed node. The [implementation](../sim/cart/branch/peaks.h) uses approximate intersections of observed lines to choose a piecewise constant witness as a function of drift. It looks for another leading site at an estimated crossing, recursing to depth five at most. For numerical stability it subtracts $\lambda l^2/8$ from both signed lines. On long nodes it need only propose positive lines for ranking. Both signs of every competitor are still tested.

Neither the intersections nor the rankings have to be correct. Every subdivision uses the **same numerical breakpoint** on both sides. If there is no useful split, assigning one arbitrary admissible witness to the entire range is valid. All witnesses must satisfy the integer common-domain test. If no site is available, keep refining.

**Time cells.** At a given dyadic depth, use one interval bound for the [witness coefficient](cart-sweep.md#1-a-single-drift-parameter) on a group spanning at most 16 cell widths. For each cell use its own chord and band. Discard the cell only if it loses for every piece of the drift range. A separate comparison to a nearby witness over the entire drift range can also exclude it. This additional comparison keeps the endpoint errors small near a close race between peaks of opposite signs.

**Opposite signs.** Fix one witness $z$ and one possible competitor $x$. Write $H=S_\lambda(z)$. Both $S_\lambda(x)$ and $H$ are increasing in $\lambda$. For $H$ positive throughout a piece, a negative winner requires $S_\lambda(x)+H\le0$ somewhere. This is possible only if the sum is nonpositive at the **left** endpoint. There the negative competitor must beat the positive witness, so the negative sign of the original cell test must survive there too. For a uniformly negative witness and a positive competitor use the right endpoint. The code conservatively allows either sign to survive the extra endpoint test. It does not tighten this way when the witness sign is uncertain. The ordinary two-sign test always applies.

**Assigning lengths.** Group the surviving final time cells into boxes. To discard a whole box for a range of physical lengths, use a single witness with constant sign on the range. Check that at each drift endpoint it strictly beats both signs of every candidate in the box. For any admissible fixed node and fixed competitor the two differences are affine, hence both remain strictly positive throughout. This argument is applied separately for every allowed realization of the node endpoints. It requires no monotonicity across different nodes.

If several boxes remain, bisect the group of length intervals as needed. Taking a hull of the remaining locations and path values is conservative. A very wide box can be dropped by marking the search unresolved. If time refinement becomes expensive or unresolved runs span more than two slabs, the [original search](cart-sweep.md#2-propagating-the-enclosures) can refine the affected range on the very same sampled path.

## 3. Propagation and error accounting

Process a branch level at a time. Two different ancestral histories can reach nearly the same reference interval after both original endpoints have been replaced. Take the hull of each endpoint's possible times and values before a shared child search. This only enlarges the feasible set. The calculation can extend across missing slabs, but it returns results solely to the requested intersections. A stopped history never acquires a descendant charge. A child saving may always be dropped. For instance, the sibling search can be omitted when the parent's lower noise bound already caps its lower gain.

The [slab pricing argument](cart-sweep.md#3-pricing-a-slab) is unchanged. For each fixed $a\in D_i$, induction on the searches gives $X_{it}\le Z_{2^{20}a,t}$ off the exceptional set. Time grouping uses outward bounds over the whole group. Final peak tests enclose $W(x)-W(z)$ by subtracting the padded witness value from the entire path-value box. The time difference uses padded tick conversion. The affine comparisons at the padded parameter endpoints are valid over their full interval, which includes the true range. Unpadded arithmetic only chooses witnesses, groups or early exits. The [anchor numerical allowances](cart-anchor.md#3-numerical-allowances) and [scale allowances](cart-sweep.md#5-numerical-assumptions-and-checks) still apply under the specified compilation and arithmetic assumptions.

Each path has one budget of 250,000 midpoint queries and one simultaneous [Brownian band](cart-branch.md#1-a-simultaneous-band-for-an-adaptive-tree). Every trial uses fresh random words under the [input assumptions](cart-anchor.md#2-coupling-the-input-bits). Unresolved charges may be lost. An ambiguous proposal zeroes the entire row. The probability allowance for a band failure or tail replacement is below 0.000006 per path. Consequently if $B(2^{20}a)\le3.08$ then for every $i$ containing $a$,
$$
 E X_{it}\le 3.08+8(0.000006)<3.081.
$$

## 4. One false positive bound

Under the null choose one witnessing length. If it lies in the first part, the overall pass event implies a false positive in the original fixed test. Otherwise take a fixed containing slab in the second part. At either planned sample size, independence across trials gives $E Q_i(n)\le1$. The probability of reaching 20,000 at that look is at most 0.00005 by Markov's inequality. Think of the second batch as available even when the procedure stops early. Summing over the two looks gives at most 0.0001. There is no sum over slabs or the two ranges. The bad length determines which bound to use.

This controls an erroneous joint conclusion in repeated use of the entire design under the stated assumptions. It is neither a posterior probability nor a conditional error guarantee given the earlier success. In particular it does not justify selecting a passing subrange after looking at the data.

If the [sharper doubling and cost bounds](cart-audit.md) hold, failure of a uniform gap $LC>3.040$ with positive slack would imply the null. The same test then applies to that implication. This last deduction concerns the long-root Brownian model. A transfer to a finite-sample risk theorem for one growing tree is a separate question.

[CartPeaks.lean](../lean/HaarRisk/CartPeaks.lean) checks the drift subdivision, opposite-sign endpoint test, strict affine comparison, integer product update, per-look bound, two-part decision and its conditional risk implication. The pathwise induction, Gaussian sampling argument, numerical analysis, software and experiment are outside Lean.

## 5. Outcome

**The full octave passed.** The 3968 remaining products all exceeded 20,000 at the first look. No second batch was drawn. The earlier 128 intervals also passed their original rule. In each part the same paths serve all columns. The two parts use different trials.

| Slab indices | Sample mean range | Weakest index | Floor of smallest product | Required |
|---|---:|---:|---:|---:|
| 0–127 | 3.168523–3.182941 | 2 | 5,895,541,055 | 10,000 |
| 128–4095 | 3.157071–3.230862 | 3572 | 24,477,464 | 20,000 |

The weakest second-part interval was $[1963008,1963264]$. Its scores sum to 517,254,491 units of $10^{-4}$. The second part used 99,951.42 midpoint queries per trial on average. No trial in either part exhausted the budget or hit an ambiguous random proposal. In both cases all 16,384 rows were retained, including zeros and partial scores. See the [records and replay commands](../sim/cart/branch/README.md#recorded-octave-decision).

Under the stated assumptions, the joint test rejects the existence of a length in the entire closed octave with $B(R)\le3.08$, at level 0.0001. No interpolation or extrapolation from sampled sites enters that test. The sample minimum 3.157071 is descriptive. The tested threshold is **3.08**.

If the tested bound and the [sharper doubling estimate](cart-audit.md#6-keep-the-terminal-length-in-the-sum) hold, then $LC(R)>3.040$ with uniform positive slack for every $R\ge2^{20}$. Compared with the equal-bin benchmark 3 this would give a relative gap of more than 1.33% even for perfect pruning. [CartAudit.lean](../lean/HaarRisk/CartAudit.lean) checks the stronger conditional implication for the same test. The randomized decision does not prove the deterministic mean inequality. Important remaining steps are independent review of the adaptive Brownian and numerical enclosures and of the alignment argument, and a deterministic lower bound if a proof without statistical error is required.
