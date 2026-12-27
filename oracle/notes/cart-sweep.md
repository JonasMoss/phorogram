# A continuum of CART root lengths on one Brownian path

*Brownian model. Mathematical reduction on paper with deterministic and statistical steps checked in Lean. The uniform expectation bound is open.*

The [alignment argument](cart-align.md) needs a lower bound on $B(R)=E Z_R$ throughout $[2^{20},2^{21}]$, where $Z_R$ is the [capped charge on one branch](cart-local.md). There is a direct alternative to the [262,145-site grid](cart-grid.md). Enclose the winning cuts for **intervals of lengths** while reusing one Brownian path. This avoids an interpolation loss. No continuity estimate on the selected branch is needed.

## 1. A single drift parameter

Take $R_0=2^{20}$, a Brownian motion $W$ on $[0,R_0]$ and an independent uniform $U$ there. For each fixed $a\in[1,2]$ use
$$
 R=aR_0,\qquad W_a(ax)=\sqrt a\,W(x),\qquad U_a=aU .
$$
This has the required law at each length. There is no independence requirement between lengths. Work in reference coordinates. For an interval of length $l$, write $d_x$ for the centered location, $v_x=(1-4d_x^2/l^2)^{1/2}$, $T$ for its Brownian increment and $B_I$ for its chord residual. The middle half in reference coordinates is unchanged. Divide the signed physical score by $\sqrt a$ to obtain
$$
 S_\lambda(x)=\lambda l^2 v_x/8+B_I(x)/v_x,\qquad \lambda=a^{3/2}.
$$

For fixed reference endpoints each signed score is affine in $\lambda$. If **the same signed candidate** dominates the absolute score of every competitor at both ends of a parameter interval, it does so throughout, by linear interpolation. Agreement of the optimal *values* alone would not suffice. We allow uncertain endpoints and multiple possible winners using interval bounds instead.

**Order of winning cuts at a fixed node.** Write $t=\lambda l^2/8$. Maximizing the absolute score is maximizing all the lines
$$
 \sigma B_I(x)/v_x+t\,\sigma v_x,\qquad \sigma\in\{-1,1\}.
$$
If $b_1+t_1 w_1$ and $b_2+t_2 w_2$ win at $t_1<t_2$, adding the two comparisons gives $(t_2-t_1)(w_2-w_1)\ge0$. This holds for any choices among ties. Since $v_x>0$, a change of winning sign can only go from negative to positive. While the sign is positive the winning absolute displacement from the midpoint is nonincreasing. While negative it is nondecreasing. These are [Lean results](../lean/HaarRisk/CartSweep.lean) `slope_order` and `direction`.

This gives a possible shortcut for future searches. When both parameter endpoints have the same winning sign, intermediate winners must lie in the two reflected strips between the endpoint radii. One must still check both sides. This argument requires the same reference node at the two parameters. It cannot compare descendants with different endpoints just because they have the same tree address. The experiments below use the interval identity directly.

For a witness $z$ in every possible middle half set $H=S_\lambda(z)$. The [witness identity](cart-branch.md#2-excluding-a-continuum-of-possible-cuts) becomes
$$
 \begin{aligned}
 v_x(S_\lambda(x)-H)&=W(x)-W(z)+(x-z)F_\lambda(x),\\
 F_\lambda(x)&=(d_x+d_z)
 \frac{4B_I(z)/(l^2 v_z)-\lambda v_x/2}{v_x+v_z}-T/l .
 \end{aligned}
$$
In the old formula, replace $1/2$ by $\lambda/2$, substitute $4H/l^2$ and combine the two drift terms **before** interval evaluation. In particular, uncertainty in $\lambda$ in this difference is multiplied by $x-z$. Apply the same chord and two sign tests with $F_\lambda$ and $H$ enclosed over the entire parameter interval. Every possible absolute maximizer survives on simultaneous band success. A split into smaller parameter intervals can inherit all earlier exclusions.

## 2. Propagating the enclosures

Use fixed closed slabs
$$
 D_i=[1+i/4096,1+(i+1)/4096],\qquad i=0,\ldots,4095 .
$$
The [sweep](../sim/cart/branch/sweep.cpp) can process many consecutive slabs together. Its groups may vary by trial, node and child. The slabs at which it reports lower scores are fixed in advance.

* Start with a common endpoint box at each end of a node and search one union of consecutive slabs. If the drift uncertainty is large compared with the current Brownian band at a surviving competitor, bisect the group at a slab boundary. Retry the entire current list of cells on each half. Previously sampled Brownian values persist, even if one half later chooses a different branch.
* At the final time resolution take the usual box of surviving maxima. Neighboring successful groups may be combined by taking hulls of the cut locations and path values, minima of lower bounds and maxima of upper bounds. This step does not assert equality of the cuts.
* Follow the common uniform tick only when its side is certain. Search both children for a possible charge. A charge can use different group boundaries for the two children as long as each bound applies to the slab being scored. An unresolved child contributes zero saving. As in the [one-length construction](cart-branch.md), termination drops future charges.

To see the invariant, fix any $a$ in any reported slab. Its actual reference endpoints lie in the initial boxes. At each search, all exclusions apply to $a$, whether performed on an ancestor group or the current group. A returned hull therefore encloses its actual cut. Taking another hull at a merge preserves this property. Every continued turn agrees with its uniform location, up to null events at tick boundaries. The argument allows ties and requires no common maximizer across a slab.

## 3. Pricing a slab

For reference child lengths $l_1,l_2$ at the cut $x$, set
$$
 G=l l_1 l_2/4,\qquad N=B_I(x)^2l/(l_1l_2).
$$
On dilation the squared split noise is unchanged and the bias reduction becomes $a^3G$. At any particular cut and its two child cuts the physical charge is
$$
 q_1=\min\{N,\ a^3G+(a^3G_L-N_L)_++(a^3G_R-N_R)_+\}.
$$
The cuts themselves can vary with $a$. For $D_i=[b,c]$ use the enclosed lower gains, the lower parent noise and upper child noises, and substitute $b$ for $a$. This gives a lower charge $q_-$ for every length in the slab. With $L=2\sqrt[3]6$ and $l\in[l_-,l_+]$, charge only if $b l_-\ge L/16$ and $c l_+\le16L$. Then add $Lq_-/(c l_+)$ and cap the final score at 8.

Thus for each fixed $a\in D_i$ the slab score $X_i$ satisfies $X_i\le Z_{aR_0}$ off the trial's exceptional event. All searches together use one query budget and one [band bound](cart-branch.md#1-a-simultaneous-band-for-an-adaptive-tree) per path. With exceptional probability at most $\delta$,
$$
 E X_i-8\delta\le B(aR_0)\le LC(aR_0).
$$
The useful statistic is the **minimum of the slab means**. Taking the minimum of the scores along each random path before averaging can be much more costly.

## 4. Joint decision

For a prefix of $m$ slabs, test the single null
$$
 \exists a\in[1,1+m/4096]\ \text{with}\ B(aR_0)\le 3.08.
$$
Use independent trials $t$ and the [fixed product rule](cart-anchor.md#1-the-null-and-the-decision-rule). Reject only if
$$
 \min_{0\le i<m}\prod_t [1+0.03(X_{it}-3.081)]\ \ge\ 10000 .
$$
If the null holds, choose any witnessing $a$ and a fixed slab containing it. At that slab the product has expectation at most one when $\delta\le0.000006$. The joint rejection event implies rejection there. Hence its probability is at most 0.0001. No union bound over lengths, uniform confidence band or assumption about dependence between columns is needed. The decision applies to the full prespecified range. It does not justify selecting a passing subrange afterwards.

[CartSweep.lean](../lean/HaarRisk/CartSweep.lean) checks the score and price scaling, endpoint comparison, witness identity, lower charge and weight inequalities, closed cover including the right endpoint, and joint test using [CartAnchor](../lean/HaarRisk/CartAnchor.lean). It also proves that the full 4096 slab bounds would give a uniform $LC>3.018$ with positive slack given the proposed doubling and cost bounds. The adaptive tree induction, probability law of the search, implementation and numerical allowances are outside those proofs.

## 5. Numerical assumptions and checks

The full-octave pilot uses ordinary rounding and a seeded generator. Its 576 paths are exploratory. Across the 4096 slabs the sample means ran from 3.131288 to 3.339529. The largest marginal standard error was 0.074995. This does not resolve the minimum. A path used 139,411 midpoint samples on average, versus about 49,000 for a single length in the earlier pilots. This comparison counts draws only. Many searches revisit stored cells.

For the separate guarded test choose $m=128$ and 16,384 fresh paths before looking at the data. This covers all physical lengths in $[1048576,1081344]$ or about 4.44% of the octave on the log scale. The target, stake, exceptional allowance and product threshold are unchanged from the [single-length test](cart-anchor.md). In particular a failed run cannot be retried under this guarantee. The following additional observations extend the [sampling and floating-point assumptions](cart-anchor.md#2-coupling-the-input-bits) to this range.

* Sample only on the reference root, with the same tick size, $10^{-9}$ path allowance, depth 61, band constant 3.6 and at most 250,000 midpoint queries **over the whole trial**. Reuse the path for every fork. Neither the order of querying cells nor the number of times they are revisited enters the exception bound. Ambiguity in the random sampler sets every column of the trial to zero.
* The endpoints $a=1+i/4096$ are exact binary numbers. The square root and multiplication for $a\sqrt a$ and the two products for $a^3$ each cost at most three units of roundoff in relative error before padding. The new drift terms in $H$ and $F$ use padded interval operations. No bounds depend on the accuracy of the witness ranking or the choice of when to fork.
* The inner band test rounds the endpoints of the physical length outwards. Multiply the lower gain of each node by the padded lower cube and round down before subtracting any upper child noise. Round that subtraction down before taking the positive part. All gains used here have positive length factors. The two remaining additions, minimum, length quotient, product and score accumulation involve nonnegative inputs. The same padding as in the anchor calculation covers these operations. Round negative lower bounds up to zero by nonnegativity of the charge. Truncate down to units of $1/10000$ after clipping.
* Abandoning a group with more than 1024 active cells only loses charges. The special case of an unscaled single-length search retains its original arithmetic. The [deterministic regression](../sim/cart/branch/test_sweep.cpp) checks a change between two positive peaks and one between opposite signs, over all 4096 slabs. It uses paths with exact linear chords below depth three. It exercises the search alone.

These are source-level arguments pending review. See the [run and verification instructions](../sim/cart/branch/README.md#sweeping-length-intervals).

## 6. Recorded result and remaining scope

All 128 slabs passed on the [16,384 fresh trials](../sim/cart/branch/sweep.csv.gz). The smallest sample mean was 3.168523 and the largest 3.182941. The smallest product was on slab 2, at least 5,895,541,055 against the threshold of 10,000. The decision uses exact integers. No path exhausted the midpoint budget or had an ambiguous proposal. Each path used 53,992 midpoint samples on average.

Under the stated assumptions this rejects the single null that **some** $R\in[1048576,1081344]$ has $B(R)\le3.08$, with false positive probability at most 0.0001. The range contains 11,638 of the former log-grid sites, including the left endpoint. The sweep tests all intervening lengths directly. This is a randomized test, and the numerical assumptions still require review.

If $B>3.08$ throughout the tested interval and the [alignment estimate](cart-align.md#1-bounds) holds, then for every integer $j\ge0$,
$$
 LC(2^j R)>3.018\qquad(1048576\le R\le1081344).
$$
Indeed the proposed total loss along any such sequence of doublings is less than 0.062. The same implication for every sufficiently long root still needs the remaining 3968 slabs. A future joint test could combine this prefix with separately valid tests for the rest by requiring every slab to pass. Failed slabs could not be discarded or replaced by repeated attempts.
