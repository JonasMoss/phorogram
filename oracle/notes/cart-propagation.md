# Passing signed CART payments to both children

*Brownian model, computer-assisted paper argument awaiting review. The four conditional bounds below carry no weights for reaching the starting nodes.*

## 1. What the four examples give

Start at each [restored contact state](cart-witness-bounds.md) with the remaining cut count in its exported name. Use the [two-test score](cart-walls.md#2-stop-at-a-nonpositive-signed-maximum) with a stop at a nonpositive signed maximum. Retain the full history below the starting state, with no rule discarding a child when more than three constraints matter. Stop first at lengths at most 0.67 and pay the bias, then at depth zero with payment zero. These conventions matter for comparing with a forced-stop budget. A bound for perfect pruning without a short cutoff would need the [short-loss correction](cart-gate.md) or a separate calculation.

The entries are lower bounds in raw cost units, rounded down. The four middle columns give **the sum of the two child contributions**. One cut allows one further split in each child and uses both available lines. The other three use all remaining cuts. They vary the information used at the first child search, from neither endpoint line to the new cut alone to both ends. Subsequent searches use the new cut when available. All comparisons keep the actual inherited upper constraints in the path law.

| Path | Length | Cuts | Local | One cut | Neither | New cut | Both ends | Local + both |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 3.5 | 4 | 1.292314 | 0.451812 | 0.490570 | 0.575739 | 0.641723 | 1.934038 |
| 93 | 4.5 | 5 | 0.347512 | 0.558115 | 0.748639 | 0.884705 | 1.041104 | 1.388617 |
| 114 | 2.5 | 3 | 1.034259 | 0.112060 | 0.123968 | 0.136433 | 0.140704 | 1.174963 |
| 260 | 3.515625 | 5 | 0.625687 | 0.402395 | 0.525068 | 0.602745 | 0.645173 | 1.270861 |

A uniform point in the parent reaches an **immediate** child of length in $[2,5)$ with probability in $[0.220970,0.657786]$, $[0.573072,0.921604]$, $\{0\}$ and $[0.270677,0.691572]$ respectively. The signed branch must continue. These one-step bounds are conditional on starting at the specified parent. At length 2.5 even the longest possible child is shorter than 2.

## 2. Two endpoint lines

For a node of length $k$ write $Y$ for twice its chord residual divided by $\sqrt k$, in time $u\in[0,4]$. Inward from either end we may have $Y\le Hu$ on $[0,1]$. Let $A=k^{3/2}/4$. Take a parent of length $\ell$, child fraction $p=k/\ell$, and positive signed winning height $m_p$.

**New cut.** For $p\ge1/3$ and $x=u/4\le1/4$, the parent searches $p(1-x)$. Set $r=\sqrt{1-p}$, $R=\sqrt{(1-x)(1-p+px)}$. Subtract the child's chord from the parent comparison as in the [one-line calculation](cart-parent.md#1-geometry-at-the-common-endpoint). This time retain the full signed height,
$$
 Y(u)\le 2m_p(R-(1-x)r)-4Ax(1-x).
$$
Since $R^2-(1-x)^2r^2=x(1-x)$, the difference in parentheses is at most $x/(2r)$. Thus we may take
$$
 H_{\rm cut}=m_p/(4r)-3A/4.
$$
Omit this line if the fraction or height information is insufficient.

**Old endpoint.** Measure distance from the other end of this child. Write $U$ for its restored upper contact wall in parent noise coordinates. It is convex with $U(0)=0$ and is checked to be active throughout the quarter in question. At the cut, the parent noise is $P=m_p\sqrt{k(1-p)}-k(\ell-k)/2$. Subtract $uP/4$ from the upper chord $uU(k/4)$ and rescale. This gives
$$
 H_{\rm old}=2U(k/4)/\sqrt k+(\ell-k)\sqrt k/4-m_p r/2.
$$
On a fraction interval take the larger of the two endpoint upper bounds for $U(k/4)$ by convexity. Use the lower height for the old line and the upper height for the new one. Round each slope up to a stored value, using no line above the table.

## 3. Comparison under two constraints

The search occupies $[1,3]$. Under a free duration-four bridge put $W=\max Y$, $S=-\min Y$ on the search. For a nonnegative bounded **decreasing** function of the search path, a lower bound on its selected expectation comes from weighting the free bridge by
$$
 (H-Y(1))_+(K-Y(3))_+,
$$
then dividing by the mean weight. Replace an absent factor by 1. The same comparison holds with an extra cap $W\le w$ imposed on both laws, when it has positive selected mass.

Indeed give each available line slack $\eta>0$. Under the lines and cap the bridge is associated by [the upper-test argument](cart-signed.md#2-an-upper-restriction-and-an-increasing-event). Adding the remaining upper constraints can only increase the expectation. Given the search endpoints, the two exterior bridges are independent. Reflection gives the left passage probability $1-\exp[-2\eta(\eta+H-Y(1))_+]$ and the analogous right factor. Divide each by $2\eta$ and let the slack decrease to zero, using domination by $1+|H|+|Y(1)|$ and its counterpart. The denominator is positive for any finite slopes and cap.

At a selected address use the [deterministic interior core](cart-signed.md#3-why-this-applies-at-a-selected-node). Conditional on the exterior, the winners along the address, positive continuation decisions, cells and incoming lines are fixed on acceptance. The omitted ancestor tests are upper restrictions. The starting contact law also has the ordinary bridge kernel restricted by its upper walls between any two interior pins, by the entrance construction. At fixed slack impose the redundant parts of the lines inside the core. Multiply the comparison by the mass of acceptance including any cap, counting zero for zero mass. As the core expands the rescaled pins tend to zero. The free comparisons converge by bridge coupling and absence of atoms at fixed extrema and slack lines. Pass to the limit on realized addresses by bounded convergence, then remove the slack. Ties of the signed and negative peaks have probability zero by [interior regression](cart-witness-bounds.md#2-contact-laws-and-ties) on a core covering the search.

The replacement is integrated over accepted addresses. In particular the child error (score minus assigned lower bound) enters with coefficient one whenever the signed parent continues. The comparison with the parent's negative peak **never** determines whether to include that error. No independence of selected siblings is needed. Summing the expected errors over addresses justifies replacing children by their table values before bounding the remaining local expression.

## 4. A decreasing lower payment

Write $h=\sqrt{u(4-u)}/2\in[\gamma,1]$, $\gamma=\sqrt{3/4}$, $D=Ah+Y/h$, $m=\max D$, $v=-\min D$, $b=k^3/12$, $\tau=\sqrt b/4=A/\sqrt{12}$. On a stop $m\le0$ pay $b$ if $v>\tau$, otherwise $9b/16$. When $m>0$ descend and pay locally $\min(G,z^2)$ on agreement $v<m$, $G$ on $v>\max(m,\tau)$, and zero otherwise, with $G=A^2h_*^2$ and $z=Y_*/h_*$ at the signed winner.

Use length cells $[i/N,(i+1)/N)$, $N=64$, with $48N^3$ cost units per one. Let $b_i=4i^3$ and $g_i=\lfloor9i^3/4\rfloor$ in those units. At $i<42$ pay $b_i$ even at depth zero. Other cells at depth zero pay zero. The straddling cell 42 may use the ordinary calculation since its result is at most $b_i$.

For a shorter child in cell $j=\lfloor i/4\rfloor,\ldots,\lfloor i/2\rfloor$, the other child is in $i-j$ or $i-j-1$. The gain is at least $\max(g_i,12ij(i-j))$ by monotonicity up to half the parent length. Take $B_0$ to be the minimum sum of the two unrestricted child values at one less depth. It is at most $g_i$ (checked). Hence even the smaller stop pays $B_0$.

Round the signal up to $A_+$ in sixteenths. Use upper endpoints $w$ in eighths, starting at $-\lceil8A_+\rceil/8$ with an unbounded first band and ending at 2. On $W\le w$ an upper bound on $m$ is
$$
 C(w)=\begin{cases}
 A_++w & w\le0,\\
 \max(A_++w,0.867A_++w/0.866)&w>0 .
 \end{cases}
$$
For positive $w$ use convexity in $h$ and round the last two terms separately upwards in sixteenths. For $C(w)\le0$ set $B_1(w)=b_i$. Otherwise take the minimum of $b_i$ and all child sums plus the lower gain, now using each eligible new cut line with $m_p\le C(w)$. For child cell $j'$ require $3j'\ge i+1$ and use $1-p\ge(i-j'-1)/i$. Rounding the two slope terms separately outwards then taking the next larger stored slope is safe. Allowing relaxation of either line ensures monotonicity in the slopes.

Round the following thresholds upwards in eighths,
$$
 s_0=1.289 A_+,\qquad s(w)=A_++\max(0.289 A_+,C(w)).
$$
In addition to $B_0$, use the following **one** bonus on the band ending at $w$, converting squared heights to cost units downwards.

* For $S>s(w)$ take $B_1(w)-B_0$. Indeed $v\ge S-A_+>\max(m,\tau)$, so the score pays the full stop or gain.
* For $s_0<S\le s(w)$ and $w<0$ take $\min(B_1(w)-B_0,g_i,w^2)$. Here $v>\tau$. On agreement $z\le w$, and on a switch or stop the full payment applies.
* Use zero otherwise, including $W>2$.

The whole bonus decreases when the path rises. The thresholds increase, $S$ decreases, both payment levels decrease and the smaller never exceeds the larger. Thus §3 applies to their sum across bands. Applying it separately to the indicator of an individual band would be unjustified.

For any positive grid cap $w$ one may instead use the conditional bonus under $W\le w$. Outside, $m>\gamma A+w>\tau$. On agreement $z>w-0.134A_+$, and a switch pays the gain. Hence take the smaller of the conditional bonus and $\min(g_i,(w-0.134A_+)_+^2)$, then maximize over caps and the unconditional calculation.

## 5. Enclosing the weighted probabilities

Write $f_H(y)=(H-y)_+$ or 1 if absent. For $a<b$ let $J(a,b)$ be the strip mass with endpoint factors $f_H(y)e^{-y^2/2}$ and $f_K(z)e^{-z^2/2}$ joined by the duration-two killed heat kernel on $(a,b)$. For width $l=b-a$ this is
$$
 J(a,b)=\frac2l\sum_{n\ge1}e^{-(n\pi/l)^2}I_H(n)I_K(n),\qquad
 I_H(n)=\int_a^b f_H(y)e^{-y^2/2}\sin(n\pi(y-a)/l)\,dy.
$$
Only after the comparison, restrict the numerator to the strip $(-8,8)$. For a band ending at $w$ let $\Delta$ subtract the previous upper endpoint, starting at $-8$. The two disjoint event masses use $\Delta J(-8,w)-\Delta J(-s(w),w)$ and $\Delta J(-s(w),w)-\Delta J(-s_0,w)$ respectively. Use opposite directed endpoints and clip lower bounds at zero. Divide the summed bonus by an upper bound on $J(-8,8)$ plus $10^{-10}$, or the partial sum through a cap by the corresponding upper bound with right endpoint at that cap and the same allowance.

The omitted mass is bounded by $\sqrt{\pi/2}\,E[(3+M)^2 1_{M>8}]$ with $M=\sup_{[0,4]}|Y|$. The factor is the unweighted integral over the whole line. By reflection $\Pr(M>t)\le2e^{-t^2/2}$. Integration gives a bound below $4(121+2.75)e^{-32}<10^{-10}$.

[The kernel implementation](../sim/cart/gate/collar_pair.py) allows $10^{-8}$ absolute error per strip. Here are the estimates in unscaled units.

* Retain $n\le2l$. By Parseval and Cauchy-Schwarz the discarded series is bounded by $16\cdot121e^{-4\pi^2}<2\cdot10^{-14}$.
* Split into panels of width $1/8$, including every slope kink. On each panel continue the active polynomial factor analytically. On circles of radius $1/2$ around the real panel the integrand is bounded by $12e^{1/8}e^\pi<1000$. Cauchy's estimate and the 16-point Gauss remainder give total error at most $16\cdot1000(1/4)^{32}/(33\binom{32}{16}^2)<10^{-16}$.
* Use $Q=10^{18}$. The [isolated nodes and weights](../sim/cart/gate/certify_contact.py) have node uncertainty $2^{-160}$ before rescaling. After conversion, abscissas and weights are within $2/Q$. Repeated squaring brackets $e^{-x}$ between $(1-x/2^{90})^{2^{90}}$ and $(1+x/2^{90})^{-2^{90}}$ to within $2/Q$ at the supplied argument. Replacing $\pi$ by its lower decimal changes a retained exponent by at most $8\pi\,10^{-20}$. Sine uses first-quadrant reduction and Taylor through degree 25. The remainder is below $2^{27}/27!<1/Q$. The recurrence at scale $10^6 Q$ has error below one unit per division and propagation factor at most $4/6$, giving sine error below $3/Q$ including final rounding and the angle error.
* At each node the exponential error including abscissa motion is below $20/Q$ and the phase errors below $4/Q$. Products of weight and exponential have error at most $24/Q$. Multiplying by sine or cosine gives at most $29/Q$, and including the first moment at most $240/Q$. Sum over 16 nodes, round the moments, rotate by the panel phase, then combine as $H$ times the zeroth moment minus the first. With $|H|\le3$ these operations cost less than $50000/Q$ per panel before the width factor. Even without that factor the 128 panels and final division give integral error below $10^{-11}$. Since $|I_H|\le11\sqrt{2\pi}<33$ and the retained prefactors sum to at most 4, the resulting strip error is below $4(2\cdot34\cdot10^{-11}+34^2\cdot4/Q)+2\cdot10^{-14}+1/Q<10^{-8}$.

## 6. Using the four starting laws

Assign the child estimates from the **actual** exterior signed height, cut location and inherited lines, using the smallest eligible stored upper slopes. For example the child's assigned value is bounded below by the one computed with $C(w)$ whenever $W\le w$ at the parent. Only this pointwise lower estimate uses the maximum band. The child state itself must never be chosen from the parent's $W$, witness event, or passage under a polygon.

Now use the [height and location ranks](cart-witness-bounds.md#4-pricing-and-transfer). On a positive height band split each possible shorter fraction interval into bins of width $1/256$. Try both orientations and every length cell intersecting the resulting interval for each child. Minimize after adding the two contributions at the same fraction bin and orientation. Use zero children on the nonpositive band. For visits use the sum of fractions of the eligible children, bounded by the bin endpoints and clipped at 1. When both children are certainly eligible the sum is 1.

Fill optional rank masses in increasing order of lower costs, or decreasing order for an upper probability. For a lower bound multiply by the retained fraction $d=D_{P,-}/D_{U,+}$ of the inner polygon. For an upper probability $u$ use $du+1-d$. This restriction of mass is applied to nonnegative assigned values **after** the child replacement. Add the [previous local lower bound](cart-witness-bounds.md#1-result) separately. The sum in the output uses the local bound already rounded down to trillionths.

## 7. Verification

[CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the two chord inequalities, monotonicity of the combined step, the payment implication given the crossing and agreement bounds, the escape noise inequality and cap averaging. The selected bridge law, limiting arguments, error estimates and numerical tables are outside Lean.

From the [gate directory](../sim/cart/gate) run

~~~sh
python3 -B -m unittest test_propagate.py test_witness_price.py
python3 -B witness_bound.py | diff -u witness_bound.csv -
python3 -B pass_children.py | diff -u pass_children.csv -
~~~

The first checks include the free zero-cap probability, a comparison with the one-endpoint reflection calculation and the two-zero-slope Gaussian moment. The last two commands reuse the saved directed sums. See the [gate instructions](../sim/cart/gate/README.md) to regenerate those inputs.

## 8. One long root

**Computer-assisted.** For perfect pruning of middle-half CART in the Brownian model, including the common root noise, the calculation gives
$$
 LC(R)>1.629406\quad(R>0),\qquad \liminf_{R\to\infty} LC(R)\ge1.629406,
 \qquad L=2\sqrt[3]6 .
$$
Here $R$ is the length of the original root and $C(R)$ is expected cost per unit length. The equal-bin benchmark is 3. This calculation uses no cutoff at 0.67, finite depth, empirical frequency or assumption that one of the four examples occurs. The calculation with continuous winning heights has not had independent AI review. No human has read this.

Use the [82 signed noise ranges](cart-ranges.md) and their existing 192 cells per length unit. In $[2.5,4.25)$ compare each incoming state with a second complete estimate. For this estimate keep the available first-quarter line of the incoming state (or no line) and use §§3–5. The slope grid contains all twelve slopes exactly. Take $B_0$ to be the minimum unrestricted child sum and $B_1$ the minimum unrestricted sum plus the corresponding gain, minimizing over pairs as in [the shape calculation](cart-shape.md). On bands where $C(w)\le0$ raise $B_1$ to the lower bias. The code checks $B_0\le g_i$ and $B_1\le b_i$ in the units of the original table. This version needs no new outgoing state. Its two child entries use the updated unrestricted values for smaller lengths.

For this alternative alone, stop the signed branch on $m\le0$. At a negative winner the true squared winning noise is at least $(\gamma A+v)^2$. Hence even if the oracle stops, it pays at least $9b/16$, and pays $b$ when $v>\tau$. At $m>0$ the two-test payment with the two signed descendants is covered by the [pruning inequality](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees). This remains valid with the full optimum as the child cost. In the older calculation keep the original payment and continuation rule.

On $[1,8)$ also use the [height calculation](cart-walls.md#pricing-the-two-tests). It conditions on the signed location and prices the height using an ordered likelihood, including one available incoming line. Its lower probabilities at six height thresholds pass the new cut information to both eligible children. Each child receives at most one line. The negative test is used only for the local payment.

For each state use the largest of the complete estimates, allowing any weaker line. This choice is exterior before searching the current node. The choice of whether to reach another signed address then uses only exterior ancestor data and upper comparisons as in §3. Thus summing the child errors is valid also for a mixture of these policies. Adding the two payment estimates on the same node would double count. The calculation passes only **one** line between nodes in this table. The four selected starting laws play no role in the recursion.

For lengths from 7 use the [common cap at the actual midpoint](cart-barrier.md#a-common-cap-at-the-actual-midpoint). For each truncation $K=1,7/4$ take the larger of the two lower bounds for the same expected payment, then add the [child bonus](cart-midpoint.md#3-paying-for-the-two-children) with reserve above $K^2$. On $[7,12)$ take the maximum of this complete estimate and the available complete estimates at the same state. The midpoint test averages over the cap and its complement before passing any child charge. Its choice is exterior, and neither reaching the cap nor paying a given layer is required to continue to the children.

[The full recursion](../sim/cart/gate/propagate_long.py) gives these minima in millionths, using 3.63 for normalization. Each row starts at the given length and runs through the cell starting at 96. The offset is added once to the raw cost before normalization. The earlier ranges alone give 956029 and 1016480 in the first two rows and 1042030 with offset 0.259 in the third.

| Start | Two extrema, offset | Minimum (cell) | With common cap, offset | Minimum (cell) | Also with heights, same offset |
|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 973821 (799) | 0 | 973821 (799) | 1057200 (576) |
| 24 | 0 | 1034388 (6335) | 0 | 1054430 (4648) | 1123758 (4769) |
| 24 | 0.259 | 1059033 (13823) | 0.325 | 1092922 (12287) | 1162776 (11487) |

Now use the [two-line estimate averaged over winning locations](cart-walls.md#averaging-the-two-line-prices) from length 1.5 up to 12. At each length use its unrestricted value if larger. Propagate these improved values in the common cap calculation from length 7 onwards. The two-line estimate in this step uses the continuous signed pin law under all inherited upper tests. It includes [partial endpoint lines](cart-walls.md#applying-the-short-line-at-an-actual-cut) on the short arm from fraction $4/13$ to $1/3$. The [curvature correction](cart-walls.md#carrying-curvature-to-a-smaller-interval) applies above length four in both the location table and its extension. This calculation is independent of the tentative change to the 82-range algorithm in §9.

### Above the location table

One can keep a line for another range of lengths with no additional Brownian integration. This is useful because the least expensive **pair** of children can correspond to an uneven split. The longer child then inherits a strong upper constraint. To weaken the line at its new endpoint one has to increase the parent's signed noise, which itself has a price.

For $3\le s<12$ use the one-line margin of the preceding two-line table, including the unrestricted column. These prices work for all omitted upper tests. For $12\le s<36$ compute prices for the same single-line states directly, still using length cells of width $1/192$ and prices in millionths. The incoming constraint may be at either end. As in (32) the label specifies an upper bound on the slope at the search edge and a stronger bound closer to the pin.

In parent cell $i$ use all shorter indices $j$ from $\lfloor i/4\rfloor$ through $\lfloor i/2\rfloor$. The longer index is $i-j-1$ or $i-j$. Intersect $[j/(i+1),(j+1)/i]$ with $[1/4,1/2]$ for the shorter fraction. Use twenty noise bands $[w/4,(w+1)/4]$, $-10\le w<10$, at the **signed** winner. For each band and incoming slope minimize the sum of the two child prices over all pairs and both orientations.

* On either child use the [new endpoint slope](cart-walls.md#length-height-and-location-cells) when its fraction is at least $1/3$ throughout the box.
* On the arm continuing the endpoint of a finite incoming slope $H$ also use $\sqrt p H-z\sqrt{1-p}/2-A\sqrt p(1-p)/8$, where $p$ is that arm's fraction and $z$ is the signed noise. Indeed the outer quarter of the child lies inside the outer quarter of the parent. Subtract its chord and apply the curvature correction in (32).
* Take the smaller available upper slope, rounding up to a stored state. The table can be used from either end by reflection. On the two tails outside the bands use unrestricted children.

The slope calculations in the location program are unchanged. The fraction bounds here are enlarged by $10^{-10}$ before intersecting, covering division rounding. The slope lookup adds $10^{-8}$. For this step $A\le54$ and $|z|\le2.5$, with no arm integrals. All square root arguments in the slope formulas are at least $1/4$, the denominators are at least $1/4$, and the positive products multiplying $A$ and $z$ are less than 10. An absolute error below $10^{-9}$ follows even allowing $100\cdot 2^{-52}$ relative error on each positive term before taking differences. The signed price additions fit 32 bits since incoming prices are checked below $500\cdot10^6$ and the largest reserve is $6.25\cdot10^6$.

For a band let $d$ be its distance to zero, taking $d=5/2$ for the tails. Use $K=0,1,7/4$. The [local payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) $Q$ before truncation is at least $d^2$. On agreement use the signed noise and $G\ge3A^2/4$, and on a switch use $A^2/6\ge18$. Hence
$$
           Q\ge\min(Q,K^2)+(d^2-K^2)_+.
$$
Add the last term to the band child sum, minimize over bands including tails and add the known lower mean of $\min(Q,K^2)$ on this length cell. This gives a price since the signed descendants are used before the negative test. Take the best of the three prices. At $K=1$ one can always use $16/49$ of the mean bound at $7/4$. Also use the direct estimate for 1 when stored in the displacement calculation, identified by reserve $5/4$ or 3. All conversions to millionths round down. This recursion uses the noise bands only to pay for a stronger child bound. It does not apply the displacement bonus to the same reserve.

Take the larger of this unrestricted price and the previous unrestricted estimates. Propagate by the usual common cap and displacement calculation from 7 through 96, retaining any better prices already known. The [driver](../sim/cart/gate/propagate_long.py) uses the same endpoint convention as the earlier table.

| Lengths | Offset before normalization | Minimum in millionths | Cell |
|---|---:|---:|---:|
| From 3 | 0 | 1242653 | 576 |
| From 24 | 0 | 1584133 | 4617 |
| From 2 | 0.325 | 1573761 | 384 |
| From 24 | 0.325 | 1627523 | 9235 |
| Below 24, starting at cell 1 | 1 | 1765029 | 4173 |

### The extension above 96

Let $D(R)=RC(R)-1$ be the expected **total** cost excluding common noise. Above length 96 each signed split pays at least 0.325 in expectation. This uses the smaller bound on $[96,128)$ and $[128,\infty)$. Both children have length at least 24, so the payment cancels one of their two offsets in the [large-node extension](cart-shape.md#3-full-pruning). The same argument applies at any fixed signed address with its inherited upper tests. The extension terminates since each descent reduces length by a factor at most $3/4$. Below cell 1 common noise alone suffices. Thus
$$
 \begin{aligned}
 3.63(D(R)+0.325)&\ge 1.627523 R &&(R\ge24),\\
 3.63(D(R)+1)&\ge 1.627523 R &&(0<R<24).
 \end{aligned}
$$
Restoring the common unit and using $3.6342^3<48=L^3$ gives $LC(R)>1.627523\cdot3.6342/3.63>1.629406$.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the use of the reserve in `Layers.line_reserve` and the two-range implication in `Layers.restore_lines` and its numerical instance in `Layers.restore_36`, assuming the two displayed bounds, the extension beyond 96 and the lower bound on $L$. The file also checks the implications of the weaker location and height estimates in `Layers.restore_locations` and `Layers.restore_heights`. The analytic and computational assumptions of the ranges calculation still apply. For the strongest estimate [generate the height table and average the locations](../sim/cart/gate/README.md#averaging-winning-locations). For the other columns and Lean run from the repository root with the project's Lean environment.

~~~sh
python3 -B oracle/sim/cart/gate/propagate_long.py
python3 -B oracle/sim/cart/gate/propagate_long.py --tangents
lake build HaarRisk.CartLayers HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
~~~

## 9. Two lines in the 82-range calculation

Passing both endpoint constraints through the signed ranges was meant to raise the lower bound in §8. A [trial](#verification-still-needed) gives no gain. The [paired calculation](../sim/cart/gate/paired_ranges.py) stops with an error, see [below](#verification-still-needed). The two-line calculation in §8 uses a different method. No human has read this extension.

For each length cell in $[2.5,7)$ store a symmetric table $V_i(H,K)$ with the twelve slopes from [the ranges calculation](cart-ranges.md) and $+\infty$ at each end. Outside those cells use the original recursion. The child state is determined by the exterior signed split and its noise, before testing the negative peak. Neither the peak event nor the choice to use the two-extrema estimate determines a child slope. There is no forced stop at 0.67.

Measure $u$ from the child's old endpoint. Its parent time is $pu$, with $p$ the child fraction. An incoming line there gives $Y_{\rm parent}(pu)\le Hpu$. The parent ordinate at the cut is $2\sqrt{p(1-p)}z$. Subtract $u/4$ times that ordinate and divide by $\sqrt p$. The old endpoint therefore permits the slope
$$
 H_{\rm old}=\sqrt p\,H-\sqrt{1-p}\,z/2 .
$$
On each signed interval use its **lower** endpoint here and its **upper** endpoint in [the new cut bound](cart-ranges.md#1-a-signed-bound-on-either-child). Bound both square roots separately, rounding each term upwards according to its sign. Omit the old line on the left tail and the new line on the right tail. The old line remains available even when the new cut does not cover a quarter of the child.

For a shorter cell $j$, retain the same signed interval in the two children. Add the shorter value to the smaller of the two possible longer-cell values. Compare the two assignments of $H,K$ to short and long, then minimize over $j$ in each displacement group. Bounds on each line may be relaxed separately. The parent layer comparison uses only the stronger incoming line. The alternative in $[2.5,4.25)$ uses both factors in §3 and the unrestricted child floors from §8. Take the maximum of complete estimates, including either single-line calculation, and allow either line to be weakened. Check that this table is symmetric and nonincreasing in each slope. The free and one-line margins feed the existing recursion at larger lengths.

**Why the floor changes.** The old and new slopes move in opposite directions with $z$. Child sums can therefore be nonmonotone across the 82 intervals. Retain the original unrestricted sum-plus-gain cap $T$ from [§2 of the ranges argument](cart-ranges.md#2-a-common-floor-before-testing-the-layers). With $k_{d,I}$ the grouped child sum and $l_I=\inf_{z\in I}|z|$, use
$$
 b=\min\bigl(T,\ \min_{d,I\subseteq(-\infty,0]} k_{d,I},\
                 \min_{d,I\subseteq(0,\infty)}(k_{d,I}+l_I^2)\bigr).
$$
This checks every nonpositive interval without credit for noise, as needed on a small switch. On agreement cap the extra payment at $T-b$. For the radii, a feasible outer bin reaches at least its inner edge and hence covers all earlier bins of the same sign. The existing threshold comparison uses that ordering by distance, independently of the ordering of child costs.

### Verification still needed

**The run stops at length cell 998** with `assert pos == sorted(pos)` in `price_regions` of [ranges.py](../sim/cart/gate/ranges.py). That code needs the largest positive radius to be nondecreasing over the layers. With one line this follows from the ordering of child costs. With two lines a range further out can have a higher child cost, so its radius can be smaller when it becomes possible. Replacing the radii by their running maximum looks like a safe fix, since a larger radius only weakens the bound, but nobody has proved this.

**Trial with the running maximum: no gain.** In a scratch copy with that fix the run finishes in four minutes. The second line improves 66,270 table entries, but the three minima are the same as with one line, 973821, 1034388 and 1059033, in the same cells 799, 6335 and 13823. This trial used the two-extrema column of §8 without the common cap and did not improve its bound of 1.0590. (**Computer-assisted**, assuming the fix is safe. The fix is not in the repository.) To reproduce it, put `pos = list(accumulate(pos,max))` right after the call to `radii` in `price_regions`.

The 14 unit tests pass, the one-line minima agree with §8, and the restored Lean modules and data checks pass.

From the repository root, with NumPy installed, run the following with assertions enabled.

~~~sh
(cd oracle/sim/cart/gate && python3 -B -m unittest test_witness_price test_propagate test_paired_ranges)
python3 -B oracle/sim/cart/gate/propagate_long.py
python3 -B oracle/sim/cart/gate/paired_ranges.py
python3 oracle/check_entries.py
~~~

Check the three one-line minima against §8 first. Record both the count of strict two-line gains at fixed child values and the three paired minima with their cell indices. A local improvement alone says nothing about the minimum over starting lengths. The [location adjustment](../sim/cart/paired/README.md#location-check) is excluded from this run.
