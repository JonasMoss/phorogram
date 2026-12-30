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
 LC(R)>2.097\quad(R>0),\qquad \liminf_{R\to\infty} LC(R)\ge2.101,
 \qquad L=2\sqrt[3]6 .
$$
Here $R$ is the length of the original root and $C(R)$ is expected cost per unit length. The equal-bin benchmark is 3. This calculation uses no cutoff at 0.67, finite depth, empirical frequency or assumption that one of the four examples occurs. The [shared cuts at 84](#a-lower-bound-from-shared-cuts-at-84) give the strongest estimate, using the earlier window argument with a variable exterior. Neither this argument nor the calculation with continuous winning heights has had independent AI review. No human has read this.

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

Now use the [two-line estimate averaged over winning locations](cart-walls.md#averaging-the-two-line-prices) from length 1.5 up to 12. At each length use its unrestricted value if larger. Use the full matrix of prices as the starting point for the extension below. The two-line estimate in this step uses the continuous signed pin law under all inherited upper tests. It includes [partial endpoint lines](cart-walls.md#applying-the-short-line-at-an-actual-cut) on the short arm from fraction $4/13$ to $1/3$. The [curvature correction](cart-walls.md#carrying-curvature-to-a-smaller-interval) applies above length four in both the location table and its extension. This calculation is independent of the tentative change to the 82-range algorithm in §9.

### Above the location table

**Computer-assisted.** Retain **both** endpoint constraints from length 12 up to 384. The useful coordinates are slopes measured in physical time. The displacement of a cut makes one new slope worse and the other better. We keep the two changes together when minimizing over signed winners. These calculations have not had independent AI review. No human has read this.

For a node of length $\ell$ and $A=\ell^{3/2}/4$, measure $u$ inwards from an endpoint in duration-four coordinates. A finite label $b$ asserts
$$
                Y(u)/u\le b\sqrt\ell+A u/8,\qquad 0<u\le1.
$$
Equivalently the noise residual at physical inward distance $t$ is at most $2bt+t^2/4$. Thus our label is **half** the inward derivative of this quadratic at zero. A free endpoint has label $+\infty$. At length $s<12$ the corresponding slope for [the location table](cart-walls.md#carrying-curvature-to-a-smaller-interval) is $h=b\sqrt s+s^{3/2}/32$. Use an upper bound for this number over its cell, rounding up to the next available slope. Through length four only the straight line of slope $h$ is needed. Above four this is exactly (32). Use the upper cell length in the term $s^{3/2}/32$ and the upper or lower length in the first term according to the sign of $b$.

Here is why physical slopes are useful. Write $p,q=1-p$ for the fractions at the signed winner, $z$ for its standardized noise and
$$
           j=\frac{z}{4\sqrt{\ell p q}},\qquad d=\ell(1/2-p)/4.
$$
On the arm with fraction $p$, the **continuing** endpoint can use $b-2qj$. Indeed the old ratio at $pu$ is multiplied by $\sqrt p$ and decreased by $z\sqrt q/2$. The new quadratic term uses $A p^{3/2}$. At the **new** endpoint, the exact limiting slope in the same units is $d+j$. To see this, evaluate the [new endpoint formula](cart-walls.md#length-height-and-location-cells) at zero and divide by $\sqrt{p\ell}$. The other arm has changes $-2pj$ and $-d+j$. Thus the four slopes add to the two input slopes when both are finite, before allowing for a whole quarter and rounding. This cancellation holds for the local tangents. It need not hold for the rounded bounds.

For $p\ge1/3$ the new ceiling extends through a quarter. The [signal bound (33)](cart-walls.md#carrying-curvature-to-a-smaller-interval) and the two signs of the noise give a label
$$
           d+\begin{cases}
               j& z\ge0,\\
               \sqrt q\,j& z<0.
             \end{cases}
$$
Indeed subtract $A p^{3/2}/8$ from the bound for $h$ before dividing by $\sqrt{p\ell}$. On boxes crossing below $1/3$ use the free label at that new endpoint. All these rules are implications of upper tests under the signed pin. They are used before any decision based on the negative maximum.

Use a grid of labels from $-2$ to 2 in steps of $1/20$, plus the free label. Round up, including rounding any smaller value up to $-2$. For $12\le\ell<96$ use $N=48$ length cells per unit. Initialize $3\le s<12$ by the minimum over each group of four location cells after converting both labels separately in each fine cell. Keep four versions of this initialization according as the new end, the old end, both or neither can use [the longer label (48)](cart-walls.md#carrying-a-longer-constraint) with $\rho=15/32$. Use that label when available if $4(1-\rho)x_-\ge1$ for the new end or $\rho x_+\le1/4$ for the old end, with the arm fraction bounds below. The old endpoint inequality then holds throughout the necessary support. The same new label works there by (33) with the extended noise bound. In both cases adding $A_s/8$ to the physical intercept in duration-four coordinates gives (48), since $u-1\le(u-1)_+$. For $96\le\ell<384$ use $N=12$, initializing $24\le s<96$ by the minimum over four cells of the preceding table at the same labels.

In cell $i$ with length bounds $L_0=i/N$, $L_1=(i+1)/N$ use each shorter index $k$ from $\lfloor i/4\rfloor$ through $\lfloor i/2\rfloor$. The longer index is $i-k-1$ or $i-k$. Intersect $[k/(i+1),(k+1)/i]$ with $[1/4,1/2]$ for the shorter fraction. Use its reflection for the other. For every ordered pair of input labels use forty noise bands $[w/8,(w+1)/8]$, $-20\le w<20$. For either arm with fraction interval $[x_-,x_+]$, take the maximum possible shift of the old label from the lower noise endpoint $a=w/8$. Round up in grid steps, using zero for $a=0$. Bound the new label with the larger of $L_0(1/2-x_-)/4,L_1(1/2-x_-)/4$ and add
$$
 \begin{cases}
 c/(4\sqrt{L_0 x_-(1-x_+)}) & c>0,\\
 c/(4\sqrt{L_1 x_+}) & c\le0,
 \end{cases}
 \qquad c=(w+1)/8 .
$$
For each band minimize the two child prices added together over the feasible length pairs and both orientations. Outside the bands use the minimum with both children free.

For a band let $e$ be its distance to zero, using $5/2$ for the two tails. For $K=0,1,7/4$ the [local payment](cart-wedge.md#1-a-payment-for-a-small-negative-switch) $Q$ before truncation satisfies
$$
       Q\ge\min(Q,K^2)+(e^2-K^2)_+.
$$
Indeed $Q\ge e^2$ since $3A^2/4$ on agreement and $A^2/6$ on a switch are both greater than $25/4$ at these lengths, and on agreement $z^2\ge e^2$. Minimize the sum of the child prices and the last term over all bands, add the available lower mean of $\min(Q,K^2)$ and take the best of the three complete prices. Use the [common cap](cart-barrier.md#a-common-cap-at-the-actual-midpoint) for $K=7/4$, using 0.325 from 96 onwards. For $K=1$ one can always use $16/49$ times the mean bound at $7/4$. Also use the direct estimate for 1 when stored in the displacement calculation, identified by reserve $5/4$ or 3. For $12\le\ell<24$ also use the [signed ceiling bound](cart-walls.md#a-split-price-through-length-24). For each integer $i=12,\ldots,23$ minimize that lower price over the quarter-unit signal cells $[d/4,(d+1)/4]$ meeting the signal range for lengths $[i,i+1]$. This is exactly the integer test $d^2\le(i+1)^3$, $i^3\le(d+1)^2$. The price for $K=1$ works also for $K=7/4$, so take the maximum with each existing bound. The average at this node is unconditional given the incoming tests. The band does not have to be independent of either child. No displacement bonus is applied to the same reserve.

All prices are in millionths, rounded down. The reserves are integer multiples of 15625. Child prices are checked to be below $500\cdot10^6$, so even a sum of two plus the largest reserve of $6.25\cdot10^6$ and the local estimate fits 32 signed bits. Initializing a minimum to $10^9$ can only weaken the bound. The code enlarges the fraction bounds by $10^{-10}$ before intersection and adds $10^{-8}$ in grid units before rounding a nonzero shift, or before rounding the new label. These allowances cover arithmetic error below $10^{-9}$ in the label computations. All inputs are bounded by 384 in magnitude before grid conversion, square root arguments in the denominators of the new label are at least $12/16$, and the shift ratios have numerators at least $1/4$. Even allowing relative error $100\cdot2^{-52}$ on each positive product or quotient gives absolute error below $10^{-9}$ after taking differences and multiplying by 20. For the initial conversion to $h$ use the original location rounding allowance. Cells in a single unit interval can be computed in parallel, since the largest child is shorter than the lower end of the unit.

### Averaging above length 12

**Computer-assisted.** For $12\le\ell<30$ use one additional complete estimate at each of 210 pairs of incoming labels. Use the same physical transfer, with $N=48$ length cells per unit, but [average both arms in the same height band](cart-walls.md#averaging-a-whole-band). For example the unrestricted residual price at cell 576 is 6.125875. Across lengths 12 up to 30, the minimum of the normalized price including common noise exceeds 2.122203 using the exact scale. The calculation has not had independent AI review. No human has read this.

Use the signed maximum offset $T=M-A$ and the split payment $Q$ above. Write $B$ for the minimum of the child sum with reserve at $K=7/4$, including both orientations and the two noise tails. At $T\le-3.5$, start with
$$
                         v=B+1.30.
$$
Indeed the midpoint noise is at most $-3.5$. The [decreasing events in the midpoint calculation](cart-walls.md#a-split-price-through-length-24) apply under this cap and all inherited restrictions. Use $r=i/8$ through $i=14$. On the event $Z\le-r$ throughout the search the truncated payment $\min(Q,K^2)$ is at least $r^2$. For the lower bound on its conditional mean use
$$
  \sum_{i=1}^{14}\frac{2i-1}{64}
    \left[2\Phi\left(\frac{3.5-i\sqrt3/8}{\sqrt2}\right)-1\right]^2
  \ge \frac{8345872724}{64\cdot10^8}>1.30 .
$$
The [rational check](../sim/cart/gate/test_witness_price.py) rounds each bracket down in ten-thousandths. The reserve is already in $B$. The child estimates hold given the signed pin, so they apply under the cap. No child price is conditioned on the decreasing events. On the other tail $T\ge2$ the noise exceeds $7/4$, giving at least $B+49/16$ after averaging the children. Thus this tail cannot lower the price at the end of the bands.

Use the [marked integral](cart-walls.md#a-single-marked-segment) for $k/16\le T\le(k+1)/16$ from $k=-56$ through 31. For each of 24 location intervals the shorter fraction $p$ lies in
$$
        [1/2-(c+1)/96,1/2-c/96],\qquad c=0,\ldots,23.
$$
Intersect with the previous bounds for each child cell $j$. For this narrower range use
$$
 z=T+A(1-2\sqrt{p(1-p)})
$$
with the upper fraction for the lower noise bound and conversely. In the slope transfers above replace the band endpoints by these two noise bounds. Add the square of the distance of the resulting interval to zero, using just 6.25 and both children unrestricted if that distance is at least 2.5. This is allowed since $Q\ge\min(z^2,6.25)$. Minimize the complete sum over the feasible length cells, separately for the two orientations. The resulting 48 numbers are $d_j$ in (69).

For each child cell below 12 also convert the real physical bounds directly to the short table, before any rounding to twentieths. If its length range is $[s,t]$, a physical upper slope $b$ gives
$$
      b\sqrt{t}+t^{3/2}/32\quad (b\ge0),\qquad
      b\sqrt{s}+t^{3/2}/32\quad (b<0).
$$
Use the actual incoming physical label plus the unrounded upper shift at the continuing end. At the new end with $x_-\ge1/3$ use the previous upper bound, replacing the term for a nonpositive upper noise $z_+$ by
$$
 \frac{z_+}{2\sqrt{L_1 x_+}
       (\sqrt{1-x_-}+\sqrt{1-x_-+r/(1-r)})}.
$$
Here $r=15/32$ if the new line is used with the longer reach, $1/4$ otherwise. This bounds the [exact noise term](cart-walls.md#carrying-a-longer-constraint) by taking the largest possible denominator. Keep the same criterion for each of the two reaches. Take the minimum at these labels over all four fine cells in the child cell. At each child separately use the larger of this price and the one from rounded physical slopes. Padding the slope before table lookup by $10^{-8}$ covers these products and sums since $L_1\le49$, $t\le12$, $|z|\le16$ on contributing short-cell boxes and the fractions stay between $0.249$ and $0.751$. Only the integrated estimate uses this alternative.

Divide every height band into two, using the smaller range for $z$ in the conditional prices. Within each of those halves repeat the debit twice over equal widths, using the latest price each time. For all four updates the upper ratios from the original left edge remain valid by monotonicity. The width multiplying the loss in (69) is now $1/64$. No earlier favorable surplus is carried in these upper-length updates.

Use $1.011>e^{0.08/8}$ and take the largest total loss over all endpoints of unit signal intervals touching the signal range. These endpoints lie between 10 and 42. Both orientations use the same upper ratios, with their own prices. Apply (69) in increasing height order, rounding down to millionths and keeping at least zero. For the incoming labels use indices
$$
   24,29,32,34,36,37,38,39,40,41,42,43,44,46,48,51,56,60,70,81
$$
where 40 is slope zero and 81 is free. Use the maximum with the other complete estimates and propagate each improvement to every stronger pair of labels. Use the next calculation at lengths from 30.

The outward tolerances are $10^{-10}$ on fraction endpoints, $10^{-8}$ on the signal and noise and the existing allowance on slope indices. All these calculations use lengths below 30 and signals below 42. The product under the square root exceeds 0.18. The error in $z$ is below $10^{-10}$ before padding, by the same positive operation estimates as above. Round the squared distance down after subtracting $10^{-8}$ in millionth units, with floor zero. Only distances below 2.5 are squared. Each child price is below $500\cdot10^6$ in millionths, checked. The noise tail alone therefore bounds the starting price by $1005\cdot10^6$. The sum of the 24 rounded ratios on one side is below $4\cdot10^8$ in the stored units, checked. The sum of losses for both orientations is at most $2\cdot4\cdot10^8\cdot1005\cdot10^6$, within signed 64 bits. After multiplying by $1.011/(64\cdot10^8)$ the result is below $510\cdot10^6$. Allowing six binary64 rounding units of $2^{-53}$ suffices for conversion, the constant and the product. Round the debit up after adding $10^{-6}$ in millionth units.

### Displacements at lengths 30 to 384

**Computer-assisted.** For $30\le\ell<384$ retain the four updates per height band and the two narrower ranges for $z$ in the child charges. The ratio bounds and the alternative fees below use the original entire band. Retain the same 210 pairs, the starting credit $B+1.30$ and the lower conditional prices by length and noise. Use [physical displacement bounds](cart-walls.md#parabolic-bounds-in-physical-distance) in place of (68). The minimum including common noise on $[12,96)$ now exceeds 2.088656 using the exact scale. The calculations have not had independent AI review. No human has read this.

Every pin pays at least $B+\min(z^2,49/16)$ in conditional mean by the reserve argument, including the contribution from both children. Start at $T\le-3.5$ and update by (69) with the new upper ratios, without the interpolation multiplier. Keep the maximum with $B$ at every step. The running price $v$ stays between $B$ and $B+1.30$, so only pins with $|z|\le1.15$ need a debit. Stop at $T=19/16$ since $z\ge T$.

In a length cell $[L,R]$ and height band $[t,t+1/16]$ break the displacement on each side into intervals $[x,y]$ of width $1/16$ up to 6.5. For (87) use the **left height** $t$ by monotonicity of the free ratio for any fixed location set, restricting to locations that can ever incur a debit in the band. At that height bound the noise by
$$
 a=t+\frac{x^2}{\sqrt R(1+\sqrt{1-4x^2/R^2})},\qquad
 b=\min\left(1.15,t+\frac{y^2}{\sqrt L(1+\sqrt{1-4y^2/L^2})}\right).
$$
Skip the interval if $a\ge1.15$ or $b+1/16\le-1.15$. For $\phi$ use the distance of $[a,b]$ from zero. In (86) bound the common slope term above by $b/\sqrt R$ when $b\le0$ and by $b/(\sqrt L\sqrt{1-4y^2/L^2})$ otherwise. Use the larger slope on each side separately, rounding up to a table entry. Beyond 4.5 replace the outward factor by $y+3$. Include the tail beyond 6.5 once for both orientations with conditional price $B$. Divide all bounds by a lower cap mass at the largest tabulated length no greater than $L$, taking the maximum over available heights through $t$.

Sum the ratios on groups of four consecutive intervals. The group can use $B$ plus the minimum over its contributing intervals of $\min(1.30,\max(0,a,-b-1/16)^2)$. Through 4.5 take the better of this price and the minimum over child cells just as below length 30. For absolute displacement $[d,d+1/4]$ the shorter length is between $L/2-d-1/4$ and $R/2-d$ and its fraction between $1/2-(d+1/4)/L$ and $1/2-d/R$. Include every intersecting cell. Use both orientations in the single update. The alternative prices obtained without integration are still available.

Use the same outward tolerances as below length 30. Here $A<1882$, so the error in $z$ from the positive operations and final subtraction is below $10^{-9}$ before padding by $10^{-8}$. Decrease $a$ and increase the second argument for $b$ by $10^{-8}$ before clipping. In these displacement calculations the square roots of $1-4x^2/\ell^2$ exceed 0.90, all denominators exceed 0.90 and the noise and slope magnitudes are below 12. Even $1000$ binary64 units of relative error on each positive product or quotient give absolute error below $10^{-9}$ in the slope index before padding by $10^{-8}$. For the density use $10^{-9}$ on the exponential. Increase ratios on the finite intervals by $10^{-8}$ relative, covering the decimal table conversion, products, sums and division. In the two-sided tail use 1.70 with the slack above 1.65 in (88). Subtract $10^{-8}$ in millionth units before rounding squared fees down. Differences and minima of integer prices fit signed 32 bits as before. The total debit before rounding is checked below $10^9$ in millionth units. Fewer than 100 positive additions and ten operations per summand cost less than $10^{-5}$ in these units using the relative ratio allowances, including the final addition of $10^{-5}$ before rounding up. For the terms beyond 4.5 the subtraction of a fee before taking a positive part also has absolute allowance $10^{-8}$ per fee in millionth units. The subtraction of an exactly represented integer from a comparable fee is exact by Sterbenz's lemma.

The [driver](../sim/cart/gate/propagate_long.py) takes minima of $3.63$ times the sum of the unrestricted price and the stated offset divided by the upper cell length.

| Length range | Cells per unit | Offset | Minimum in millionths | Cell |
|---|---:|---:|---:|---:|
| From cell 1 to below 12 | 192 | 1 | 2175731 | 2068 |
| 12 to below 96 | 48 | 1 | 2086218 | 4607 |
| 96 to below 192 | 12 | 1 | 2077804 | 2303 |
| 192 to below 384 | 12 | 0.494384 | 2067801 | 2333 |
| 384 to below 768 | 12 | 0.494384 | 2067801 | 4667 |

### The extension from 384

For the last row use a further calculation with unrestricted prices. Keep the same width $1/12$, forget the slope labels and take $d_i$ to be the unnormalized residual price in millionths, **without** the offset. Start with the free/free prices for lengths from 96 to below 384. For $384\cdot12\le i<768\cdot12$ set
$$
 d_i=494384+\min_{\lfloor i/4\rfloor\le j\le\lfloor i/2\rfloor}
      \big(d_j+\min(d_{i-j},d_{i-j-1})\big).
$$
All child entries have been computed and include every feasible pair. The minimum bounds the sum of the conditional means at every signed pin. The added 0.494384 is a lower mean under every incoming upper history by the [common cap estimate](cart-barrier.md#a-common-cap-at-the-actual-midpoint). Use the signal floor at length 384, cap $c=90/128$, layer radii through $7/2$ and the trivial upper cap probability one. The same test works through this larger radius since $A^2/6\ge(7/2)^2$ and the lower tail from midpoint deficit 4 still pays at least $9/16>c^2$ in expectation. The checker verifies every suffix with these parameters and $c^2>0.494384$. Independence of the child prices and this payment is unnecessary.

This extra range lets the final induction start its child bounds at 192. Starting them at 96 would require carrying only 0.494384 instead of the common unit at the weakest cells just above 96. That would give a minimum of 2064259 at cell 1153 before rescaling. Both children cannot be near that length in a parent of length at least 384.

For the final comparison keep the exact ratio at cell 2333. In cost per unit length this is
$$
       \alpha=\frac{110.301040+0.494384}{2334/12}
              =\frac{110795424}{194500000},\qquad
       s=3.63\alpha=\frac{40218738912}{19450000000}.
$$
The driver checks the price at this cell, cross-multiplies at every index from $192\cdot12$ through $768\cdot12-1$ and checks that the rounded minima below 192 already exceed $s$.

Let $D(R)=RC(R)-1$ be expected total cost excluding common noise. From length 768 every signed split pays at least 0.494384 in expectation by the same cap estimate. Both children have length at least 192, so the payment cancels one of their two offsets in the [large-node extension](cart-shape.md#3-full-pruning). Use the unrestricted price under all additional upper tests for each child. The induction stops since a child is at most $3/4$ as long as its parent. Below cell 1 common noise alone suffices. Thus
$$
 \begin{aligned}
 3.63(D(R)+0.494384)&\ge s R &&(R\ge192),\\
 3.63(D(R)+1)&\ge s R &&(0<R<192).
 \end{aligned}
$$
Restore the common unit just once and use $3.634241^3<48=L^3$ to obtain $LC(R)\ge L\alpha>2.070217$.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the slope cancellation, the old endpoint transfer and the small-table conversion in `Layers.slope_balance`, `Layers.slope_remote` and `Layers.slope_table`. The chord and ceiling formulas are hypotheses. It checks the reserve in `Layers.line_reserve`, the offset cancellation in `Layers.paid_offset` and the two-range implication in `Layers.restore_lines` and `Layers.restore_paired`, assuming the two displayed bounds including the extension from 768 and the lower bound on $L$. The file also checks implications of weaker location and height estimates in `Layers.restore_locations` and `Layers.restore_heights`. The probability and numerical inputs are outside Lean.

### The exact limit of this last step

**Computer-assisted.** With the stated input table, the best asymptotic lower bound obtainable by **this scalar continuation alone** is exactly $L\alpha$. No human has read this and it has not had independent AI review. The restriction is that the residual price $P(R)$ is at most the free/free table value at $96\le R<384$, and that for $R\ge384$ it satisfies
$$
       P(R)\le 0.494384+P(xR)+P((1-x)R)
$$
for every middle-half fraction $x$. It suffices even to require this for almost every such $x$ for each $R$. The preceding table and induction give a certificate with this rate. Indeed the recursive minimum using the input prices is at least the computed minima on the additional cells and at least $\alpha R-0.494384$ thereafter.

Conversely take $2333/12<r<2334/12$. Both children can be copies of this length at a parent of length $2r>384$. For every $n\ge0$,
$$
           P(2^n r)+0.494384\le2^n(110.301040+0.494384).
$$
Induct using halves. For the almost-everywhere version, induct on the entire open interval of $r$ at once. All fractions sufficiently close to one half keep both lengths in the preceding open interval. The driver also checks equality of the offset prices at cells 4667 and 2333 after doubling the latter. Divide by $2^n r$, restore the one common unit, let $n\to\infty$, then let $r$ tend to the right endpoint. This bounds the liminf of $L(P(R)+1)/R$ for the specified continuation. The actual risk remains unrestricted from above by this calculation. To do better one must improve prices entering the continuation, the split payment, or the use of information about the children.

**Lean, conditional.** [Layers.scalar_repeat](../lean/HaarRisk/CartLayers.lean) checks the induction given the one-step doubling inequalities and the initial price. The numerical input and limiting argument are outside Lean.

### A Gaussian component shared by a central window

**Computer-assisted.** Averaging the payment above length 360 breaks the preceding scalar limit with the same table. We obtain $LC(R)>2.077218$ for every $R>0$. The small gain is limited by the price at cell 2333. This draft has not had independent AI review. No human has read this.

Use the genuine signed tree down to first length below 360. Write $I$ for its internal nodes and $J$ for the leaves. When $R\ge360$ the leaf lengths lie in $[90,360)$. The [signed-tree inequality](cart-walls.md#a-capped-payment-on-the-signed-tree) allows $Q=\min(16,Z_*^2)$ at each internal node in addition to the two child costs. Here $Z_*$ is the standardized noise at the signed winner. We prove
$$
 E\sum_I Q\ \ge\ E\left[\sum_I(0.998-75/l)
                     +\sum_J {\bf1}_{l<170}\right]-0.0001R/360 .       \tag{W}
$$
The indicator reserves a unit of extra credit per short leaf, charged to the exceptional events below.

**Preserve the location while shifting all candidate scores.** At a reached node of length $l\ge360$, take the signed winner on $|t-l/2|\le9.5$ and denote its truncated noise square by $Q_w$. Provisionally keep only the restrictions outside the open core $(28,l-28)$. Put $r(t)=\sqrt{t(l-t)/l}$. Take $f=r$ on the window, join linearly to zero at each core edge, and put $f=0$ elsewhere. A free bridge decomposes as $fG+B^\perp$ with $G$ a centered normal of variance $\sigma^2=1/\int_0^l(f')^2$ independent of $B^\perp$. Indeed take $G=\sigma^2\int f'\,dW$ in the Brownian representation and compute the covariance. The exterior tests involve only $B^\perp$, including in the contact limit.

Every standardized score in the window shifts by $G$. Given $B^\perp$ the maximizing location is unchanged and the selected noise is a translate of $G$. Also $\sigma^2\le1$ by evaluating at the midpoint. Write $\delta=19/l,\ \eta=75/l$. The ramps contribute the first term below and the arc the integral, so
$$
 \sigma^{-2}=\frac{1-\delta^2}{1-\eta}+
          \int_0^\delta\frac{u^2}{1-u^2}\,du
       \le\frac{1-\delta^2}{1-\eta}+\frac{\delta^3}{1-\delta^2}
       \le\frac1{1-\eta}.
$$
Translation can only increase the probability of leaving a centered interval. Thus $E Q_w\ge\sigma^2 E\min(16,N^2)$ for $N$ standard normal. The lost second moment is at most $2(4+1/4)\phi(4)<0.0012$.

**Put back the restrictions.** We use expectations at the genuine histories **before** observing the current pin. First keep just the incident ancestral curves (at most one per endpoint). Call this history good if every applicable incident ceiling in the core is at least $0.83v$ above the current chord, where $v$ is distance from its incident end. Under the exterior restrictions, violation in the core has probability at most $4\bar\Phi(0.83\sqrt{28})$ on good histories. Indeed the event of exceeding either line is increasing, so use association and the free bridge. The bridge divided by $v$ has the covariance of Brownian motion at $1/v-1/l$, so apply reflection from both ends. Restoring the core costs at most 16 times this probability, below $0.0004$. The estimates hold first for positive slacks at the contacts and then by passage to the conditional pin law as in [the signed displacement argument](#a-ceiling-at-first-length-below-48). This gives $0.998-75/l$ on good histories. Charge one unit per bad history.

For the remaining curves use the [simultaneous estimate of discarded mass](cart-barrier.md#a-simultaneous-estimate-of-the-discarded-mass). In $[4s,8s)$, $s=90\cdot2^j$, take separately the first, second and third visit on each branch, which exhaust the range since $(3/4)^3<1/2$. Each collection is disjoint, every strict ancestor has length at least $4s$ and every nonincident cut has distance at least $4s/3$. The expected sum of total variations per collection is at most $750(R/s)e^{-0.00027s^3}$. Multiplying by 16 and summing costs less than $10^{-8}R/360$. Only $Q_w$ is compared under these laws. No changed law is propagated to the children.

**Count the exceptions on the true path.** Restore an independent common increment, so $W$ is Brownian motion. Mark an internal node if $\operatorname{osc} W>0.35l$ on it or if its physical displacement $d$ exceeds $9.5$. A bad history requires a mark at that node or at an incident ancestor. To see this, start at the incident pin, where the wall meets the noise. In the [physical wall formula](cart-barrier.md#a-simultaneous-estimate-of-the-discarded-mass) the signal term at distance $|x|$ from the ancestor midpoint lies between $0.23x^2$ and $0.25x^2$. The remaining derivative apart from the ancestor chord is at most $(4/3)0.35$ in magnitude. Each of the ancestor and current chord slopes has magnitude at most $0.35$. The gap divided by $v\ge28$ is consequently at least
$$
       0.23v-0.46d-0.02d^2/v-(10/3)0.35>0.83
$$
for ancestor displacement $d\le9.5$. Badness itself depends only on the history. The oscillation test is used solely to count it.

Charge 16 for a window mismatch, one for the history and one for each leaf below 170 (its parent necessarily has $d>9.5$). A mark can also spoil at most two incident histories per subsequent depth since the cut must remain an endpoint. In either shell $[q,q\rho)$, $q=360\rho^j$, $\rho=4/3$ or $9/8$, there are at most $j$ further internal generations. Thus weight $21+2j$ per mark suffices for all these charges.

* For oscillations use $\rho=9/8$ and the [deterministic enlarged cells](cart-barrier.md#paying-for-the-three-failures) of length $5q/4$ spaced $q/8$ apart. Nodes in a shell are disjoint. There is at most one left end per cell of width $q/8$. With $x=0.35^2\cdot360/2.5=17.64$, the expected weighted count in units $R/360$ is at most
$$
          36e^{-x}\sum_{j\ge0}(21+2j)\big((8/9)e^{-x/8}\big)^j<0.000019 .
$$
* For displacement with oscillation at most $0.35l$, use $\rho=4/3$. The standardized midpoint noise satisfies $Z_0/\sqrt l\ge-0.70$. By [comparison with the midpoint](#a-ceiling-at-first-length-below-48) on a half bridge $U$, a displacement above $9.5$ requires
$$
      U(d)/d\ge (1-y^2)d/4-(1-y)0.70\ge1.675,\qquad 0\le y\le0.27 .
$$
Given the midpoint, bound the increasing crossing event by association **without conditioning on the oscillation test**. Reflection as above gives at most $4\bar\Phi(1.675\sqrt{9.5})$. There are at most $R/q$ nodes in this shell, with membership decided before the pin. The weighted bound in units $R/360$ is at most $4\bar\Phi(1.675\sqrt{9.5})\sum_{j\ge0}(21+2j)(3/4)^j<0.000055$.

This proves (W) with the short-leaf charge. See the [rational checks](../sim/cart/gate/test_cut_pressure.py) for the constants.

**Sum to the frontier.** Write $D(l)$ for the unrestricted residual table price. The [driver](../sim/cart/gate/propagate_long.py) checks
$$
 \begin{aligned}
 L(D(l)+1)/l&\ge2.079653 &&(12\le l<360),\\
 L(D(l)+0.998-25/l+{\bf1}_{l<170})/l&\ge2.077220 &&(90\le l<360).
 \end{aligned}
$$
Use $3.634241$ for $L$, the left endpoint in the reciprocal debit and the right endpoint in the denominator. The minima in the second line below and above 170 are 2108576 and 2077224 in millionths. Below 12 use the earlier table and the common unit alone on the initial cell.

At $l=x+y$ one has $1/x+1/y-1/l\ge3/l$. Thus $75\sum_I 1/l\le25\sum_J 1/l-25/R$. Add the one common unit to (W), use $|I|=|J|-1$ and take conditional expectations of the true leaf costs. The second line gives $LC(R)\ge2.077220-0.0001L/360>2.077218$ for $R\ge360$.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the energy, crossing, reciprocal and final inequalities in `Layers.window_energy`, `Layers.window_crossing`, `Layers.window_reciprocals` and `Layers.window_lower`. The probability estimates, summation over trees and table bounds are outside Lean.

### Even exact averaging above a stopping length

**Paper.** We can bound what any improvement above a given length can achieve if it still ends by taking the current table prices. Allow the exact joint law of **all** the upper splits. Allow any data-dependent binary tree with every cut in the middle half. At each split allow the full squared standardized noise, without truncation or deduction for pruning. One still has to limit the terminal credits. This calculation has not had independent AI review. No human has read this.

For a possibly data-dependent finite interval partition of $[0,R]$, denote the increment energy by
$$
           G=\sum_I (\Delta_I W)^2/|I|
$$
and the number of intervals by $N$. If every length is at least $a>0$, then
$$
         E G\le 2.05R/a+3 E N,\qquad
         E G\le 2.74R/a+2 E N.                                 \tag{A}
$$
These are bounds for ordinary Brownian motion. In particular no independence or stopping time hypothesis on the partition is required. The tree may depend on the bridge with the common chord removed, since adding independent common noise restores Brownian motion.

**Proof.** By Brownian scaling take $a=1$. For drift $u>0$ and threshold $b>0$, consider $X(t)=W(t)-ut$. Reflect $X$ on $[0,b]$ starting at zero. Thus $X=Y+U-L$ where $Y$ stays in that interval, and $U,L$ start at zero and are continuous nondecreasing, supported in their increments on $Y=b,0$ respectively. For every partition,
$$
       \sum_I (\Delta_I X-b)_+\le U(R),\qquad
       E U(R)\le R\frac{u}{\exp(2ub)-1}.
$$
Indeed every summand is at most the increment of $U$ on that interval. For the expectation apply Itô's formula to the nonnegative function with $f(0)=0$ and
$$
        f'(x)=\frac{\exp(2ux)-1}{\exp(2ub)-1}.
$$
Its derivatives at the reflecting endpoints are zero and one. The drift $f''/2-uf'$ is the constant in the expectation bound and the martingale has bounded integrand. This proves both inequalities. One can construct the reflection by alternating one-sided running extrema until reaching the opposite boundary. Continuity on a compact interval gives finitely many complete traversals.

For $t>0$ use $u=t/2$ with each sign of $W$. Since $|I|\ge1$,
$$
    E\sum_I(|\Delta_I W|-t|I|)_+
        \le R\frac{t}{e^{tb}-1}+(b-t/2)_+E N .
$$
Integrate twice the displayed expression over $t>0$ to bound $E G$. Use $b=c$ through $t=2$, with $c=5/4$ or 1, and $b=t/2$ above 2. Since $x/(e^x-1)\le1-x/2+x^2/12$ for $x>0$ by multiplying through and expanding the exponential, the result is
$$
       E G\le R\left(4/c-2+4c/9-2\log(1-e^{-2})\right)
                       +(4c-2)E N .
$$
For the last term in parentheses, $e^{-2}<0.136$ by the degree seven lower Taylor sum for $e^2$, and $2\sum_{j\ge1}0.136^j/j<0.293$ by bounding $1/j$ by $1/3$ from the third term. These give (A).

Keeping the actual lengths gives another useful inequality. In the positive-part bound use $(b-t|I|/2)_+$ for each interval and keep $b$ fixed throughout the integration. The charge to the partition after integration is $2b^2/|I|$ per interval. The other coefficient is $2\int_0^\infty t/(e^{tb}-1)\,dt=\pi^2/(3b^2)$ by the exponential series. Taking $2b^2=3.8$ and restoring the scale,
$$
       E G\le \frac{6.58 R}{3.8a}+ E\sum_I \frac{3.8a}{|I|},          \tag{B}
$$
since $2\pi^2/3<6.58$. This calculation and (A) integrate nonnegative bounds only.

**Counting leaves.** Start with $R\ge4a$ and split in the middle half down to the first lengths strictly below $4a$. Every final length is at least $a$ and
$$
                         16aN\le9R .
$$
Work in units of $4a$ and prove $4N\le9R$ in those units. The two-leaf case follows from $R\ge1$. When both children split, add the two induction hypotheses. When one child stops and the other has $m\ge2$ leaves the total length is at least $4/3$ times that of the latter child. This suffices for $m=2$ by length at least one, and for $m\ge3$ by $4m/3\ge m+1$ and induction. Thus the expected energy is below $3.74R/a$ by (A).

### A test on the entire table

**Computer-assisted.** Suppose a proposed lower bound credits at most the expected sum of the following items, normalized by $L/R$.

* The common root term and the full squared standardized noise at all upper cuts.
* At each terminal interval $I$ of length $l$, a residual price no larger than the maximum $M(l)$ over **every** pair of endpoint labels in the current table at $l$.

This permits perfect joint averaging of the entire upper tree and even choosing terminal labels with hindsight. The first sum is exactly $G$ by the chord identity. There is no ceiling asserted here on the true costs of the remaining subtrees. The comparison applies to the specified sum under free Brownian motion. In particular the actual pins may be dependent, but the process at the original root must be free. No human has read this calculation and it has not had independent AI review.

**Adaptive stopping.** If every terminal length lies in $[26,384)$, the normalized score is **below 2.997453**, even for a completely arbitrary partition of this kind. Indeed
$$
          M(l)+2\le 0.719396 l .
$$
Use the second bound in (A) at $a=26$. The terms in $E N$ cancel and $L(0.719396+2.74/26)<2.997453$. This applies also to larger terminal lengths priced by the [scalar continuation](#the-exact-limit-of-this-last-step). The same upper bound on $M(l)+2$ then holds by induction from two halves, since the scalar payment is below two. For almost-everywhere recurrences use fractions close to one half, with both child lengths between $0.49l$ and $0.51l$.

**Fixed stopping length.** When the rule stops at first length below $T=4a$, $R\ge T$, one can go further. The following rows use
$$
       M(l)+3.8a/l\le h l+g \qquad(a\le l<T).
$$
Consequently (B) and the leaf count bound the normalized score above by
$$
                L\left(h+\frac{9g}{4T}+\frac{4\cdot6.58}{3.8T}\right).
$$

| $T$ | $a$ | $h$ | $g$ | Strict upper bound |
|---:|---:|---:|---:|---:|
| 76 | 19 | 0.520 | 7.230332 | 2.998947 |
| 96 | 24 | 0.533 | 6.591927 | 2.760743 |
| 384 | 96 | 0.564 | 6.110360 | 2.245381 |

The [driver](../sim/cart/gate/propagate_long.py) checks the caps by cross multiplication. It uses the lower cell endpoint in each increasing right side and in the reciprocal charge on the left, then uses $L<3.634242$. The maximum in each length cell is taken over all $82^2$ entries by [the extension code](../sim/cart/gate/location.cpp) before that cell can be overwritten. The first fixed threshold already requires a change in the terminal prices or in the information carried to the remaining subtrees to prove the target by such a sum. This obstruction does not require a pointwise minimization over pins or a bound on the payment at an individual split.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the interval comparisons in `Layers.reflected_interval`, `Layers.reflected_charge` and `Layers.reflected_rebate`, the sibling induction step in `Layers.frontier_sibling` and the energy addition in `Layers.frontier_upper`. It checks the final comparisons at 26 and 76 in `Layers.adaptive_cap` and `Layers.cutoff_cap`. The reflection estimate, integration and terminal caps are outside Lean.

### A ceiling at first length below 48

**Computer-assisted.** For the stronger result down to 40 see [the record argument](#a-ceiling-using-all-nearer-candidates). Even at the first lengths below **48**, the current table cannot certify the target by averaging the upper tree. For $R=35\cdot 2^k$, $k\ge1$, take the genuine continuous **signed** CART splits above this frontier from a free Brownian root. Then
$$
       \frac L R E\left[G+\sum_{J\text{ terminal}} M(|J|)\right]
                        < 2.973308 .                              \tag{C}
$$
This includes the common noise, the **full** squared noise on each upper split and the best label on every terminal interval even with hindsight. It is enough to obstruct a strict liminf proof. It does not bound the actual pruning risk from above. No human has read this and it has not had independent AI review.

The previous fixed-threshold test with $T=48$, $h=0.4952$ and $g=6.618821$ gives only 3.451642. The improvement comes from counting leaves on one sequence of root lengths. Write $m=2^k$. We show $E N\le1.06m$, compared with $9R/192=1.640625m$ by balance alone. Taking $2b^2=72$ directly in the reflection proof of (B), in physical units,
$$
             E G\le 6.58R/72+E\sum_J72/|J|.
$$
The [driver](../sim/cart/gate/propagate_long.py) checks all 1,728 cells of $[12,48)$ at their left endpoints, using the maximum over all $82^2$ labels, to obtain
$$
        M(l)+72/l\le0.445l+9.303 .
$$
These inequalities give (C) since $3.634242(6.58/72+0.445+9.303\cdot1.06/35)<2.973308$.

**How many extra leaves can a displaced split cause?** At depth $j$ put $e=l-R/2^j$ for the length error and $d$ for the absolute physical displacement of the split from the midpoint. The child errors are $e/2\pm d$, and
$$
          (e/2+d-12)_++(e/2-d-12)_+
               \le(e-12)_++(d-6)_+ .
$$
If both terms are positive their sum is $e-24$. Otherwise use $e/2+d-12=(e-12)/2+d-6$. At depth $k$ the nominal length is 35. A node there with $l\ge48$ gives at most $l-47$ **extra** leaves beyond the one already counted. Indeed if its leaf count $n$ is two this is immediate, and if $n\ge3$, $192n\le9l$ implies $l\ge64$ and $n-1\le l-47$. The charge is thus at most $(e-12)_+$. Branches stopping early only reduce the count. Summing down from zero initial error gives
$$
       N\le m+\sum_{i\in\mathcal I}(d_i-6)_+,\qquad
       \mathcal I=\{\text{internal nodes at depths }j<k\}.          \tag{D}
$$
There are at most $m-1$ such nodes. Only upper tests, lengths and signed winners have been used to reach them.

**Bound the displacement given the midpoint.** Let $Z_0$ be the standardized noise at the midpoint of a reached interval of length $l$. Put $a=5/8$ and $\omega=(-Z_0/\sqrt l-a)_+$. After conditioning on this midpoint let $U(d)$ denote the physical noise above the chord of the half interval on the winning side, measured outwards from the midpoint. Put $x=2d/l$, $h=\sqrt{1-x^2}$ and $y=x/(1+h)\le0.27$. The winning noise above the whole chord in physical units is $(1-x)\sqrt l Z_0/2+U(d)$. Comparing the signed score with the midpoint as in [the displacement estimate](cart-barrier.md#the-matching-upper-bound-on-a-fresh-root), for $d>0$,
$$
 \frac{U(d)}d
 \ge \frac{hd}{2(1+h)} +\frac{h-1+x}{x}\frac{Z_0}{\sqrt l}
 \ge (1-y^2)d/4-(1-y)(a+\omega).
$$
If $d>t+4\omega$ for $t\ge6$, the last expression is at least
$7/8+0.23(t-6)$. Indeed the coefficient of $\omega$ after substitution is $y-y^2\ge0$, the slope in $t$ is at least $0.23$, and the excess at six is $y(a-1.5y)\ge0$.

The event that either side's $U(d)/d$ reaches this boundary somewhere at distance at least $t$ is increasing in the two half bridges. Under the [signed pin law](cart-walls.md#the-measure-at-the-winning-cut), fixed earlier pins and a fixed midpoint impose only upper tests on these bridges. Association bounds the probability above by the free probability. One can first use positive slacks at contacts and integrate over the midpoint. The resulting bound on the conditional mean of $(d-6-4\omega)_+$ passes to the contact limit by boundedness at fixed length and almost sure uniqueness of the winner, as in [equation (12)](cart-barrier.md#growing-numbers-of-generations).

For a free half bridge the covariance identifies $U(d)/d$ with Brownian motion at time $1/d-2/l$. Reflection on both sides therefore bounds the tail by
$$
 4\overline\Phi\big(\sqrt t (7/8+0.23(t-6))\big)
 \le 4\overline\Phi(2.14+0.74(t-6)).
$$
The argument is convex on $[6,\infty)$ and its tangent at six gives the inequality. With $\phi$ the standard normal density, $\int_z^\infty\overline\Phi(v)\,dv=\phi(z)-z\overline\Phi(z)\le\phi(z)/(1+z^2)$ for $z>0$ by integrating by parts in the normal tail. Thus, given the signed ancestors, the mean excess is below $4\phi(2.14)/(0.74(1+2.14^2))<0.04$.

**Pay for the exceptional midpoints.** With independent common noise restored write $X_1,X_2$ for the two Brownian increments from left to right over the halves. Then $-Z_0/\sqrt l=(X_2-X_1)/l$. For $q=48(4/3)^j$, $j\ge0$, all nodes with lengths $q\le l<4q/3$ have disjoint interiors by balance. Take $u=0.28$ and $b=(a-u)q/2$. At each node
$$
    l\omega\le (-X_1-u l/2-b)_++(X_2-u l/2-b)_+ .
$$
Use the two reflected processes from (A) on the whole root. For each sign all the relevant half intervals are disjoint, so no independence of these intervals is needed. This yields
$$
 \frac{4}m E\sum_{i\in\mathcal I}\omega_i
 \le 4\cdot35\sum_q\frac{2u}{q(e^{u(a-u)q}-1)}<0.02 .
$$
The initial exponent is $4.6368$ and the ratio is bounded by $(3/4)e^{-4.6368/3}$. Together the two tails prove the claimed count in (D). The [rational checks](../sim/cart/gate/test_cut_pressure.py) use lower Taylor sums for the exponentials.

**Scope.** Two variants have ceiling 2.973309 with the same root lengths.

* For the actual absolute search and full upper payments, use the signed count until the first switch on each branch. The extra leaf count below a switch at length $l$ is at most $9l/192\le l^3/12$. The [switching estimate](cart-barrier.md#switching-to-signed-splits) at $r=12$ bounds the expected sum of these bias charges times $L/R$ by less than $4\cdot10^{-17}$. Apply the reflection bound to the actual partition and pay 9.303 times the count error.
* For the [ten-curve recursion](cart-barrier.md#continuing-the-averaging-down-to-length-12) use its **capped** upper payments and replace all terminal prices by $M(l)$. These deterministic terminal prices lie in $[0,l^3/12]$ by the cell bound above. So the [telescoping estimate](cart-barrier.md#accounting-for-repeated-changes-of-law) for deletion applies to this modified score too. The genuine signed expectation dominates it up to the deletion error below $4\cdot10^{-17}$ in normalized units. Full squared payments in (C) dominate the capped ones there. The deletion argument requires bounded continuation costs and gives no such transfer for unbounded payments under the modified law.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the local displacement implication in `Layers.signed_displacement`, the length and count inequalities in `Layers.displacement_children` and `Layers.extra_leaves`, and the final comparison in `Layers.signed_cutoff_cap`. The probability bounds, tree summation and numerical inputs are outside Lean.

### A ceiling using all nearer candidates

**Computer-assisted.** For first length below $T$, grow the genuine signed tree from a free Brownian root $R=(T-12)2^k$, $k\ge1$. Let $G$ include the common noise and all the untruncated squared split noises as in (C). Take terminal prices $P_J$ from the physical slope table for lengths at least 12 and the 595-entry location table below 12. Then $L E[G+\sum_JP_J]/R$ has these **strict upper bounds**.

| $T$ | Allow any label pair on every leaf | Require the incident tangents from length 12 |
|---:|---:|---:|
| 48 | 2.869 | 2.752 |
| 44 | 2.985 | 2.985 |
| 40 | — | 2.996 |

The middle column allows all labels even with hindsight. The last requires that at length at least 12 a finite physical label $b$ has $2b$ at least the derivative of the true incident ceiling inward from the endpoint, after subtracting the leaf chord. Use a free label at an original root end. The requirement holds when the label parabola dominates that ceiling near the contact. It holds also for a pointwise majorant of the minimum of all applicable tests, since every other test has strictly positive slack at the contact by uniqueness of each earlier winner. Use free labels for missing tests. The 44 entry just uses the middle column. The middle column also holds for the genuine absolute tree. All rows apply also to the signed recursion of (60) with $S=72$, **capped** payments, and the same rules on terminal prices. These are limitations of the specified computations. They leave open the risk of the true subtrees. The draft awaits independent AI review. No human has read this.

#### A record on one side of the midpoint

At an internal node of length $l$, condition on its signed history and then on the standardized midpoint noise $Z_0$. Put $\alpha=(-Z_0/\sqrt l)_+$. For displacement $t$ from the midpoint along either arm use
$$
 x=2t/l,\quad u=2x/(1-x),\quad H=\sqrt{1+u},\quad
 h=\sqrt{1-x^2},\quad y=x/(1+h).
$$
As in the [midpoint comparison](cart-midpoint.md#1-a-distant-split-with-little-noise), before imposing the history, $B(u)=H Z(t)-Z_0$ is Brownian motion outward from the midpoint on each side. The motions are independent. The incoming upper tests become decreasing events in the **independent increments** of these motions.

Suppose the signed winner is on this arm at $u$, at physical distance $d\ge t_0>0$. Its height $m$ is at least $A-\alpha\sqrt l$ by the midpoint, $A=l^{3/2}/4$. At every nearer $v$ we have $B(v)\le H(v)(m-Ah(v))-Z_0$ with equality at $u$. Thus
$$
 B(u)-B(v)\ge g(u)-g(v),\qquad
 g(u)=A H(1-h)-\alpha\sqrt l(H-1).
$$
For $u>0$,
$$
 \frac{g(u)}u=\frac{\sqrt l}{2}
       \left[\frac{th}{2(1+h)}-\alpha(1-y)\right]
   =\frac{\sqrt l}{2}\left[(1-y^2)t/4-\alpha(1-y)\right].
$$
This is increasing since $xh$ and $y$ increase on $[0,1/2]$. Let $u_0$ correspond to $t_0$ and put $c=g(u_0)/u_0$. The maximum of $B(u)-cu$ after $u_0$ through the arm must reach at least its maximum through $u_0$. This last event is increasing in every increment. Indeed every difference between a late value and an early one increases weakly.

By association its probability under the upper tests is at most the free probability. Use finite grids, first imposing finitely many upper tests and then using a dense set. The comparison of the two maxima has null equality boundary under free motion by the independent future maximum with continuous law when $u_0<2$. Use positive contact slacks and then integrate the conditional bound over the midpoint and take their limit as in the preceding proof. The resulting integrated inequalities hold for each signed history. The endpoint of the search is a null winning location and distances beyond it are impossible.

For $t_0>4\alpha$, $c>0$ and
$$
        c\sqrt{u_0}\ge \sqrt{t_0}(t_0/4-\alpha)=z ,
$$
since $\sqrt{1-x}=(1-y)/\sqrt{1+y^2}\le1-y$. Extend the future motion to infinity. Its maximum has exponential rate $2c$. By reversing increments, the past gap from the maximum to the ordinate at $u_0$ has the law of the maximum of Brownian motion with **positive** drift $c$ over length $u_0$. At $b\sqrt{u_0}$ its distribution function for $b\ge0$ is
$\Phi(b-C)-e^{2Cb}\Phi(-b-C)$ with $C=c\sqrt{u_0}$, by reflection with drift. Integrating against $2Ce^{-2Cb}\,db$ gives $2[(1+C^2)\bar\Phi(C)-C\phi(C)]$. This decreases with $C$. Counting both arms gives the conditional tail bound
$$
                 \Pr(d\ge t_0)\le R_0(z)
          :=4[(1+z^2)\bar\Phi(z)-z\phi(z)].                       \tag{E}
$$
For instance it is strictly below the earlier $4\bar\Phi(z)$ for $z>0$.

#### Integrating the displacement over the tree

Write $s=T-12$ and $m_0=2^k$. For internal nodes at depths less than $k$, bound $E\sum(d-D)_+/m_0$ as follows.

| $T$ | $D=3.5$ | $D=5.5$ | $D=7$ |
|---:|---:|---:|---:|
| 40 | .606 | .0163 | .00025 |
| 44 | .555 | .0137 | .00019 |
| 48 | .515 | .0117 | .00015 |

For $\alpha\le D/4$ a conditional upper bound per node is
$$
 F_D(\alpha)=\frac4{\sqrt D}\int_{z_D}^\infty R_0(z)\,dz
  =\frac{16}{3\sqrt D}
       [(2+z_D^2)\phi(z_D)-(3z_D+z_D^3)\bar\Phi(z_D)],
 \quad z_D=\sqrt D(D/4-\alpha).
$$
Use (E) with $\sqrt D$ in place of $\sqrt{t_0}$. For any $a\in[0,D/4]$ and $\alpha\ge a$, the bound $F_D(a)+4(\alpha-a)$ follows by paying for the first $4(\alpha-a)$ of the integral trivially, then translating $t_0$ by that amount.

The function $F_D$ is increasing and convex. Use upper chords at steps of .1 from .4 through .6, 1.1 and 1.5 respectively for the three columns. Extend constantly on the left, with slope four on the right. The [rational test](../sim/cart/gate/test_cut_pressure.py) rounds $\sqrt D$ down in both occurrences, uses the even Taylor polynomial of degree 70 for the exponential at negative argument in the density and the integral from zero, and rounds up to billionths. It checks that the slope increments are nonnegative. The first value is charged at most $m_0$ times. For a slope increase at $a$, the [two reflected increments](#a-ceiling-at-first-length-below-48) with drift $u=a/2-.04$, shells $T(4/3)^j$ and $x=u(a-u)T$ give
$$
   \frac1{m_0} E\sum(\alpha-a)_+
       \le\frac{2su}{T(e^x-1)(1-(3/4)e^{-x/3})}.
$$
Multiply by the slope increases and sum to obtain the table.

#### Paying for tangent labels at a shared cut

Write $S_i=\Delta_iW/l_i$ for the noise slopes on consecutive leaves. In the paired calculation attach to a physical label the supplement
$$
           f(b)=0.95\max(-0.8,\min(0.8,b)),\qquad f(\infty)=0.76 .
$$
Attach two free supplements to a leaf of length below 12 regardless of its chosen price. At a common end let $p,q$ be the labels on the left and right leaves there. With two finite labels, $p+q\ge(S_i-S_{i+1})/2$, since the same physical ceiling derivative enters the two inward directions with opposite signs. By oddness, monotonicity and the Lipschitz bound, or directly if a label is free,
$$
       f(p)+f(q)\ge-0.475\big((-S_i)_+ +(S_{i+1})_+\big).
$$
The total negative charge is at most $0.475\sum_i |S_i|$, even at the two outer ends. Thus if $M_i$ denotes the cell maximum of price plus the two supplements, then for any $c>0$,
$$
       G+\sum_i P_i\le (1+c)G+\sum_i\left(M_i+\frac{0.95^2}{16c l_i}\right).
$$
Use (B) with $2b^2=B$ in physical units. In expectation this costs $(1+c)6.58R/B$ plus the sum of $M_i+C/l_i$, where $C\ge(1+c)B+0.95^2/(16c)$. Without pairing use $c=0$, $C=B$ and no supplements.

#### Summing the cell inequalities

The [driver](../sim/cart/gate/propagate_long.py) uses the following parameters for $Y=M_i+C/l-hl$.

| $T$ | paired | $B$ | $c$ | $C$ | $h$ | $g$ | $a$ | $b$ | $d$ | $w$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|40|yes|64|.0095|70.55|.4905|6.004|.164|0|1.7|20.71|
|44|no|77|0|77|.4907|7.605|.042|.146|.11|15.76|
|48|no|85|0|85|.4998|7.467|0|.294|0|14.45|
|48|yes|85|.0072|93.45|.4972|6.364|.023|.185|.04|15|

On every cell of $[T/4,T)$ it checks both
$$
 \begin{aligned}
 Y&\le g+a(s-l-7)_+ + b(s-l-11)_+ + d(s-l-14)_+,\\
 9Y&\le4(g+w).
 \end{aligned}
$$
Use the left endpoint on the left and the right endpoint in the decreasing positive parts. For leaves ending at or before depth $k$, increase $s$ on the right to their nominal length $R/2^j$. Each consumes at most one of the $m_0$ units of $g$ available at depth $k$. For a node still internal at depth $k$ with length $l\ge T$, the second bound and the leaf count $4TN\le9l$ bound its entire descendant sum of $Y$ by $(g+w)l/T\le g+w(l-s-11)_+$, since $wT\ge g+w$.

For either sign of length error $e=\pm(l-R/2^j)$, the child errors are $e/2\pm d_j$ with $d_j$ the absolute displacement. As for (D),
$$
 (e/2+d_j-2D)_++(e/2-d_j-2D)_+\le(e-2D)_++(d_j-D)_+.
$$
Sum to the first leaf or depth $k$. Denoting the three displacement columns by $e_1,e_2,e_3$, the normalized ceiling is at most
$$
  L\left((1+c)6.58/B+h+
       [g+a e_1+(b+w)e_2+d e_3]/s\right).
$$
The driver checks each strict bound with $L<3.634242$ and $10^{-7}$ to spare. For the capped recursion use the maximum eligible terminal price under the retained tests. The incident contacts remain available, terminal prices lie between zero and the bias, and the [deletion estimate](cart-barrier.md#continuing-the-averaging-down-to-length-12) is below $4\cdot10^{-17}$ at $S=72$. This transfer requires bounded continuation costs. For the absolute tree in the middle column, apply (B) to its actual partition. At a first switch on a branch of length $l\ge T$, the entire sum of $M_i+C/l_i$ in the changed subtree is at most $(h+(g+w)/T)l\le l^3/12$ by the second cell bound and leaf count. The corresponding sum on the signed subtree is nonnegative. The [switching charge](cart-barrier.md#switching-to-signed-splits) for $r\ge11$ is below $10^{-7}$ in normalized units by (60) and the bound already at $r=10$.

At 48 even the unrestricted terminal maximum must be improved by **more than 0.131 per block** on this sequence to reach three.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the comparison with a line, the drift scale, shared slope inequality, two child errors and extra subtree inequality in `Layers.record_drift`, `Layers.record_scale`, `Layers.paired_supplements`, `Layers.record_children` and `Layers.record_extra`. The Brownian argument, tree summation and numerical inputs are outside Lean.

### A lower bound from shared cuts at 84

**Computer-assisted.** The shared slopes also work for **lower** prices. From a free Brownian root, with the original continuous absolute search and full hindsight pruning,
$$
 LC(R)>2.097\quad(R>0),\qquad
 LC(R)>2.101-\frac{L}{R}\left(0.52-\frac{188}{3R}\right)
                \quad(R\ge84).                                      \tag{F}
$$
This uses the same terminal tables as the ceilings. The [record estimate](#a-ceiling-using-all-nearer-candidates) controls how much room to leave for older ceilings in the [Gaussian window](#a-gaussian-component-shared-by-a-central-window). Two neighboring intervals share a slope credit even when one contact alone would pay very little. The calculation has not had independent AI review. No human has read this.

For $R\ge84$ grow the genuine signed tree down to first length below 84. Let $I$ denote internal nodes, $J$ terminal intervals of lengths $l_i\in[21,84)$ in spatial order and $N=|J|$. Keep the actual restrictions. All sums of errors below are **in units of $R/84$**. Write $S_H$ for the increment of Brownian motion divided by length on an interval $H$, restoring independent common noise. This can be exposed along with the ancestor pins. As in (1) of the [signed argument](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees), on each internal node of length $l$ the available payment above the two signed children is at least $\min(36,z^2)$, where $z$ is the signed winner's standardized noise, since $l^3/96>36$.

#### Terminal prices with two credits

Use the [physical labels](#above-the-location-table) and set
$$
 V(b)=\min(0.86,\max(-0.205,-0.61 b)),\qquad V(\infty)=-0.205.
$$
In cell $i$ let $B_i$ be the minimum over label pairs of the raw table entry minus the two credits, evaluating each credit at the **left** end of its upward rounding cell. Give the lowest label 0.86 and the free label $-0.205$. Then the conditional mean at an eligible leaf with unrounded upper slopes $p,q$ is at least $B_i+V(p)+V(q)$. For a missing end use the free label. On all 3,024 cells of $[21,84)$ the [driver](../sim/cart/gate/propagate_long.py) verifies
$$
 \frac L l \left(B_i+0.987-\frac{47}{3l}+0.2\,{\bf1}_{l<35}\right)
                   \ge2.1019 .                                     \tag{G}
$$
The minima in millionths are 2110738 below 35 and 2101903 from 35 to below 84. The reciprocal debit uses the left cell length, the final division the right.

At a common endpoint let the creating node have length $a$, signal $A=a^{3/2}/4$ and signed pin $(x,m)$, with $x$ in physical coordinates. For $y$ in that search write $h_y=2\sqrt{(y/a)(1-y/a)}$. Relative to its chord the old ceiling is $m\sqrt a\,h_y/2-a^2 h_y^2/8$. It has second derivative $1-m/(2A h_y^3)$. If $m\ge A$ this is at most $1/2$. In general we need the excess due also to $h_x<1$. At a terminal end it suffices to use the following **secant** estimate in place of a uniform second derivative.

Write $X=2x/a-1$, $Y=2y/a-1$, $v=|y-x|$, $d=|x-a/2|$, $z=m-Ah_x$. Rationalizing the two differences for the old ceiling $C$ gives
$$
 \frac{C(y)-C(x)}v=(v\pm2d)\left(\frac12-\frac{m/A}{2(h_x+h_y)}\right),
 \qquad
 \frac{C(y)-C(x)-C'(x)(y-x)}{v^2}
   =\frac12-\frac{m/A}{2 h_x(1-XY+h_xh_y)} .
$$
Take minus when starting towards the midpoint, plus when moving away. When $|z|\le6$ we have $m>0$. By Cauchy $1-XY+h_xh_y\le2$, so the second quotient is at most $1/4+(-z)_+/(4Ah_x)$. For a leaf of length $l_i$ choose half the inward tangent after subtracting its chord, plus $(-z)_+l_i/(32Ah_x)$. This is a valid label on the first quarter if the test reaches that far. For the adjacent leaves $i,j=i+1$ the two labels then satisfy
$$
 b_i+b_j\le (S_i-S_j)/2+(-z)_+/(8\sqrt a\,h_x).
$$
The two tangents cancel and $l_i+l_j\le a$.

If a quarter is missing, the side fraction $p$ satisfies $pa-a/4<l_i/4\le pa/4$, hence $p<1/3$. The inward derivative before changing chords is $(a/2-pa)(1-m/(2Ah_x))>5$ since $A>192$. When the absolute slopes of the creating interval and the leaf are at most 2, the same formula for $b_i$ gives $b_i>1/2$, so its credit equals the free credit. We can therefore use it in the cancellation even though the table requires a free label on this side.

Set $s_i=\max(-1,\min(1,S_i))$. If $d\le7$, $|z|\le6$ and no missing quarter has an exceptional slope,
$$
 V_i+V_j\ge -0.305(s_i-s_j)
 -0.305\big((|S_i|-1)_++(|S_j|-1)_+\big)-0.0085|z|.
$$
Indeed $0.61/(8\sqrt a\,h_x)\le0.0085$. If either credit saturates at 0.86 their sum is at least 0.655. The estimate with **1.02** in place of $0.0085|z|$ holds without conditions since the sum is at least $-0.41$.

There is one such pair per internal node. Charge two units separately at $d>7$ and for missing quarters with exceptional slopes charge two per creating interval and three per exceptional leaf, enough even for two adjacent pairs. Otherwise subtract the last term from that node's noise payment. With $Q=\min(10.24,z^2)$, using $34$ instead of $10.24$ at the root, the payment left is at least $0.99575Q-0.00425$. For $|z|\le6$ use $0.0085|z|\le0.00425(1+z^2)$. Above six use $36-1.02>34$.

Only the extremes survive the sum of clipped differences. Including two free ends, the expected boundary cost is at most
$$
 0.41+0.305 E[(S_1)_++(-S_N)_+]\le 0.41+0.61\sqrt{2/(21\pi)}<0.52 .
$$
Use time inversion on both the initial and reversed final increments over all lengths at least 21. This is a cost **per root**.

#### Summed tail estimates

Here are the inputs, each an upper bound after taking expectation of the sum and dividing by $R/84$.

| Quantity | Lengths | Bound |
|---|---|---:|
| $\mathbf1_{d\ge6.5}$ | $\ge84$ | .000800 |
| $\mathbf1_{d\ge7}$ | $\ge84$ | .000140 |
| $(d-4.5)_+$ | $\ge112$ | .048 |
| $(d-7)_+$ | $\ge112$ | .000020 |
| $\sigma_H=(|S_H|-.375)_+$ | $\ge84$ | .001110 |
| $\sigma_H$ | $\ge112$ | .000114 |
| $(|S_H|-1)_+$ | $\ge84$ | .000000001 |
| $(|S_i|-1)_+$ | $J$ | .000111 |

For the first four rows repeat the [integration of (E)](#integrating-the-displacement-over-the-tree) at threshold $T=84$ or $112$. Use the abscissas $.2,.3,\ldots$ through $1.6,1.7,.9,1.5$ respectively. For each of the first two rows interpolate $R_0(\sqrt D(D/4-\alpha))$ directly, increasing and convex there since $R_0''(z)=8\bar\Phi(z)$. The last ordinate is at least one so continuing with the last slope suffices. Use the odd Taylor polynomial of degree 69 in the two subtractions. For the next two rows use $F_D$ as before. Charge the initial ordinate at most $9\cdot84/(4T)$ times by the leaf count, and take $s=84$ in the reflected increment estimate.

For $(|S|-b)_+$ use [the reflected processes](#even-exact-averaging-above-a-stopping-length) on disjoint shells of lengths $[q,4q/3)$ with $q=T(4/3)^j$. With $x=2u(b-u)T$ the total is at most
$$
 \frac{2\cdot84u}{T(e^x-1)(1-(3/4)e^{-x/3})}.
$$
Use $u=b/2-.025$ for $.375$, and $u=.5$ for 1. For the leaves just one disjoint family with minimum length 21 gives $4/(e^{10.5}-1)$.

#### A window with a variable exterior

At each nonroot $H\in I$ use the window of half-width 6.5. Every strict ancestor $P$ has length at least 112. A creating cut shared with either endpoint of $H$ is called incident. Given the history, leave exterior pieces of length
$$
 t=17+6\left(\sigma_H+\sum_{P\ {\rm incident}}\sigma_P\right)
       +2.25\sum_{P\ {\rm towards}}(d_P-4.5)_+
$$
at each end, where the second sum over ancestors uses incident cuts starting towards their midpoint when moving into $H$. If $\eta=(13+2t)/l\ge1$, simply use $Q\ge0$.

Otherwise retain all exterior restrictions. Use the decomposition in (W) with $\delta=13/l<.16$, so $\delta+\delta^2\le1$ and the common variance is at least $1-\eta$. Call a history good if every applicable old ceiling inside the core is at least $.99$ times the distance to the nearer end above the chord of $H$. For $k=3.2$ the lost normal moment is at most $4k\phi(k)/(1+k^2)$ by the lower Mills bound. Restoring all core tests costs at most $4k^2\bar\Phi(.99\sqrt{17})$ by the same association and reflection as for (W). Together these are below .004. Thus the conditional mean of the window payment is at least $.996-\eta$ on good histories. Allow one unit per bad history, and $10.24$ per actual displacement at least 6.5 for going back to the full search.

The excess of $\eta$ above $47/l$ costs at most
$$
 \big[18(.048)+12(.001110+8\cdot.000114)\big]/84 .
$$
Indeed on each side of a given cut the incident descendants form a chain with $\sum 1/l\le4/84$ by balance. Only one side can need the displacement term.

**Control of bad histories.** Mark all ancestors of length $a\ge112$ with absolute slope above 1.5 or $m>1.04A$. The expected count of internal descendants of marked nodes, in the same units, is below $10^{-6}$. To see this, use [the deterministic cover](cart-barrier.md#paying-for-the-three-failures) at $q=112(9/8)^j$ for lengths $[q,9q/8)$. For each starting cell of width $q/8$ extend to a total length $5q/4$. The intervals in a shell are disjoint and the expected count with slope failure is at most $36(R/q)\exp(-1.5^2q/2.5)$ by reflection for the range. For the high winner, association under the upper tests bounds the probability by the free bridge probability of reaching $.04A\sqrt{3a}/4$, at most $\exp(-3a^3/80000)$. There are at most $R/q$ trials in the shell, counting reached nodes before their own pin. Each node has at most $9a/(4\cdot84)$ internal descendants. Both initial exponents exceed 50.

At an unmarked incident cut the secant coefficient in parentheses is at least .199, and at least .219 for $d\le8$ since $h_x>.989$ there. Subtracting both chord slopes costs at most $.75+\sigma_H+\sigma_P$. When moving towards the midpoint $v\ge t$ implies $v-2d\ge8+6(\sigma_H+\sigma_P)$, improved to $8.875+6(\sigma_H+\sigma_P)$ if $d>8$. In the other direction use $v+2d\ge t$. These bounds give gap at least $.99v$ in every case.

For a nonincident cut $x$ the distance to $H$ is at least $l/3$ by balance at the split separating them. Require all chords from either endpoint of $H$ to points at distance at least $l/3$ to have absolute slope at most 1.5. The expected count of failures is below $10^{-6}$ in our units. Indeed use the same cells at $q=28(9/8)^j$ for the chord length. Then $l\le27q/8$. In each length shell $[r,4r/3)$, $r=84(4/3)^i\le27q/8$, at most $2(1+5q/(4r))\le9.25q/r$ such nodes have an endpoint in the extended cell by disjointness. Summing gives at most $37q/84$. Thus the cost is at most $36\cdot37\sum_q\exp(-1.5^2 q/2.5)$. This simultaneous event only bounds the frequency of geometrically bad histories. We never condition the window on future chords.

At a tested core point we have $v\ge28+17=45$. Linear interpolation between the endpoints costs at most $1.5v$ relative to the ordinate at $x$. The old slope costs at most as much. Thus the gap divided by $v$ is at least $.199(v-2d)-3$, sufficient if $v-2d\ge21$. In the remaining case $d>12$, the nearer endpoint is within $2d+3$ of the cut and $l\le3(2d+3)$. All affected nodes lie in an interval of length $8(2d+3)$. Apply the count bound to the disjoint maximal such subtrees. At most $18(2d+3)/84\le2(d-7)_+$ nodes are lost per cut. This costs at most .000040.

#### Adding the payments

At the root [equation (71)](cart-walls.md#squared-noise-at-a-winning-cut) gives $E z^2\ge1$. Free bridge reflection gives $\Pr(z^2>x)\le2e^{-3x/8}$, so the truncation at 34 costs less than .0001. Use $.996$ here, saving the entire $47/R$ term. The net constant at every internal node is at least $.99575\cdot.996-.00425>.987$ before the reciprocal and exceptional costs. A leaf below 35 needs its parent displacement above 7, with at most one such child. Use the looser .000800 count to pay for the extra .2 in (G). In millionths per $R/84$ the costs sum to less than 20000 by the [rational checks](../sim/cart/gate/test_cut_pressure.py),
$$
 \frac{18\cdot48000+12(1110+8\cdot114)}{84}
 +10.24\cdot800+2+2\cdot20+800/5+.61\cdot111+2\cdot140+3(111+.001).
$$

Add the common unit, use $|I|=N-1$ and $3\sum_I 1/l\le\sum_J 1/l-1/R$. By (G),
$$
 RC(R)\ge 2.1019R/L-.02R/84-.52+188/(3R).
$$
This gives (F) for $R\ge84$ since $.52-188/(3R)\le.00108R$. The direct unrestricted entries plus one give at least 2.099774 on $[12,84)$ and the [smaller lengths](#a-gaussian-component-shared-by-a-central-window) already clear 2.097.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) checks the credit and noise implications, incident inequality and final bookkeeping in `Layers.paired_lower`, `Layers.shared_noise`, `Layers.shared_interior`, `Layers.shared_lower` and `Layers.shared_uniform`. The table, stochastic inequalities and summation over the tree remain outside Lean.

### Why improving the truncated payments alone cannot reach three

**Computer-assisted.** Keep the current table below 12 and the [physical slope rule](#above-the-location-table). Even allowing the full $(7/4)^2$ at every larger split, a continuation that minimizes the child sum over pins as specified below has a normalized limiting inferior **below 2.972599**. This obstruction concerns that continuation. It gives no upper bound on the risk of the actual tree. No human has read this and it has not had independent AI review.

More precisely, let $P(R,b_1,b_2)$ price residual cost. At lengths below 12 use at most the table value after the stated conversion of physical slopes. At larger lengths require, for pins $(p,z)$ in a neighborhood of $(1/2,0)$,
$$
             P(R,b_1,b_2)\le T+z^2+P_L+P_R ,
$$
where the price on the left and the two child prices refer to the corresponding lengths and states. Here $T=49/16$. Use the transmitted physical labels or any larger ones, including free. It is enough that the inequality hold for almost every pin of that neighborhood in Lebesgue measure. This is a necessary condition on the method that adds any lower mean for the truncation at $K^2\le T$ to the infimum of the child sum with reserve $(z^2-K^2)_+$. The condition survives taking the best of the truncations. The existing outward rounding and minimization over cells also allow these pins. Forgetting slopes is allowed throughout. A method that averages child prices against the joint pin law need not obey this condition.

Take $2300/192<r<2301/192$. If a physical slope is greater than $-1/16$, its converted slope is greater than one since
$$
              r^{3/2}/32-\sqrt r/16>39/32-7/32=1.
$$
Here $r>11.9$ and $\sqrt r<7/2$. Thus either endpoint uses one of $1.5,2,\infty$ even if a longer label is sought. The [driver](../sim/cart/gate/propagate_long.py) checks all six pairs in cell 2300. Their maximum is $v=6.740023$ at the pair $(1.5,1.5)$.

For every $n\ge0$ and both slopes greater than $-2^{-n}/16$,
$$
              P(2^n r,b_1,b_2)+T\le 2^n(v+T).
$$
At $n=0$ this is the table check. For the next step consider pins arbitrarily close to $(1/2,0)$. At the center the unrounded old labels remain unchanged and the new ones are zero. The changes in the two old labels and the two new labels are continuous there for each fixed parent length. A free old end stays free. Therefore in an open neighborhood both children satisfy the preceding slope condition and both lengths divided by $2^n$ lie in the same open interval for $r$. Apply the induction to both and let $z^2$ tend to zero. This argument requires neither positive probability of an exact midpoint nor continuity of the price functions.

Start with both ends free, add the common noise once, divide by length and let $n\to\infty$, then let $r\uparrow2301/192$. The normalized limiting inferior is at most
$$
       \frac{L(6.740023+49/16)}{2301/192}<2.972599
$$
using $L<3.634242$. With this table the constant $T$ in the same condition would have to exceed **3.152858** to reach three. With $T=49/16$ the terminal maximum in this cell would have to exceed **6.830381**. These are necessary conditions only. This identifies a specific interval at which one can test the effect of averaging the child prices or retaining stronger restrictions.

**Lean, conditional.** [CartLayers.lean](../lean/HaarRisk/CartLayers.lean) verifies the numerical recurrence, scale comparison and necessary payment in `Layers.balanced_repeat`, `Layers.balanced_limit` and `Layers.balanced_requirement`. The table entry, root scale bounds and recurrence hypotheses are supplied separately. The neighborhood argument and the limit are on paper.

### A stronger test for the actual truncation rule

**Computer-assisted.** The ceiling falls to **2.953374** if the same method is used also at pins with a small nonzero noise. No human has read this and it has not had independent AI review.

In addition to the preceding assumptions require
$$
                P(R,b_1,b_2)\le T+P_L+P_R
$$
for almost every pin near $(1/2,1/\sqrt2)$ when $R=2r$ in the above construction. Indeed, for $z^2<T$ each truncated mean plus its reserve is at most $K^2+(z^2-K^2)_+\le T$. This also applies to the discretized reserve because the distance of a band to zero is at most $|z|$.

At this last split require both parent slopes greater than $-1/128$. At the indicated pin the shift after conversion to the table is $-1/4$ at the old end and $+1/4$ at the new one, since $j\sqrt r=z/(2\sqrt2)$. Thus the two converted slopes exceed respectively
$$
       41/32-1/4-7/256>1,\qquad 41/32+1/4>1.5
$$
by $(2300/192)^3>41^2$. These strict bounds persist in a neighborhood, including with outward rounding. In the same cell the largest price for an old index at least 18 and a new index at least 19 is $6.676623$ by the [driver](../sim/cart/gate/propagate_long.py). Here the indices run only up to 20 as before.

Consequently at $n=1$ the previous induction bound holds with $v=6.676623$. Continue from $n=1$ with slope thresholds $-2^{1-n}/128$ and pins near $(1/2,0)$ at all higher levels. The same limit gives $L(6.676623+49/16)\,192/2301<2.953374$. This refinement uses the extra pin inequality only at the bottom level.

### Reproducing the calculation

For the strongest estimate [generate the height table and average the locations](../sim/cart/gate/README.md#averaging-winning-locations). For the other columns and Lean run from the repository root with the project's Lean environment.

~~~sh
python3 -B -m unittest oracle.sim.cart.gate.test_cut_pressure.CutPressure.test_signed_frontier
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
