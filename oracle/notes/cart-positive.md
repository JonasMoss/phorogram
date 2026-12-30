# Positive CART winners under continuous contact constraints

*Computer-assisted paper argument for four selected states. The deterministic long-root comparison remains open.*

## 1. What the second cut buys

Use the four [restored contact envelopes](cart-contact-sign.md#2-contact-masses), the [signed two-test payment and early stop](cart-walls.md#2-stop-at-a-nonpositive-signed-maximum), and forced bias at lengths at most 0.67. The horizon counts cuts along a branch. Pay zero on unfinished nodes. The two-cut lower bounds include the [three-wall rule](cart-walls.md#1-keep-two-endpoint-constraints-and-one-other-constraint) that drops a nonforced child when the history needs a fourth wall. Each row starts again at its own node with either horizon. The original pilot reached path 29 with only one cut remaining.

| Path | One-cut mean | Two-cut lower bound | Increase at least | Two-cut lower bound as % of bias |
|---:|---:|---:|---:|---:|
| 4 | [0.805819, 0.823342] | 0.864220 | 0.040879 | 95.45% |
| 29 | [0.152153, 0.152675] | 0.153268 | 0.000594 | 99.67% |
| 69 | [0.164337, 0.166692] | 0.170330 | 0.003639 | 98.97% |
| 1346 | [0.108313, 0.108881] | 0.109836 | 0.000956 | 99.66% |

These are conditional expected payments in raw cost units. Increases and percentages use the [twelve-place bounds](../sim/cart/gate/positive.csv), with initial bias $b=\ell^3/12$. In particular, **the second cut earns positive credit on every row**. The estimates concern the auxiliary signed score. They give no frequency weights for the rows and no lower bound of this size at an arbitrary incoming node.

## 2. A joint height and location test

Let $q(x)=x(\ell-x)$, $r(x)=\sqrt{q(x)/\ell}$ and $Y(x)=W(x)+q(x)/2$ in coordinates with the incoming noise chord removed. On the middle half let $m$ be the maximum of $Y/r$, $t$ its leftmost maximizer and $v$ the maximum of $-Y/r$. Let $U$ be the incoming ceiling, $D=T(U)$ the unnormalized contact mass and $C_y=yr-q/2$ on the search. Absence of a ceiling means $+\infty$.

For a band $a<m\le c$ and a region $I$ use a single polygon $V\le U$ with the same contacts. Impose $V$ and the ceiling $C_c$ inside $I$, $C_a$ outside $I$. Denote this mixed passage mass by $M_I$. Let $B$ be passage under $V$ and $C_a$ throughout the search. Then
$$
 \Pr_U(a<m\le c,\ t\in I)\ \ge\ (M_I-B)/D.
$$
Indeed an exceedance of $a$ has to be inside $I$ and every maximizer is then inside. At region boundaries impose the tighter adjacent value. This certifies strict membership on either side of an interior dividing point. The last band uses $c=+\infty$. A whole-search test gives a bound for the band itself. These event inclusions hold at positive pin gaps, hence also after scaling by both gaps and taking the [interior contact limit](cart-contact.md#3-deriving-the-entrance-weight). There is no density assumption about the winning site.

**Numerical construction.** [The generator](../sim/cart/gate/winner.py) inserts the domain and region edges before subdivision. Every active wall, including all finite $C_y$ used here, has second derivative in $[0,1]$, checked as in the [sign calculation](cart-contact-sign.md#3-ordering-and-integrating-the-polygons). On a piece of length $h$ the chord of the endpoint minima minus $h^2/8$ lies below every wall. On the two outer pieces keep the contact fixed and lower the other end by $h^2/2$ instead. This gives $V$ after rounding down. For the mixed lower polygon use the minimum of $V$ and the lowered search chord at each end, then interpolate. For the subtracted **upper** polygon choose either $V$ or the upper search chord on each piece, whichever has the smaller midpoint. Each separately dominates the intersection. Using the same tight incoming polygon in both terms avoids paying for all the uncertainty in $U$ at each subtraction.

Use the [integer summation and error allowances](cart-contact-sign.md#4-error-of-integration), decreasing each mixed result and increasing each subtracted result by $10^{-10}$ before taking the difference. Clip below at zero and divide by the upper bound on $D$. For an upper bound on any band subtract the other whole-band lower bounds from the upper bound on $\Pr_U(m>0)$. For a region within a band additionally subtract the lower bound for its complement. The regions for different questions overlap. Only disjoint alternatives are added.

The [joint table](../sim/cart/gate/joint.csv) records both halves and four nested central intervals with their outer complements. For instance, on path 69 the mass with $m>0.265$ and a left-half winner is at least 0.005342. Summing the half tests over height bands and using the [sign bounds](../sim/cart/gate/contact_sign.csv) gives the following conditional probabilities.

| Path | Probability of a left-half winner given $m>0$ |
|---:|---:|
| 4 | [0.4210, 0.4868] |
| 29 | [0.0342, 0.0697] |
| 69 | [0.7633, 0.8027] |
| 1346 | [0.4713, 0.4986] |

## 3. One strip estimate covers either sign

At a node of length $k$ let $\tau_k=\sqrt{k^3/12}/4$. Except when
$$
                        v\le\max(m,\tau_k),                 \tag{1}
$$
a nonpositive winner pays the entire node bias, and a positive winner earns the full gain **plus** its child payments. On (1) the local shortfall from these amounts is at most $3/4$ of node bias. This covers the $7/16$ shortfall on a nonpositive winner and the whole possible gain on a positive winner. Child payments still count on the positive branch.

The useful observation is that (1) forces a narrow strip on the **original path** even for a child chosen by the parent. Measure $x$ from the common outer endpoint and use the same orientation for $Y$. For a child of length $k$, the contrast numerator is exactly
$$
 Y_k(x)=W(x)-\frac{x}{k}W(k)+\frac{x(k-x)}2
       = Y(x)-\frac{x}{k}Y(k).
$$
The parent continued only if $Y(k)>0$. Thus $Y_k\le Y$. If the child maximum and $\tau_k$ are at most $M$, condition (1) implies
$$
              Y(x)\ge Y_k(x)\ge -M\sqrt{x(k-x)/k}
$$
on the child search. This implication applies without conditioning on any random pin. At the incoming node use $k=\ell$, $Y(\ell)=0$.

**Cover a whole interval of child lengths.** Take $k\in[d,e]$. Divide the original interval into 512 equal pieces and insert all domain edges. On each piece $J$ take an upper bound $u_J$ on $U$ by minimizing over the active walls their larger endpoint value. Use $z_J=u_J+\max_J q/2$ as a bound on $Y$. For every piece meeting the union of searches $[d/4,3e/4]$, bound the child maximum by dividing $(z_J)_+$ by the minimum radius over that piece at $k=d$. All the pieces used here lie inside $(0,d)$. Take the maximum of these bounds and $\tau_e$ for $M$. The radius increases with $k$ at fixed $x$.

On each whole piece in the common search $[e/4,3d/4]$, the original noise must stay between the constant upper level $u_J$ and the constant lower level $-\max_J q/2 - M\max_{x\in J}\sqrt{x(e-x)/e}$. Thus the required width is at most
$$
 w_J=z_J+M\max_{x\in J}\sqrt{x(e-x)/e}.
$$
The [implementation](../sim/cart/gate/positive.py) rounds $z_J$, the cap and the last radius up, and the radius in the denominator down. For the incoming node use one fixed length. For each child orientation use 32 equal length intervals covering $[\max(\ell/4,0.67),3\ell/4]$. A union bound across these intervals suffices.

**Passage estimate.** On a fixed strip of width $w$ the killed Brownian transition over duration $h$ has $L^2$ operator norm $e^{-\pi^2 h/(2w^2)}$, from the sine eigenfunctions for the generator $\tfrac12\partial_{xx}$. Extend the operator by zero on the rest of the line. This allows the strips to move at piece boundaries. Free transitions on the gaps have norm at most one.

At each end the designated wall on $[0,H]$, $H=1/8$ in inward coordinates, is below $x/4$ by convexity and a checked endpoint comparison. None of the search pieces used in the common strip test meets those collars. Relax to the line on each collar, then drop all remaining constraints outside the chosen strips. The resulting entrance density is
$$
 f(y)=2(H/4-y)_+\,\phi_H(y)/H,\qquad
 \|f\|_2^2\le \frac{2}{\sqrt{\pi H}}\left(\frac1{16}+\frac1{2H}\right)<14.
$$
The inequality integrates the squared linear factor over the whole line. As with the polygons, compare before sending both pin gaps to zero. Cauchy–Schwarz and the operator norm estimate give the following conditional bound for (1) occurring in the specified length interval, including selection of such a child,
$$
 \frac{14}{D_-}\exp\left(-\sum_J\frac{\pi^2|J|}{2w_J^2}\right).
$$
The program rounds each term in the sum down to millionths, rounds the sum down to an integer capped at 60, and uses $2.7$ in place of the exponential base. For the incoming nodes the largest resulting exception bound is below $5\cdot10^{-12}$. For the children multiply each probability bound by $(3/4)(e/\ell)^3$ before summing to bound the expected shortfall as a fraction of incoming bias.

## 4. Converting location into credit

Write $s=\min(t,\ell-t)/\ell$ and price everything in units of $b$. On positive winners the gain fraction is $3s(1-s)$. The forced tips contribute $s^3$ and $(1-s)^3$ respectively when their physical lengths are at most 0.67. The ideal one-cut shortfall from one unit is therefore the sum of the cubed **nonforced** fractions. It is zero on the nonpositive branch. Bound the actual shortfall by adding the exception allowance from Section 3.

Use location cells in $[1/4,1/2]$ cut at $5/16,6/16,7/16$ and at $\min(0.67/\ell,1-0.67/\ell)$. This keeps both forcing decisions constant inside each cell. Assign equality to the forced side. With the flags fixed, gain, total forced bias and total nonforced bias each take their extrema at the endpoints, using one-sided values. Given cell values $v_i$ and nested joint masses $p_i$ of positive winners in cell $i$ or later, the mean of the step function is
$$
                   v_0 p_0+\sum_{i\ge1}(v_i-v_{i-1})p_i.
$$
Bound $p_0$ by the sign calculation. Bound each later $p_i$ from below by summing the corresponding central-region estimates over bands and from above by subtracting the outer-region estimates from the upper positive mass. Use opposite endpoints when a coefficient is negative. The strict-region tests are valid for either assignment of boundary ties.

For the second cut, every child here has length at most $27/16$. Outside (1) a child through length $4(0.67)/3$ earns full bias because even its longest possible child is forced. For a larger child the guaranteed fraction is $37/64$. Indeed if its shorter fraction $u$ is at most $3/8$ that side is forced, giving $3u(1-u)+u^3=1-(1-u)^3\ge37/64$. Otherwise gain alone suffices. Hence the ideal two-cut shortfall is bounded by $27/64$ times the sum of the cubed fractions for children longer than $4(0.67)/3$ on positive parent splits. Flag a child throughout a location cell whenever it can exceed that length. Maximize the resulting convex sum at the endpoints. Add both generations' exception allowances. This first gives a lower bound with full history.

## 5. How much can the three-wall rule lose?

Paths 4 and 29 have only two inherited walls. On the other rows, it suffices to prove the departing contact redundant, leaving room for the single extra wall. For a departing wall $W_*$ write $N=W_*+q/2$ and $H_*=N/r$. In the parent search this wall can improve the new ceiling only if $H_*(x)<m$. At the cut $m\le H_*(t)$ whenever the wall is active.

* In the left child the departing right wall starts inside the search and its $H_*$ decreases there. If it is active at $x<t$, it is active at $t$ and $H_*(x)\ge H_*(t)$.
* In the right child on path 69 the departing left wall has increasing $H_*$ through the search. Beyond the search the retained right wall is tighter. The code checks this by comparing the minimum endpoint value of the concave departing $N$ against an upper bound for the retained numerator.
* In the right child on path 1346 the departing wall ends inside the search and $H_*>0.060$ on the overlap. A nonforced right child requires $t<\ell-0.67<\ell/2$, where $H_*<0.078$. Thus only a left-half winner in the band $(0.060,0.078]$ can cost a child payment. Multiply the upper band probability less its right-half lower bound by $27b/64$. The loss is below 0.000373 in raw cost.

The derivative check subdivides the overlap into 256 pieces. The sign of $H_*'$ is that of $2qN'-q'N$. The function $N$ is affine plus a nonnegative multiple of a bridge radius, hence concave. Bound $N'$ at the endpoints and enclose the other factors over each entire piece. On path 1346 split also at $\ell-0.67$ for the height tests. This argument includes the part of the wall between mesh sites that caused the [missed discard](../sim/cart/gate/wall_contact.md#a-change-between-mesh-sites).

## 6. Varying the envelope

For each example keep the length and consider any ceiling $V$ admitting the same two-contact limit with
$$
                |V(x)-U(x)|\le0.001\min(x,\ell-x).
$$
Here **retain full history**. The resulting score on a fixed path is independent of how the incoming ceiling was represented. This is important because the three-wall discard decision can change with the representation.

Apply the [polygon integration](cart-contact-sign.md) to lower and upper barriers enclosing this whole family. Shift each segment of the original lower and upper polygons outwards by the indicated distance. If the midpoint of the interval lies strictly inside a segment, use the maximum shift throughout that segment. Let $C$ be a lower bound on common mass and $B$ an upper bound on enclosing mass. For a fixed payment in $[0,K]$ the difference of conditional means is at most $K(B-C)/B$. Indeed use the same common numerator in the lower bound for the payment and in the lower bound for unused credit, then pass to the contact limit. This is the [replacement comparison](../lean/HaarRisk/CartWallStep.lean) at fixed pin gaps.

For the two-cut payment use $K=b$. For the **increase** over one cut use $K=7b/16$, since only uncredited child bias can be recovered. The [family calculation](../sim/cart/gate/contact_family.csv) gives

| Path | Two-cut lower bound | Increase at least |
|---:|---:|---:|
| 4 | 0.857049 | 0.037742 |
| 29 | 0.152525 | 0.000269 |
| 69 | 0.169514 | 0.003282 |
| 1346 | 0.109730 | 0.001119 |

## 7. Scope and the next test

[Reproduction](../sim/cart/gate/README.md#positive-winners) uses the earlier sign certificates. [CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks winner localization and the mass comparison, the child chord identity and strip implication, the $37/64$ payment inequality, and the nested sum identity. The contact law, operator norm argument, coverage of the numerical intervals and integer computations are paper arguments requiring review.

The results price the final two cuts in small neighborhoods of four selected states. The [long-root draft](cart-propagation.md#8-one-long-root) now gives **2.101 in the long-root limit** against **3**. The next test is to cover the incoming states of one earlier generation. For a parent location and height box, translate the inherited and new ceilings to the child chord. Determine which child envelopes fall in a family with a known lower bound, with explicit bounds for changes of length and wall support. Use only the guaranteed payments on the uncovered part. The fixed-length perturbation calculation here does not yet cover moving wall edges.
