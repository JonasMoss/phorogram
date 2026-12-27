# Continuous stopping in four CART contact states

*Computer-assisted bounds for four specified Brownian problems. The contact reduction and the analytic and numerical arguments here are on paper. Lean checks several implications under their stated hypotheses.*

## 1. Result

Start with the [four exported states](../sim/cart/gate/wall_states.md) from the length-33, state-9 pilot. Use the exact decimal data with the two contacts restored as below. Let $m$ be the maximum signed contrast in the middle half. With the [signed stopping rule](cart-walls.md#2-stop-at-a-nonpositive-signed-maximum), the branch ends when $m\le0$. The table compares the probability of continuing and gives the **contribution of stopping to the mean** in raw cost units. It includes zero on paths with $m>0$.

| Path | Continuous $\Pr(m>0)$ | 16-cell $\Pr(m>0)$ | Continuous stopping contribution | Lower bound on increase over grid |
|---:|---:|---:|---:|---:|
| 4 | [0.317647, 0.320392] | [0.341869, 0.341870] | [0.615328, 0.617814] | 0.019447 |
| 29 | [0.025884, 0.027472] | [0.033380, 0.033381] | [0.149551, 0.149796] | 0.000908 |
| 69 | [0.155795, 0.157242] | [0.178094, 0.178095] | [0.145029, 0.145278] | 0.003588 |
| 1346 | [0.077459, 0.078780] | [0.095371, 0.095372] | [0.101526, 0.101673] | 0.001828 |

The last column subtracts an **upper bound** on the grid contribution, using the [full precision enclosures](../sim/cart/gate/contact_sign.csv). The grid changes both the search and the conditioning. The comparison has the same sign on these examples. It gives no ordering for the positive-winner payments, the total risk, or arbitrary incoming walls. The pilot selected these states for geometry and supplies no population weights.

## 2. Contact masses

In noise coordinates with the current chord removed, put
$$
 r(x)=\sqrt{x(\ell-x)/\ell},\qquad
 C_m(x)=-x(\ell-x)/2+m r(x)
$$
on the middle half, with no constraint elsewhere. An inherited wall on its own middle half has this form with its own length, origin, signed height and added endpoint chord. For each of the two designated contact walls subtract its value at the intended contact from the whole wall. These constants are below $10^{-12}$ in absolute value. The third wall, if present, is unchanged. The script checks that the designated contact is interior to the wall's domain and strictly below all other active walls there. Let $U$ be the incoming minimum.

Write $T(V)$ for the transition density between the two endpoint contacts under ceiling $V$, divided by both inward gaps in the limit. More precisely, use pins at $-\epsilon_l,-\epsilon_r$ at the original endpoints and divide by $\epsilon_l\epsilon_r$ before sending them to zero. There is **no division by the free return density** in our numerical masses. Near each contact only one smooth wall is active. Thus the [collar argument](cart-contact.md#3-deriving-the-entrance-weight) applies with initial time zero and positive initial gap, allowing all additional tests away from the contacts. Equivalently one can use those two entrance laws directly. In particular ordering of barriers with the same pins passes to the limit. The ordinary pinned bridge has zero probability of staying under the contact walls continuously.

Put
$$
 D=T(U),\quad A=T(U\wedge C_0),\quad
 p=1-A/D.
$$
Then $p$ is the probability of a positive signed maximum under the incoming law. The formula uses weak passage for $m\le0$, including equality. The grid version uses free transitions between the 16 equal subdivisions and imposes all tests only at interior sites. Its two masses share the free return density, which again cancels. In both cases bound the ratio by using opposite endpoints of the two mass intervals.

## 3. Ordering and integrating the polygons

For an individual wall of span $s$ and signed height $M$, write $\rho$ for its bridge radius. The second derivative is $1-M/(4\rho^3)$. In all four examples
$$
 \rho^2\ge 3s/16,\qquad 0\le M,\qquad M^2\le16(3s/16)^3.
$$
Thus the second derivative is in $[0,1]$. The general [polygon comparison](../sim/cart/gate/wall_contact.md#bracketing-a-curved-envelope-by-two-polygons) simplifies. Insert every wall and search edge, using the same partition for both masses. Subdivide each interval in proportion to its length, rounding the count to the nearest integer with a minimum of one. Nominal count 128 gives 254 to 258 segments after adding the midpoints.

On each piece of length $h$, use only walls active on its interior, taking their one-sided limits at both ends. For the lower polygon join lower bounds on the endpoint minima through their average minus $h^2/4$ at the midpoint. Indeed at relative position $t$ each wall is at worst $h^2t(1-t)/2$ below its chord. For the upper polygon choose a wall with the smallest upper endpoint estimate at each end. Use those estimates at the two ends. At the midpoint take the larger of the two selected chords there, using upper estimates at **both** ends of each chord. On each half this dominates the chord selected at its nearer end. Convexity places the wall below that chord. Use the smaller one-sided value at a jump. Both polygons retain the exact contacts.

On a segment of duration $h$ with endpoint ceiling values $l,r$ and ordinates $x,y$, put $a=l-x$, $b=r-y$. The linear-barrier transition is
$$
 K_h(x,y)=\phi_h(y-x)(1-e^{-2ab/h}),\qquad
 \phi_h(z)=(2\pi h)^{-1/2}e^{-z^2/(2h)}
$$
for nonnegative gaps. This follows by subtracting the line from the bridge and reflecting. At the left contact use $(2b/h)\phi_h(y)$ and at the right use $(2a/h)\phi_h(x)$. These are the gap limits of the first and last factors. Dominated convergence follows from $1-e^{-v}\le v$ for $v\ge0$ and Gaussian decay on the two outside segments. Multiply the kernels and integrate all interior ordinates below both adjacent ceilings. In the grid problem use $\phi_h$ alone with no gap factors.

## 4. Error of integration

All polygons have at most 300 segments. The script checks
$$
 1/2048\le h\le1/4,\quad |l|,|r|\le1,\quad |l-r|\le\sqrt h/4
$$
on each continuous segment. Each outer duration is at least $1/512$. The free grid only needs the time and height bounds.

**Lower tail.** Truncate every interior ordinate at $-7$. Either entrance factor at an outside knot $y$ is bounded by
$$
 \frac{2(|y|+\sqrt h/4)}h\phi_h(y)
 \le \frac6{\sqrt h}\phi_{2h}(y)
$$
using $\sup_z |z|e^{-z^2/4}<1$. Bound the other transitions by free kernels and drop all ceilings. Doubling the outside durations gives total time $t\le5/2$ with free endpoint density below one. By reflection the lost mass is at most
$36\cdot512\,e^{-98/t}\le36\cdot512/(2.7)^{39}$.
The free grid satisfies this bound directly without changing durations. This bounds the union of all lost knot events in one step.

**One coordinate.** Use 16-point Gauss–Legendre panels of width $w\le\sqrt{h_*}$ where $h_*$ is the smaller adjacent duration. Fix the two neighboring ordinates, and extend the product of the adjacent kernel formulas analytically in the central ordinate. Keep the same formulas outside the real integration interval for this derivative estimate. On the disk of radius $R=2\sqrt{h_*}$ about any point of the panel the free exponential has modulus at most $e^2$.

For the reflected exponential set $u=a+b$ at the real center and $d=|l-r|$. The real exponent at the center times $h$ is at most $-(u-d)^2/2$ by expanding the square and using $|a-b|\le u$. Its linear coefficient under a change of either ordinate has magnitude at most $u+d$ after multiplying by $h$. The real part of the shifted exponent times $h$ is therefore at most
$$
 -(u-d)^2/2+(u+d)R+R^2/2\le R^2+2dR\le5h .
$$
The normal multiplier is below 20. Thus each ordinary factor is bounded by $20(e^2+e^5)<4000$ on the disk. A contact factor is bounded by $20e^2\cdot 2\cdot9\cdot512<10^7$, since $R\le1$. At most one of the two factors can be a contact. The product and also any single factor have bound $M=4000\cdot10^7$.

For $k=16$, Cauchy's derivative estimate bounds $|f^{(2k)}|/(2k)!$ by $M/R^{2k}$. The Gauss remainder uses the squared integral norm of the monic Legendre polynomial on the panel, $w^{2k+1}/((2k+1)\binom{2k}{k}^2)$. Indeed Hermite interpolation matching the values and first derivatives at the nodes has degree at most $2k-1$, integrates exactly by the rule and has pointwise error bounded by that derivative allowance times the squared monic polynomial. Since $w/R\le1/2$ and the whole interval has length at most eight, the error per coordinate is at most
$$
 \delta=\frac{8M}{33\binom{32}{16}^2\,2^{32}}<6.3\cdot10^{-18}.
$$

**Propagation.** Replace integrations by positive quadratures successively from the left. After bounding the error at one coordinate by $\delta$, the remaining two chains separate. Each integrated ordinary transition has mass at most one. The corresponding quadrature sum is at most $1+\delta$ by the single-factor bound. A contact factor integrates to at most $2(1+1/4)/\sqrt h<70$ by the Gaussian first absolute moment and the bound on the wall increment. Its quadrature mass is at most $70+\delta$. Thus each remaining chain has mass below $(70+\delta)(1+\delta)^{300}<100$, including the empty case. The total allowance per mass used in the program is
$$
 300\cdot100^2\delta+36\cdot512/(2.7)^{39}<10^{-10}.
$$
Rounding errors in the quadrature sum are enclosed separately.

## 5. Integer arithmetic

[The generator](../sim/cart/gate/certify_contact.py) uses fractions and integer square roots. With $T=2^{160}$ it bounds each square root by adjacent multiples of $1/T$. Machin's formula and alternating series check the interval of width $10^{-20}$ for $\pi$. The generator isolates all 16 roots of the shifted Legendre polynomial $P$ by sign changes, then evaluates its derivative term by term over each isolating interval. For root $x$ the shifted weight is $1/(x(1-x)P'(x)^2)$. The program verifies for each mapped node and weight that the integer supplied to the summation and its successor enclose the exact value in units of $1/Q$ with $Q=2^{54}$. The polygon vertices are rounded down for lower barriers and up for upper barriers.

[The summation](../sim/cart/gate/contact_sum.cpp) propagates nonnegative masses, including the weight at the current knot. Each job rounds in one direction. Bound the absolute difference of two ordinates by changing the difference of the stored integers by one unit in either direction, clipping at zero. Each ceiling gap is likewise bracketed by adjacent integers. Use the opposite exponential bound in the subtracted reflection term. A discarded band of transitions with squared displacement above $80h$ has free exponential below $1/Q$. On each interior step the upper job adds one unit times the full preceding mass before applying the Gaussian multiplier. Both contact steps use the full band.

For $h=p/q$ the two exponential arguments have form $z=dq/(2pQ^2)$, with $d$ either a squared integer distance or four times the integer gap product. For $z>40$ use $[0,1/Q]$. Otherwise split $\lfloor Qz\rfloor$ into six 10-bit chunks. Each table stores lower estimates of $e^{-j x}$ for $0\le j<1024$, with $x=2^{10i}/Q\le1/16$. The degree-31 alternating Taylor sum for $e^{-x}$ rounded down at scale $T$ loses at most $2/T$. Repeated multiplication loses at most $3j/T$ in total before conversion. Each converted entry is low by at most two units at scale $Q$. Five rounded products cost another five units. Truncating the original argument can increase the value by at most one unit. Thus subtract one for the lower bound and add 17 for the upper, clipping at zero and one.

For an overflow check, $p\le2048$, $q\le2^{20}$, and the cutoff is applied before multiplying $d$ by $q$, so this product when needed is at most $80pQ^2<2^{126}$. The two gaps are at most $8Q$. The contact multiplication divides by $Q$ before multiplying by $2q$. Each scaled kernel is checked below $1024Q$ and the preceding total below $256Q$. Hence the dot product including the band allowance fits in 128 bits. Before applying the normal multiplier the code checks a tighter bound $16384Q^2$ on the dot product. After division by $Q$ the multiplier is at most $20Q$ and the product is below $2^{127}$. Density is checked below $1024Q$ before applying a weight of at most $Q+1$. Running totals are kept in wide integers through the range check. The zero-ceiling checks compare the two unnormalized answers at duration one with $2\phi_1(0)$ by reflection and $\phi_1(0)/8$ by cyclic exchangeability on eight cells.

## 6. The competing lower wall

Let $b=\ell^3/12$, $\tau=\sqrt b/4$ and $v$ be the largest negative contrast. The [nonpositive payment](cart-walls.md#2-stop-at-a-nonpositive-signed-maximum) contributes
$$
 B_{\rm stop}=b(A/D)-(7b/16)(S/D),
 \qquad S=T(U\wedge C_0\,;\ v\le\tau).
$$
Here $S$ additionally requires staying above $C_{-\tau}$ on the middle half. The strip width is at most $\tau\sqrt\ell/2=\ell^2/(16\sqrt3)$.

Upper bound $S$ by retaining only the first and last entrance segments of the **upper incoming polygon**, and imposing the strip at 80 sites $\ell/4+j\ell/160$, $j=1,\dots,80$. Each entrance has mass below 70. Both outer durations are at most $1/8$. Starting at $\ell/4$ with unrestricted ordinate, each new strip restriction multiplies remaining forward mass by at most the width times the free transition density at zero over time $\ell/160$. The last strip site has at least $1/8$ of free time before the final entrance segment, with transition density at most two. Hence
$$
 0\le S/D\le
 \frac{9800}{D_-}\left(\frac{80\ell^3}{768\pi}\right)^{40}
 <10^{-12}
$$
on every row, where $D_-$ is the calculated lower mass. This avoids a separate quadrature for two absorbing boundaries. The grid contribution is at most $b(1-p_{\rm grid})$ by the payment cap, giving the last column of the result.

[CartWallStep.lean](../lean/HaarRisk/CartWallStep.lean) checks the reflected exponent inequality, accumulation of one-coordinate errors, iteration of the strip test, and the sign and payment intervals from mass bounds. The Brownian disintegration, analytic error estimates and integer program are outside that formalization. See [reproduction instructions](../sim/cart/gate/README.md#continuous-stopping-probability).

## 7. From the sign to the winner

The same mass ratio with $C_y$ gives the signed maximum distribution at positive thresholds $y$. Differences of ordered bounds can then price height bins. For the next step first locate the winner in a **time interval** as well. If the maximum on a chosen closed subinterval exceeds $y$ while all other search sites have contrast at most $y$, the winning site is inside that interval. The event mass is the difference between passage with the extra ceiling only on the complement and passage with it everywhere. Use one-sided limits at subinterval boundaries. Subtract an upper bound on the second mass from a lower bound on the first. For intervals with disjoint interiors the tests at a common threshold are disjoint by continuity. The [positive-winner calculation](cart-positive.md) uses height bands with this test and bounds the competing negative peak and child payments on the four examples. The uniform long-root comparison stays open.
