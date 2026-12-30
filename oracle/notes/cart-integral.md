# Integrating the last two signed CART cuts

*Finite-grid calculations on four selected states. The uniform continuum bound remains open.*

The [three-wall proposal](cart-walls.md) drops a child payment if two endpoint constraints and one extra constraint fail to describe its inherited tests. The motivation is to keep enough of the history to estimate the signed score through eight cuts. We want a spatial mean above **3.001 in every terminal contact state**. The [deterministic long-root draft](cart-propagation.md#8-one-long-root) gives 2.101 in the long-root limit against the equal-bin benchmark of 3.

The finite calculation works on the selected examples. Its strongest check is an [integer enclosure](../sim/cart/gate/enclose_four.md) for a three-wall example, including a family of nearby walls. The main concern is the change in the bridge law when the barriers are monitored continuously. On all four examples a 16-cell grid gives a larger chance of continuing at a positive signed maximum than the estimate using an upper bound from two polygons. A [subsequent integer calculation](cart-contact-sign.md) supplies error bounds on all four examples and covers the nonpositive payment.

## 1. Grid and normalization

Take [four incoming nodes](../sim/cart/gate/wall_states.md) from the length-33 state-9 pilot. The first two have two walls. The others have three. The examples were chosen for their geometry and have no population weights. At each node start again with an ordinary pinned bridge on $n$ equal cells and restrict it to the incoming tests at the $n-1$ interior sites. This changes the law from the pilot. We evaluate both horizons at each node, even on path 29 which had only one cut left in the pilot.

Use the [winner integral](cart-walls.md#3-the-calculation-to-try-next) at each of the last two levels. Work in raw cost units, with $b=\ell^3/12$. At site $i$ put $r_i^2=\ell i(n-i)/n^2$, $s_i=\ell r_i/2$, $G_i=s_i^2$. The signed height is $m=s_i+z$, with $z$ the standardized noise there. Integrate against the normal density of $z$, up to the inherited cap. The search includes both ends of the middle half whenever present. All child searches use the original grid restricted to the child.

Given the ordinate $r_i z$, subtract the linear interpolant on each side from all remaining upper limits, including the new search ceiling. Each residual bridge now has zero endpoints. For the passage test at $-y$, also impose $m\ge-y$ and translate all lower limits on the search. Children use only the upper limits. Stop at nonpositive $m$. At a positive split the forced tips contribute their bias even at the horizon. Other unfinished nodes pay zero, as does a nonforced node with no search sites. Discarding a child removes only its numerator. Its probability of passing the upper tests still multiplies the sibling contribution and enters the parent payment.

[The Lean file](../lean/HaarRisk/CartWallStep.lean) checks the sum over winning sites, the integrands under the restricted product law at a pin, the pruning identity, and the direction of numerical inequalities. The product law, absence of relevant ties and numerical enclosures enter as hypotheses where needed. The finite Gaussian justification uses conditioning at a fixed site and the bridge Markov property. There is no positive probability of a prescribed winning site in the continuum.

## 2. Numerical checks

The [program](../sim/cart/gate/integral.cpp) propagates the standardized bridge between constrained sites by Gaussian transitions. For sites $i<j$ the correlation is
$$
 \rho=\sqrt{i(n-j)/(j(n-i))}.
$$
Use the normal CDF on the last site. Use Gauss–Legendre quadrature on earlier ordinates and on the winning height, truncating the integrated standardized noises at $\pm8$. Split the height integral at the local payoff changes $0,\pm\sqrt b/4,2s_i$, at signed and reflected incoming contrast limits, and at the child discard thresholds. Subdivide to width at most two. Child integrals can introduce further changes as the parent height varies.

Here are results at 16 cells and orders 12 for height and 32 for the other ordinates. $D$ is survival of the inherited tests. The scores are conditional means. Full retains all walls. Loss is the removed payment integrated directly. See [all rows](../sim/cart/gate/integral.csv) and [reproduction](../sim/cart/gate/README.md#integrating-the-final-two-cuts).

| Path | $D$ | One cut | Two cuts, three walls | Two cuts, full | Loss |
|---:|---:|---:|---:|---:|---:|
| 4 | 0.01881046 | 0.80386120 | 0.90210097 | 0.90210097 | 0 |
| 29 | 0.03386994 | 0.15189098 | 0.15377560 | 0.15377560 | 0 |
| 69 | 0.04481720 | 0.16355912 | 0.17205906 | 0.17205906 | 0 |
| 1346 | 0.04329285 | 0.10760236 | 0.11020063 | 0.11020919 | 0.00000856 |

* Summing the winning masses should recover $D$. Across the 26 rows the largest observed relative discrepancy was below $1.7\cdot10^{-12}$. For the child check, integrate the absolute discrepancy of each evaluated child's mass times its sibling's mass against the parent pin density, sum and divide by $D$. The maximum was below $2.1\cdot10^{-14}$.
* Across the 16 unperturbed cases at 4, 8, 12 and 16 cells, changing both orders from 10 and 28 to 12 and 32 moved the two-cut means by less than $4.7\cdot10^{-9}$. At orders 6 and 16 the relative mass discrepancy reached 0.0001193. These checks do not bound quadrature errors in the score.
* [Independent rejection sampling](../sim/cart/gate/draw_walls.py) used a million proposed bridges per case. Compare $D$, the first mean, both second means and paired loss against the integrals. All 80 differences passed a regression tolerance of five empirical standard errors with a floor of ten maximal observations divided by the sample size. Use range 1 and all proposals for $D$, range $b$ and the accepted count for scores. The floor allows for unseen rare events. This is a diagnostic. On path 1346 at 16 cells the paired loss was $0.00000997$ with standard error $0.00000249$.
* On path 69 at four cells the separate integer calculation bounds the two-cut mean by $[0.169611979,0.169664816]$, containing the quadrature value $0.169638589$. With padding 0.001 as defined below the integer interval is $[0.169584397,0.169691799]$. All three walls are active, but no discarded child is needed on this example.

## 3. Changing the walls

**Which children get discarded?** Fix a winning site and one of its children. Of the three incoming walls, retain the contact $K$ at the endpoint we kept. Call the departing wall $A$ and the extra wall $E$. For $A$ take sites inside the child with $A<K$ and $A\le E$. For $E$ take sites with $E<K$ and $E<A$. At each such site the candidate $W$ must also beat the new ceiling, which requires
$$
 m>s(x)+W(x)/r(x)
$$
in the parent search. Use threshold $-\infty$ outside that search. Minimize the threshold for each candidate separately, taking an empty minimum as $+\infty$. Discard the nonforced child if $m$ exceeds the larger minimum. This implements the pilot tie rule and adds at most one breakpoint per child.

The [path 1346 witness](../sim/cart/gate/wall_contact.md#a-change-between-mesh-sites) shows why a coarse test is unsafe. At $t=3\ell/8$, $m=0.07$, the right child should be discarded. A departing wall beats both contacts and the extra wall at $23\ell/32$. The extra wall wins at $7\ell/8$. The first fact is invisible on the 8- and 16-cell grids. Holding the probability law and grid searches fixed while checking dominance at 65,536 subdivisions gives the following conditional raw losses.

| Grid | Loss on grid | Loss with fine dominance check |
|---:|---:|---:|
| 8 | 0 | 0.00005590 |
| 16 | 0.00000856 | 0.00005166 |

The finer check also remains discrete. Even certifying all dominance decisions would leave the passage law to be controlled.

**Wall uncertainty.** At every site $x$ allow each finite upper wall to vary independently by at most $\epsilon(x)=\eta\min(x,\ell-x)$, keeping the labels, supports and length fixed. Call the common tight event $C$ and the loose event $B$, of masses $D,U$. Every admissible event lies between them. On $C$ the same path fixes all cut locations and heights. A discard can change when the walls change. Flag a candidate as possibly needed using its value minus $\epsilon$, and the competing incoming values plus $\epsilon$. The new signed ceiling stays fixed. If both candidates are possibly needed, zero the payment for the lower estimate, even if their witnesses require incompatible changes to the walls.

Let $F$ be the unrestricted two-cut numerator over $C$, and $J$ the amount removed under this conservative rule. The conditional three-wall mean for any member of the family lies in
$$
 \left[\frac{F-J}{U},\ \frac{F+b(U-D)}{U}\right].
$$
For the lower endpoint use nonnegativity on the remaining mass. For the upper endpoint do the same with unused bias $b$ minus the score, whose integral on $C$ is at least $bD-F$. See the Lean lemmas on bracketing and replacement. The one-cut version uses the one-cut numerator and $J=0$. The interval intentionally charges all discarded credit in its width, even for exact walls. The table below evaluates the formulas in floating point.

To compare to the pilot, multiply a raw width by $L/\ell$ with $L=2\sqrt[3]6$. Over disjoint incoming intervals the normalized total is a length-weighted average of these rescaled contributions. At eight cells we get

| Path | Width at $\eta=0.001$ | Width at $\eta=0.005$ |
|---:|---:|---:|
| 4 | 0.006937 | 0.034362 |
| 29 | 0.001417 | 0.007039 |
| 69 | 0.001428 | 0.007097 |
| 1346 | 0.001006 | 0.005002 |

On these examples the widths are smaller than the pilot margin of about 0.1. No control over earlier levels, motion of wall supports, or other reachable states follows from the table.

## 4. What to certify next

The first probability needed for the stopping rule is especially simple. Given the incoming upper tests, the probability of $m>0$ is one minus a ratio of passage masses. The numerator adds the zero-height signed ceiling. In continuous time both masses use the same endpoint contact normalization. [Bounding each envelope by two polygons](../sim/cart/gate/wall_contact.md#bracketing-a-curved-envelope-by-two-polygons) gives a test without integrating over the winning site. Path 1346 gives 0.09537 at 16 cells versus approximately 0.07620 to 0.08001 with the contact polygons. A change in this probability alone does not determine the direction of the score error.

[The continuous stopping calculation](cart-contact-sign.md) now encloses the polygonal passage masses and bounds the competing lower-wall correction using 80 strip tests. The [positive-winner bounds](cart-positive.md) extend the continuum calculation to two cuts on these examples. The range of reachable states remains to be covered. The very small finite-grid mass discrepancies address none of these limiting steps.
