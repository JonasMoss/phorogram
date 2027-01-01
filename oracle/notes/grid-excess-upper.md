# Removing every other grid point costs order at most the mesh

**Paper argument.** In the notation of [many knots](many-knots-rate.md),
let $f$ be an $H^1[0,1]$ density and $X$ an iid sample of size $n$.
Then for all integers $G\ge n\ge1$,
$$
  \mathbb E(L_G-L_*)\le C/G
$$
with $C$ depending only on an upper bound for $Q=\int |f'|^2$.
In particular no positive lower bound on $f$ is required.
Section 6 extends this to deterministic menus with maximum gap $d\le1/n$.
Together with the [lower bound](many-knots-rate.md#55-the-proof-in-lean) this proves the
optimal order $1/G$ for nonuniform densities. An [independent AI
review](../reviews/grid-excess-ref.md) checked both proofs.

For equal grids the bound is also proved in **Lean**
([`grid_upper`](../lean/MenuOrder/Upper.lean)), for each density
with a constant that may depend on it. The [proof
there](many-knots-rate.md#45-the-proof-in-lean) has the same main steps
as sections 1 to 5. The bound of section 6 is in Lean too, for every
set fixed before the data
([`menu_upper`](../lean/MenuOrder/Menus.lean)). The proof there
compares the menu with an equal grid in one step, so no grid with
uneven cells is needed.

## 1. A local change of menu

Put $V=\int|f'|\le\sqrt Q$, $M=\max f\le1+V$ and $K=M+2V$. Write $H,\mu,s=H-\mu$ for a bin's
empirical height, true average and residual. Ignore the null event of a
sample on any of the countably many grid points used below. For **any**
minimizer on any finite menu containing 0 and 1, at each knot put
$\phi=|\Delta\mu|$. The merge identity (2.1) in [many knots](many-knots-rate.md)
and comparison with deletion give
$$
 |\Delta s|\le\phi,\qquad |\Delta H|\le2\phi,\qquad
 \sum\phi\le 2V,\qquad 0\le H\le K.
$$
Indeed each jump in true averages costs at most the variation across
its two bins, and the residuals average to zero. The menu can depend on
the observations. Fix a deterministic tie rule.

Suppose two samples agree outside a block $B=[l,r]$ of length $b$
and have the same number of points inside, at most $200Knb$.
Neither sample may hit the block endpoints.
Their menus agree outside the open block and both contain $l,r$.
For an optimizer on the first sample let $F$ be the sum of $\phi$ over
its knots strictly inside $B$. Then a partition for the second sample
**using no knot inside** $(l,r)$ costs at most the first optimum plus
$$
 C b F. \tag{1}
$$
If there are no such knots, reuse the partition. Otherwise consider the
consecutive bins joined by those knots. All except the first and last
have total length at most $b$. The ranges of their means and residuals
(including both outer bins) are at most $F$. Merging any consecutive
subgroup costs at most the weighted sum of squared deviations of its
means about their pooled mean, since pooling reduces squared residuals.
If $F=0$ merge them all. If either outer length is at most $A b/F$,
$A=4(1+2V)$, merge them all again. Using the other outer mean as a
reference costs at most $(b+A b/F)F^2\le C b F$. This partition has
the same cost on the second sample.

Otherwise merge all but the last into one at cost at most $b F^2$.
The resulting pair still has jumps of means and residuals at most $F$
by convexity. Move its shared knot to $l$ and use the second sample.
The two old widths exceed $A b/F\ge 2b$. Changes in width, empirical
mass and true mass are $u,d,e$ in the left bin and their negatives
in the right, all bounded by $C b$ in absolute value. For width $w$
the change in the bin contribution to $\int(H^2-2Hf)$ equals
$$
 H^2 u-2He+2s(d-Hu)
 +\frac{(d-Hu)^2+2(d-Hu)(\mu u-e)}{w+u}.                    \tag{2}
$$
This follows by substituting $H+(d-Hu)/(w+u)$ for the new height.
Summed over the pair the linear terms cost at most $C b F$ by the jump
bounds. Each remainder is at most $C b^2/w\le C b F$ in absolute value.
The unchanged $\int f^2$ cancels, proving (1).

## 2. Separating easy movements from deletions

Let $\delta=1/(2G)$ and first assume $n\delta\le1/(10^4 K)$.
Keep all even grid points. Flag an odd point $k$ if **both** adjoining
cells of width $\delta$ contain observations. Keep every unflagged odd
point and keep each flagged point independently with probability $p$.
Equivalently give every odd point an independent uniform mark and keep
it if unflagged or its mark is at most $p$.

At $p=0$ move every remaining odd menu point to an even neighbor through
an empty cell, linearly in time $t\in[0,1]$. The points stay strictly
ordered up to time 1. On every compact time interval short of 1, the
optimal loss is a minimum of finitely many continuously differentiable
functions and hence Lipschitz. At points of differentiability use the
derivative of an active partition. For each knot (2) gives a derivative
bounded by $C\delta\phi$ in absolute value, since no empirical mass
moves across the knot and $f$ is continuous. Sum and integrate. At 1
any bin that collapses is empty, so its cost tends to zero. The finite
minimum converges to $L_G$ since the even menu was available all along.
Thus the movement costs at most $C\delta$.

For each odd $k$ let $\Delta_k$ be the optimal loss with it forbidden
minus the optimum with it forced **available**, using the marks at all
other points. Conditional on the sample the mean loss is a multilinear
polynomial in the separate retention probabilities of the flagged
points. Differentiating on the diagonal shows that the expected loss
increase from $p=1$ to $p=0$ is
$$
 \int_0^1\sum_k\mathbb E[1_{\{k\ {\rm flagged}\}}\Delta_k]\,dp .
$$
We bound the sum by $C\delta$ uniformly in $p$. Only flagged $k$ with
$\Delta_k>0$ matter. The optimizer with $k$ available then uses it and
both its neighboring bins have length at least $1/(Kn)$ since they
contain observations.

## 3. Finding blocks inside the neighboring bins

Choose an odd multiple $r_0$ of $\delta$ in $[1/(10Kn),1/(5Kn)]$,
and put
$$
 r_i=3^i r_0,\qquad A_i=100K(1+1/(i+1)).
$$
On each side of $k$ separately take the first index $i\ge0$ for which
the adjoining interval of length $r_i$ contains at most $A_i n r_i$
observations. It suffices to search up to the last radius within that
neighboring bin. Indeed this radius exceeds one third of its length,
and the whole bin has height at most $K$. Thus the selected left and
right blocks, at indices $i,j$, lie inside the respective bins. Their
outer endpoints are even. Write $m=\max(i,j)$, $R=r_m$. For this pair
of indices denote the event under consideration (flag, positive
$\Delta_k$ and these first indices) by $E_{kij}$. We sum only over
blocks fitting in $[0,1]$. Formula (1) on the unchanged sample, removing
$k$ from the menu, gives $\Delta_k\le C R$ on this event.

For each **fixed** triple $(k,i,j)$ put $B=[k-r_i,k+r_j]$, $y=\max_B f$
and $\eta_m=1/(10(m+1)^2)$. Call the triple regular when $y>0$ and
$\min_B f\ge(1-\eta_m)y$. Write
$$
 d_m=\exp(-c\,3^m/(m+1)^4)
$$
for a sufficiently small fixed $c>0$. All constants below are uniform
over the triples, the menu marks and $p$.

For irregular triples,
$$
 \Pr(E_{kij})\le C (n\delta y)^2 d_m .
$$
Indeed designate an ordered pair of distinct sample indices falling
one in each cell. If $m>0$, on a side of index $m$ the previous radius
$r_{m-1}$ failed. Even allowing the designated points, the remaining
count must exceed $A_{m-1}nr_{m-1}-2$ with mean at most $Mnr_{m-1}$.
A binomial upper tail gives $C\exp(-c3^m)$. At $m=0$ use the pair
bound alone. Since $\eta_m y\le\int_B|f'|$ in the irregular case,
for fixed $i,j$ we have
$\sum_{k\ {\rm irregular}}y^2\le CM\eta_m^{-1}(R/\delta)V$
by bounded overlap. Their contribution to the sum in §2 is at most
$$
 C R(n\delta)^2 d_m \eta_m^{-1}R/\delta
 \le C\delta\,9^m(m+1)^2 d_m .                              \tag{3}
$$

## 4. Conditional exchange for regular triples

Fix a regular triple in advance. Condition on the menu marks, the
assignment of each observation to left block, right block or outside,
and the positions outside. Call this information $\mathcal D$. Resample
the two blocks independently according to the conditional law to get
$Z$. Given $\mathcal D$, $X$ and $Z$ are independent copies. **Do not**
condition on the first indices. We need the estimate
$$
 \Pr(E_{kij}\mid\mathcal D)\le C(n\delta)^2 d_m.              \tag{4}
$$
For this event to be possible the fixed counts must satisfy the two
selected bounds. Assume they do. Each point on the left has conditional
probability at most $\delta/((1-\eta_m)r_i)$ of lying in the left cell,
and similarly on the right. A union bound over designated pairs gives
$C(n\delta)^2$. For $m>0$, choose a side attaining $m$. Given the
designated pair in the two cells, the remaining count on that side
inside the previous radius is binomial of mean at most
$A_m n r_{m-1}/(1-\eta_m)$. Failure requires it to exceed
$A_{m-1}n r_{m-1}-1$. Since
$$
 A_{m-1}-A_m/(1-\eta_m)\ge 50K/(m+1)^2,
$$
the gap after subtracting one is at least $25Knr_{m-1}/(m+1)^2$
for all sufficiently large $m$. The binomial Bernstein inequality gives
$C d_m$, enlarging $C$ for the finitely many small levels. This proves
(4). Also, under the selected count bounds, $k$ is unflagged in $Z$
with conditional probability at least $1/2$, by the left-cell union
bound $200Kn\delta/(1-\eta_m)$ alone.

Use the ordinary menu at $p$ on $Z$, including its usual rule at $k$.
On $E_{kij}$ and when $k$ is unflagged in $Z$, the optimizer on $X$
with $k$ available is feasible on $Z$ with exactly the same cost.
Indeed $k$ is its only knot interior to $B$, the counts on each side
are fixed, and every odd point outside $B$ tests cells outside $B$
because the endpoints are even. Thus the ordinary optimum on $Z$ is
no larger. Apply (1) to this latter optimum, transferring back to $X$
with $k$ forbidden. With $F_{kij}(Z)$ the sum of its jumps of true
means inside $B$, this gives
$$
 \Delta_k(X)\le C R F_{kij}(Z).
$$
For fixed $X,\mathcal D$ on the event, integrate over the unflagged
copies, bounding the right side by its unrestricted conditional mean.
Then integrate over $X$ and use (4) to obtain
$$
 \mathbb E[1_{E_{kij}}\Delta_k]\le C R(n\delta)^2 d_m\,
 \mathbb E F_{kij}(Z).
$$
Here $Z$ unconditionally has the original iid law independent of the
marks. Its ordinary optimizer uses the same rule for every triple,
with no forced availability. Consequently for fixed $i,j$ the sum of
the expectations on the right over regular $k$ is bounded by
$C(R/\delta)2V$, by overlap applied to one common optimizer.
This yields the bound (3) even without the factor $(m+1)^2$.

There are $2m+1$ index pairs with maximum $m$. The series from (3)
converges. With §2 this proves
$\mathbb E(L_G-L_{2G})\le C\delta$ when $n\delta\le1/(10^4 K)$.

## 5. Passing to free cuts

Telescope along $G,2G,4G,\ldots$ when $G\ge5000 K n$. The losses
decrease to $L_*$ since any fixed finite partition can be approached
from the right retaining its counts eventually. The one-bin loss
dominates, so the geometric sum gives $\mathbb E(L_G-L_*)\le C/G$.
For $n\le G<5000 K n$ use Theorem 1 of
[many knots](many-knots-rate.md) at $d=1/n$ to get $C/n\le C'/G$.
Only this last appeal uses more than bounded variation in the constants.

## 6. Uneven deterministic menus

The same bound holds with $C d$ for every deterministic $d$-fine menu
containing $0,1$ when $0<d\le1/n$. Here $d$-fine means meeting every
closed interval of length $d$. It suffices to bound a finite sub-menu.
For infinite menus the infimum is measurable by restricting to a
countable dense subset together with all right-isolated points (also
countable) and the endpoints, approximating other cuts from the right.
Theorem 1 cited above handles $d\ge1/(10^5Kn)$ by using $1/n$.

For smaller $d$, take $J=\lfloor1/(2d)\rfloor$ and choose one point
within $d/2$ of each interior $i/J$. Including the endpoints, all gaps
are in $[1/J-d,1/J+d]\subset[d,4d]$ and their largest-to-smallest
ratio is at most three. Bisect each gap repeatedly, so at any step
the new grid has cell sizes in $[\delta/3,\delta]$, where $\delta$
is its maximum cell size. We detail the changes needed to obtain
the same $C\delta$ bound in this step.

* Index points in order. Even points are the old grid. Cell sizes and
  motion speeds are bounded above by $\delta$, enough for §2. Mark
  and flag using the two actual cells. The estimate (1) is unchanged.
* In §3 keep the nominal radii $r_i=3^i r_0$. On either side of $k$
  use the actual length $a_i$ of the next $r_i/\delta$ cells there.
  This integer is odd. We have $r_i/3\le a_i\le r_i$ whenever these
  cells exist. Apply the count threshold $A_i n a_i$. Within a
  neighboring occupied bin of width $w$ the first radius fits, and
  the last fitting radius has $a_i>w/9$. Indeed the next index would
  use more cells than the bin contains, so $w<3r_i$. This proves
  existence of the stopping indices as before.
* Keep $R=r_m$ for the nominal maximum and $B$ for the actual union.
  Every overlap estimate is still $O(R/\delta)$ since odd points are
  separated by at least $2\delta/3$. The previous radius on the side
  attaining $m>0$ has length $a_{m-1}\ge r_{m-1}/3$, enough for
  the same unconditional tail up to constants.
* In (4) the left cell probability is bounded by
  $\delta/((1-\eta_m)a_i)$, cancelling the new count bound as before.
  The conditional probability of falling in the previous interval on
  the side attaining $m$ is at most $a_{m-1}/((1-\eta_m)a_m)$.
  Thus the conditional mean there is at most
  $A_m n a_{m-1}/(1-\eta_m)$ and the failure threshold is
  $A_{m-1}n a_{m-1}-1$. This retains the same $d_m$ estimate after
  adjustment of constants. The endpoints of $B$ are still even.

This proves the one-step comparison. The maximum cell sizes sum to
at most $4d$, so the limiting argument in §5 applies. The choice of
sub-menu and radii here precedes the sample, apart from the choice
of which indices first satisfy the count bounds.
