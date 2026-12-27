# Integer enclosures for path 69 on four cells

Run [enclose_four.py](enclose_four.py) from this directory with standard Python
and assertions enabled. The output endpoints are in billionths. The optional
argument allows each finite noise ceiling at each site $x$ to vary independently
by $\pm\eta\min(x,\ell-x)$, keeping its domain fixed. The inputs are the exact
decimal numbers of [path 69](wall_states.md).

```sh
python3 -B enclose_four.py
python3 -B enclose_four.py .001
```

| Quantity | $\eta=0$ | $\eta=0.001$ |
|---|---|---|
| Survival $D$ | [0.214204361, 0.214376223] | [0.213944384, 0.214637934] |
| Nonpositive maximum | [0.147063153, 0.147183654] | [0.147063153, 0.147183654] |
| Nonpositive plus positive winners | [0.214179823, 0.214402539] | [0.213919366, 0.214664398] |
| Conditional raw mean, one cut | [0.153575827, 0.153663316] | [0.153474961, 0.153763453] |
| Conditional raw mean, two cuts | [0.169611979, 0.169664816] | [0.169584397, 0.169691799] |

These are computer-assisted bounds for the finite grid. They include no
continuum discretization estimate. Both depths use the original interior
sites. The active walls from left to right are the left, extra and right
walls, verified by strict interval comparisons. After either edge cut, the
departing contact cannot improve the inherited envelope anywhere in the
longer child. The other child and both children of a center cut are forced
($\ell/2\le0.67$). Discarded payment is therefore zero. This example does
not test a positive discard.

## Calculation

Write $s_i=\sqrt{G_i}$ and $D_i=s_i+Z_i$ for the root contrasts. Let $C_i$
be their inherited upper limits, all positive. Given $D_i=m$, for another
site $j$ put $\rho=\operatorname{Corr}(Z_i,Z_j)$, $\sigma=\sqrt{1-\rho^2}$.
The residual $W_j=(Z_j-\rho Z_i)/\sigma$ is the child's standardized
noise and $D_j=\rho m+\sigma(s'_j+W_j)$, with $s'_j$ the child signal.
These identities follow by subtracting the chord through the pinned site.
The bridge covariance gives $\rho=1/\sqrt3$ for adjacent sites and $1/3$
for opposite edges. The two residuals are independent given the center and
have correlation $1/2$ given an edge.

Conditioning at the center gives $D$, $\Pr(\max D_i\le0)$ and
$A=\Pr(-\tau\le D_i\le0\ \forall i)$ by products of normal interval
probabilities. Separately, integrate each positive winning height
$0<m\le C_i$ with density $\phi(m-s_i)$. The two remaining upper tests
are $D_j\le\min(m,C_j)$. Call their conditional probability $P$ and write
$P_r$ when also imposing $D_j\ge-r$. The mass check adds these winner
integrals of $P$ to the nonpositive mass.

Accumulate the shortfall from $b=\ell^3/12$. For a nonpositive maximum
its integral is $7bA/16$. For a positive winner the local shortfall from
the gain, integrated over the residuals, is
$$
 G_i P_{\max(m,\tau)}-\min(G_i,(m-s_i)^2) P_m.
$$
This is the [two-test payment](../../../notes/cart-walls.md#2-stop-at-a-nonpositive-signed-maximum)
subtracted from $G_iP$. Since gain and child biases add to $b$, a forced
child costs no shortfall. At depth one an edge winner adds the unearned
longer bias $b'P$ with $b'=27b/64$. At depth two, `child` replaces this
term by the same shortfall calculation for the two remaining sites, keeping
their conditional upper tests. Both child signals equal $\sqrt{2b'/3}$,
so for a child winner of residual noise $x$ the other noise must be at most
$x$. All grandchildren are forced. Divide the integrated shortfall by $D$
using opposite denominator endpoints and subtract from $b$.

## Arithmetic

All operations use integers or rational numbers. Square roots and endpoint
expressions round outward on a $1/65536$ lattice. For each integration
cell of width at most $1/1024$ evaluate the constraints over the whole cell.
Use the contained rectangle for the lower mass and the containing one for
the upper. With correlated residuals, condition on the first value $x$.
The second coordinate's limit $y$ becomes $(2y-x)/\sqrt3$ in standard
normal units. Bound this expression over the cell and multiply by the
normal mass of the cell. Winner density bounds use the nearest and farthest
possible noise to zero. Subtracted masses use opposite bounds. Shortfalls
are nonnegative, so one may clip negative lower bounds at zero and include
partly feasible cells in full for upper bounds.

As in [strip.py](strip.py), the density table uses $d=2\cdot65536^2$,
scale $S=10^{40}$ and the cubic Taylor lower bound for $e^{-1/d}$.
If the initial error in units of $1/S$ is at most
$e=\lceil S/(24d^4)\rceil+3$, the squared multiplier costs at most
$2e+1$. The successive odd-power ratios thus cost at most
$e+j(2e+2)$ at index $j$, including multiplication roundoff.
Summing these errors and one unit per product through $n$ factors gives
at most $n^2(e+1)$ for $e^{-n^2/d}$. The script checks a looser bound
below $10^{-12}$ through 8. With $3.141592653589<\pi<3.141592653590$
the scaled density is low by at most 3 units of $10^{-12}$.
Trapezoids from zero have additional error at most
$8/(12\cdot65536^2)$ since $|\phi''|\le1$. Including integer rounding
gives absolute CDF error below $200\cdot10^{-12}$. For each omitted
lower tail below $-7$, Mills' inequality gives less than $2\cdot10^{-12}$.
