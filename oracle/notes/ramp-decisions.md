# Exact decisions for the ramp

See [the Lean table proof and the conic reduction](ramp-cones.md) for the newer scan with a finer mesh.

See [quantitative gap and random samples](ramp-gap.md) for expected polynomial time for exact counts under bounded densities.

Draft proof, building on the [candidate and screening lemmas](ramp-runs.md). The input consists of distinct rational observations in $(0,1)$, an optional rational threshold or rational feasible histogram, and any integer count threshold. Write $N$ for total input bit length. We use the closed count convention and $f(x)=2x$. No simplicity or loss gap is assumed.

## Results

* The loss threshold, optimality of a specified rational histogram, either extreme count threshold, and equality of the extreme counts are in $\mathrm P^{\mathrm{PosSLP}}$. This is an additional upper bound alongside the earlier existential real formulas. PosSLP asks whether an integer arithmetic circuit with constants 0 and 1 and operations $+,-,\times$ has positive output. The reduction below does not establish membership in P.
* Deterministic bit time $2^{O(K)}\operatorname{poly}(N)$ suffices. The parameter $K$ is computable in polynomial time. For the counts it measures just the largest number of free coordinates on a path **inside one block where the count can vary**. For a total loss comparison it measures the whole path. Thus $K=O(\log N)$ suffices for P, even with ties. Many bins can be present.
* Independently of screening, if each extreme count has at least one optimum with at most $k$ free coordinates, both counts and the loss can be recovered (loss as an implicit algebraic expression) in $2^{O(k)}\operatorname{poly}(N)$ bit time given that promise. A loss threshold only needs one such optimum. A free coordinate here is an occupied left endpoint strictly inside its count interval.

### An exact tie on rational input

Take $(1/5,7/12)$. The best one-bin start is $1/5$, since $1-1/\sqrt{2}>1/5$. For two occupied bins the best left endpoints are $(1/12,7/12)$. The first derivative at the start is zero and the derivative at the cut is $1/(4(1-7/12)^2)-3<0$, with that cut at its upper bound. Convexity suffices. Both costs before adding $4/3$ equal $-23/20$, hence $L_*=11/60$ and $(m^-,m^+)=(1,2)$. Here waiting for different counts to have disjoint optimal loss intervals will never decide the tie.

## Which comparisons are needed?

Use the candidate graph and optionally its rational screen at any fixed or polynomial precision. Retain the original edge labels, even when screening used projected knots. At least one representation of every optimum survives. A retained edge may be infeasible at its exact stationary point. Such edges are rejected when evaluating the exact graph. Treat all starts as a single source with the choice of start recorded on the edge. A run of $r$ bins costs $r-1$ free coordinates if anchored and $r$ if it starts freely. The charge is an upper bound even when a stationary knot meets a constraint.

Remove unreachable and dead vertices. Split at each state visited by every source-to-sink path. A state is compulsory exactly when the product of its prefix and suffix path counts equals the total path count. These integers have polynomial bit length (a DAG path is specified by its set of edges). The graph between two successive compulsory states is a block. Every combination of feasible block paths concatenates at matching positions and cumulative counts. There is at least one feasible path through every block because the true optimum survives. Hence global minimization separates into independent block minima, and extreme counts add over blocks.

Compute the least and greatest numbers of occupied bins and maximum free charge of any path in each block by ordinary integer dynamic programming, ignoring exact feasibility. If both counts agree, no exact calculation inside this block is needed for count queries. Otherwise use the exact shortest path recursion in this block. Define $K_{\rm count}$ as the maximum charge over the latter blocks, or zero if none. For the loss define $K_{\rm loss}$ as the sum of the block maxima. [ramp_decisions.py](../sim/ramp_decisions.py) measures both for the screen of [ramp_cert.py](../sim/ramp_cert.py). They are upper bounds. An inconclusive screen need not imply a difficult instance.

For the separate promise result, keep a resource index for the accumulated charge up to $k$ in the unscreened graph and omit transitions above the budget. An actual optimum has a canonical representation cut at **all** observed and domain endpoints, so the charge equals its number of free coordinates. No candidate can improve on the true optimum. The promise ensures that the desired witnesses remain. The same argument covers the promise of at most $k$ occupied bins in the required witnesses.

## A bit bound for one comparison

Each sign required by the algorithm compares a knot with a rational endpoint, two path costs, or a cost with a rational. The paths in a comparison each have charge at most $K$. One anchored bin is rational and costs no charge. In all other edges with total charge $K$ there are at most $2K$ bins per path. It is important here to compare actual path expressions, without nesting expressions for all the discarded DP alternatives.

For an anchored run write $D=B-A>0$, $d_i=c_{\max}-c_i$, $a_i=D^2d_i$, and $u=D^2(E-c_{\max})$. The widths are $w_i=Dp_i/\sqrt{u+a_i}$. The unique root satisfies
$$F(u)=\sum_i p_i/\sqrt{u+a_i}-1=0,\qquad n^{-2}\le u\le1,\quad 0\le a_i\le4.$$
The term with $a_i=0$ gives the lower bound, and the sum of the shares gives the upper bound. This scaling works for arbitrarily short rational intervals.

Here are details of the separation argument. Use base-two absolute logarithmic Weil height $h$. The standard elementary inequalities are $h(xy)\le h(x)+h(y)$, $h(x+y)\le h(x)+h(y)+1$, $h(1/x)=h(x)$ for nonzero $x$, and $h(x^2)=2h(x)$. For a nonzero number of degree $d$, $|x|\ge2^{-d h(x)}$ by applying the height definition to the inverse at the chosen embedding.

Set $Y_i^2=X+a_i$. Multiply
$$\prod_i Y_i-\sum_i p_i\prod_{j\ne i}Y_j$$
over all $2^r$ independent sign substitutions on the $Y_i$. The product is even in every variable, hence becomes a rational polynomial in $X$ after substitution. Its top term comes solely from taking the first product in every factor. Thus it is nonzero, of degree $r2^{r-1}$, and vanishes at $u$. This construction is for bounding size only.

The coefficients after clearing denominators have bit length $2^{O(r)}\operatorname{poly}(N)$. Indeed take a common denominator $Q$ for all $p_i,a_i$, of polynomial bit length. Total degree in the $Y_i$ is at most $r2^r$. Clearing with $Q^{(r+1)2^r}$ suffices. Before clearing, the coefficient one-norm is at most $2^{2^r}5^{r2^r}$ by the triangle inequality. The root's height is bounded by the binary logarithm of the cleared one-norm, by multiplicativity of Mahler measure and Gauss's lemma. Adjoining the root and its $r$ square roots costs degree at most $r2^{2r-1}$. Free-start widths use only square roots of rationals.

Multiply degree bounds over runs and add height bounds using the displayed elementary inequalities. Widths, suffix sums, endpoint contributions, $p_i^2/w_i$ and path costs use only polynomially many terms in their unrolled expressions. Therefore the comparison difference $v$ has degree $2^{O(K)}$ and height at most $2^{O(K)}\operatorname{poly}(N)$. In particular an effectively computable integer $H=2^{O(K)}\operatorname{poly}(N)$ satisfies
$$v=0\quad\text{or}\quad |v|\ge 2^{-H}.$$
To obtain $H$ one can multiply the degree bounds and propagate upper bounds for heights term by term, rounding upwards. These bounds themselves have $O(K+\log N)$ bits.

Approximate to error below $2^{-H-2}$ and test against $\pm2^{-H-1}$. Both inequalities failing means exact equality. Ordinary rational bisection with outward square-root bounds takes polynomial time in $N+H$. Indeed $|F'|$ is between $1/(24n)$ and $n^3$ throughout the bracket. An unresolved sign with residual bounded by $\epsilon$ gives root error at most $24n\epsilon$. Compute the cost term as $p_i\sqrt{u+a_i}/D$ so only polynomially many extra guard bits are needed, since $D^{-1}\le2^{O(N)}$. Free-start radicands lie between $2/n$ and 4. This proves the parameterized bound, including exact rejection of incompatible candidates and exact detection of ties.

## Compressing the high precision into arithmetic circuits

This last step gives the unconditional oracle bound. The preceding bit algorithm by itself does not suffice, since $H$ may be exponential and bisection can take $H$ steps.

Represent a rational by two integer circuits with positive denominator, sharing previous gates. Field operations take constant additional gates and sign tests reduce to PosSLP. A negative denominator can be avoided by multiplying numerator and denominator by that denominator. A dyadic $2^{-P}$ takes $O(\log P)$ gates by repeated squaring. We explain how to approximate an anchored root to $2^{-P}$ with polynomially many gates and oracle tests in $N+\log P$, including when $P$ is exponential.

For $n^{-2}\le t\le5$ start $y=1/4$ and iterate
$$y\gets y(3-ty^2)/2.$$
The residual $e=1-ty^2$ starts in $[0,1-1/(16n^2)]$ and updates to $e^2(3+e)/4\le e^2$. The absolute inverse-square-root error is at most $ne$. Thus $O(\log n+\log P)$ iterations suffice. This also gives ordinary square roots by multiplication.

For the outer root let $I=[n^{-2},1]$, $m=1/(24n)$ and $C=16n^6$. On $I$ one has $|F'|\ge m$ and $|F''|\le n^5$. Taylor's theorem gives exact Newton error at most $C|x-u|^2$. Projection back to $I$ cannot increase the error. Start with a rational approximation within $1/(4C)$ using ordinary bisection as above. For a requested $P$ put $T=P+\lceil\log_2(4C)\rceil+4$. At each step approximate the Newton update to $\tau=2^{-T}$, then project by PosSLP comparisons. In detail, use the inverse square roots and their cubes in $F$ and $F'$. Error $\rho$ per inverse square root induces errors at most $\rho$ and $2n^2\rho$ respectively, since all approximants are between zero and $n$. With $\rho\le\tau/(10^5 n^6)$ the approximate denominator has magnitude at least $m/2$, and the quotient error is at most $2\rho/m+4(n+1)n^2\rho/m^2\le\tau$.

Writing $b_j=2C|x_j-u|$ gives
$$b_0\le1/2,\qquad b_{j+1}\le b_j^2/2+2C\tau\le\max(b_j^2,4C\tau).$$
After $O(\log T)$ steps the root error is below $2^{-P}$. The case $n=1$ needs no root solve. All iterations reuse previously constructed circuits. No exponentially long bit string is written out.

Use $P=H+\operatorname{poly}(N)$ with guard bits as above, and apply the two threshold comparisons to the resulting rational circuit. The ordinary graph and DP have polynomial size. This proves the $\mathrm P^{\mathrm{PosSLP}}$ bound for the listed queries. In particular a polynomial-time algorithm for PosSLP would suffice. There is no converse reduction here.

## Why the proof stops short of P

Even on the all-singleton rational family of [ramp-runs.md](ramp-runs.md), the loss is
$$L_*=-8/3+\frac{2}{n}\sum_{i=1}^n\sqrt{(4i-2)/n}.$$
The counts are immediate there. A loss threshold still asks for a comparison of this specific sum with a rational. This is a restricted sequence, so citing the general sum-of-square-roots problem would not prove hardness. High algebraic degree alone does not imply that deciding its sign takes superpolynomial time. An improved nonzero separation bound for the actual comparison differences, or an entirely different exact sign algorithm, could bypass the cost of the arithmetic oracle.
