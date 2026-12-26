# Equal-height cuts below the quadratic scale

**Reviewed paper argument.** See the [subdivision report](../reviews/grid-subdivisions-referee.md)
and [phase report](../reviews/grid-ratio-upper-referee.md) from two independent
AI reviewers. Section 1 lists the three finite-sample inputs proved in Lean.
Lean also proves (3) for qualifying chains. The conclusions for arbitrary
optimal partitions remain on paper. Throughout, the grid is deterministic.
The target is the true density and the bin masses are empirical.

## Result

Let $f$ be a strictly positive continuous density on $[0,1]$, Lipschitz,
with a finite partition into intervals on each of which either
$c\le f'\le C$ or $-C\le f'\le-c$ almost everywhere, $c>0$.
Section 6 allows isolated zeros of the slope of order less than 13.
Put
$$
 T=n^{1/3},\qquad h=(n^2/G)^{1/5},\qquad \nu=n/G=h^5/n,
 \qquad J=T^2/h=n^{4/15}G^{1/5}.
$$
Use $u=nx$ as distance, so a grid cell has length $\nu$. For an optimal
partition $P$, let $m(P)$ count occupied bins and $v(P)$ count maximal
constant positive pieces. Define
$$
 R=\max_P v(P),\qquad E=\max_P(m(P)-v(P)).
$$
Collapsing equal neighbors leaves the fitted function unchanged. Thus
$\min_P v(P)=m^-$ and $m^+\le R+E$.

**Theorem.** Uniformly for $T\le G\le n^2$,
$$
 \mathbb E R\lesssim_f J,\qquad \mathbb E m^+\lesssim_f J.
$$
If $T/G\to0$ and $G/n^2\to0$ then $\mathbb E E=o(J)$. In particular
$$
 \frac{m^+}{m^-}\to_P1
 \quad\Longleftrightarrow\quad
 \frac{R-m^-}{J}\to_P0 .                                      \tag{1}
$$
Indeed $m^-\asymp_P J$ by [FullCount](../lean/GridH1/FullCount.lean).
Thus any failure of ratio one here requires different optimal functions
with macroscopically different numbers of pieces. At $G\sim d n^2$ for
a positive linear density, [the phase argument for both counts](grid-ties.md)
gives a different mechanism.

**Densities with only one optimal fitted function.** Assume distinct (up to null sets)
rational-valued step functions on any uniform grid, each of integral one,
have different squared distances to $f$. This deterministic hypothesis
implies $R=m^-$ for every sample. Thus (1) gives ratio one, also
$\mathbb E m^+/\mathbb E m^-\to1$. An explicit tame example is
$$
 f(x)=e^x/(e-1).
$$
In fact for $t=e^{1/G}$ the integral of a difference with cell values $d_j$
against $f$ is $\sum_{j=0}^{G-1}d_j t^j/\sum_{j=0}^{G-1}t^j$. Equality of
losses makes this rational, since the squared norms are rational.
Transcendence of $t$ forces all $d_j$ equal and the integrals force zero.
The same argument holds for normalized exponentials with any nonzero
real algebraic exponent by the Hermite–Lindemann theorem.

More generally perturb any density in the first paragraph towards this
exponential by a fixed sufficiently small positive mixture weight.
Each pair of different functions excludes at most one weight, and the
union over all grids is countable. The slope bounds survive. For a tame
starting density in the standard structure of [normal-limit](normal-limit.md)
these mixtures are tame too. Tameness by itself gives no such separation
of rational step functions. We make no general separation assumption in
the upper bounds. The affine ramp is included in those bounds. It fails separation even on
two cells. For $n=4$ and counts $(1,3)$ the constant fit and the two
heights $(1/2,3/2)$ are equally good, since the true cell means are
$(3/4,5/4)$. This example alone says nothing about limiting frequencies.

## 1. Inputs and the two ways to make a cut

Use $0<\lambda\le f\le M$, and write $N(u)$ for the sample count to the
left of $u$ in the new units. A bin of $l$ cells with $k$ observations
has height $a=k/(\nu l)$. At every knot $N$ equals the fitted cumulative
count. We quote the following for $G\ge T$ and $n\ge8$. The finite smaller
sample sizes follow from $m^+\le n$ for the order bound.

* [Energy](../lean/GridH1/Energy.lean), `grid_cheap_all`. The common
  minimum squared loss $L$ satisfies $\mathbb E(nL)\lesssim T$.
* [NearNodes](../lean/GridH1/NearNodes.lean), `grid_near_nodes`.
  For dyadic cells of length $w$ in **probability** coordinates $F(x)$,
  $nw\ge2$, the number of cells containing any selected positive-location
  knots, plus all their distinct ancestors, has a common upper bound of
  mean $O_f(\sqrt{T/w})$ for all optimal partitions and selections.
  This follows by taking zero drift at knots. In $u$ their lengths are
  between $nw/M$ and $nw/\lambda$.
* [MarkedLeaves](../lean/GridH1/MarkedLeaves.lean), `marked_leaves`.
  For local marks $Y_I$ on these cells with $\mathbb E_{\rm Pois} e^{Y_I}\le3$
  under Poisson sampling of intensity $f(u/n)$, the sum over any chosen
  cells on this level is bounded by twice the number of tree nodes plus
  a common random variable with fixed-sample expectation $O(1+\log n)$.
  The mark depends only on the observations inside its deterministic
  cell. The selection may use the whole sample.

The merge test for adjacent bins of heights $a,a'$ gives
$$
 (a'-a)^2\le 2(a'-a)(\bar f_R-\bar f_L).                 \tag{2}
$$
Consequently fitted heights are ordered on each monotone piece for bins
contained there. Always $|a'-a|\le C_f\nu(l+l')/n$.
An occupied bin outside $[\lambda/2,2M]$ costs at least a fixed constant in
$nL$, since it has length $k/a$ in $u$. This pays for all equal-height
cuts at such heights at expected cost $O_f(T)$.

For the remaining heights write the physical width per observation in
cells as $l/k=p/q$ in lowest terms. The count increments on that run
are multiples of $q$, the cell increments multiples of $p$, and
$q=\nu a p\ge\lambda\nu/2$. We divide at $q=h^{5/4}$.

## 2. Different heights and large denominators

Collapse all consecutive empty bins and every equal positive pair except
those in the height range above with $q>h^{5/4}$. The resulting chain is
still optimal. Let $m$ count all its bins and $b$ its remaining equal
transitions. We show, simultaneously over such chains,
$$
 \mathbb E\max (m+b\log h)\lesssim_f J .                 \tag{3}
$$

**Lean theorem.** [SubdivisionUpper](../lean/GridH1/SubdivisionUpper.lean),
`grid_subdivision_upper`, proves (3) for every strictly positive $H^1$
density, for all sufficiently large $n$ and every $T\le G\le n^2$.
It gives one nonnegative integrable random variable of mean $O_f(J)$
dominating $m+b\log h$ almost surely for every qualifying optimal grid
sequence. Use the height bound $2M$ in
[`LargeTies`](../lean/GridH1/SubdivisionChain.lean). This permits equality
at $q=h^{5/4}$ and needs no lower height bound. The formal proof uses
[weighted continuations](../lean/GridH1/SubdivisionWeight.lean) and a
[level sum](../lean/GridH1/StrictUpper.lean) for sequences without
adjacent empty bins. The reduction to these sequences by collapsing cuts,
the identification with visible counts and the small-denominator argument
below remain on paper.

Assign each consecutive pair level $j\ge0$ minimal with total length in
$u$ at most $L_j=2^j h^2$. Let $S$ sum its levels. A pair of length
above $L_j$ crosses a cell boundary at dyadic probability width
$w\asymp_f L_j/n$ chosen so every cell has length less than $L_j$ in $u$.
Each change of cell in the ordered knot list belongs to at most two pairs.
The first point costs at most a constant per level. If $L_j$ is too small
to take $nw\ge2$, use the common $O_f(T^2)$ expected bound on all-grid
occupied counts from [FineUpper](../lean/GridH1/FineUpper.lean) instead
on those boundedly many levels (then $h=O_f(1)$). Empty neighbors have
been collapsed. Sum the near-node estimates $O_f(T^2/\sqrt{L_j})$
geometrically up to $L_j\ge n$. Thus $\mathbb E\max S\lesssim_f J$.

Work first under Poisson sampling. From any given bin the sum of atom
probabilities of admissible next bins with **unequal** heights at level
$j$ is at most $C_f2^{5j/2}$. Indeed put $D=L_j/\nu$ and $W=C_f\nu L_j/n$.
By (2), $0<|k'l-kl'|\le Wll'$. The signed lattice estimate of
[StrictLattice](../lean/GridH1/StrictLattice.lean) with $2W$ gives a sum
of $(l')^{-1/2}$ at most $C W D^{3/2}$ for $l+l'\le D$. Equivalently
group $d\le l'<2d$, divide the determinant by $\gcd(k,l)$, and count
one residue class per signed nonzero value. This gives
$O(Wd(l+d))$ choices and the same sum. A Poisson atom is at most
$C_f/\sqrt{\nu l'}$, giving $C_f L_j^{5/2}/h^5$.

At equal height $l'=ip$, $k'=iq$, so the corresponding sum is at most
$$
 C_f\sum_{1\le i\le 2M L_j/q}(iq)^{-1/2}
 \le C_f\sqrt{L_j}/q\le C_f 2^{j/2} h^{-1/4}.
$$
Multiply each transition weight by
$\exp(1)h^{\mathbf1_{\rm equal}/8}2^{-4j}$ and begin levels at
$L_j=\epsilon 2^j h^2$ for sufficiently small fixed $\epsilon>0$.
The two bounds acquire factors $\epsilon^{5/2}$ and $\sqrt\epsilon$,
respectively, so the sum over all levels is at most $1/2$.
The preceding level-sum bound holds with this fixed change of scale.

There are at most $G(n+1)$ first bins with count at most $n$. Counts on
disjoint deterministic bins are independent. Summing the products over
all chain lengths and conditioning on total $n$ costs only a polynomial
in $n$. Hence the expected positive part of the maximum of
$m-1+b(\log h)/8-4(\log2)S$ is $O_f(1+\log n)$ by the exponential tail.
This proves (3), including the bound on $R$. It controls the expected
number of large-denominator equal cuts by $O_f(J/(1+\log h))$.

## 3. Small denominators and a one-sided test

Group $q\le h^{5/4}$ by dyadic $Q\le q<2Q$. Use
$$
 S_Q=h^5/Q^2,\qquad A=C_f h^{5/2}.                       \tag{4}
$$
On any interval of length $O_f(S_Q)$ in $u$, only $O_f(1)$ maximal runs
at these denominators can have internal equal cuts. Indeed the heights
$1/(\nu(p/q))$ in the allowed range are separated by at least
$c_f\nu/Q^2=c_f S_Q/n$ for distinct fractions. Within a monotone piece
the complete bins in the interval have total height variation
$O_f(S_Q/n)$ by summing (2), and occurrences of a given height form one
run. At most two bins meet the interval ends without being contained.
There are only finitely many monotone pieces. Runs crossing piece
boundaries may be split for counting at the cost of a bounded number
of extra portions.

Consider the equal cuts of one run in the intersection with such an
interval and a monotone piece. Take its first and last cuts for endpoints
and merge the bins in between. For an increasing piece, at any interior
grid site write $D=N-\text{fitted cumulative count}$, and let $l,r$ be the
two distances to these endpoints in $u$. Splitting there changes $nL$ by
$$
 D^2(1/l+1/r)+2D(\bar f_R-\bar f_L).
$$
The average contrast is at least $c(l+r)/(2n)$. When $l,r\ge A$,
$-2M\nu\le D<0$ would strictly improve the loss by (4) with $C_f$
large. From a zero, $D$ drops by at most $2M\nu$ per cell. Thus **between
the first and last cuts at distance at least $A$ from both ends, the
observations stay on or above the fitted line at every grid site**.
Use reversal on a decreasing piece. All other cuts are in two end intervals
of length $A$ (include the endpoints). No assumption about the absence of
observations near a cut is needed.

[EqualRun](../lean/GridH1/EqualRun.lean) proves the one-sided conclusion
in Lean under the local hypothesis `NearSlope` on all subintervals of
the run, in particular for affine targets. The argument above uses only
a lower slope bound in the indicated direction. The same module verifies
the log likelihood comparison used in §4.

## 4. Local exponential bounds

For a deterministic cell of length $O_f(S_Q)$ in $u$ take $Z$ to be
the maximum number of cuts possible in one portion as above. One can use
the largest list of grid sites inside the cell in a single monotone piece
with the following properties. The count differences lie on a line of
allowed height and denominator, and the deep cuts obey the one-sided
test in §3. This is a local mark. Only increments between sites matter.
For $B_Q=1+\sqrt A/Q$, we claim
$$
 \Pr_{\rm Pois}(Z>t B_Q)\le C_f (2+h)^{C_f}e^{-c_f t}.
                                                               \tag{5}
$$
We give the details since paying $\log n$ per visited cell here could lose
the range $h\to\infty$ arbitrarily slowly.

**End intervals.** Starting with the first cut of a list of span at most
$A$, possible further cuts have time spacings $q/a$ in $u$ and prescribed
count increments $q$ per step. Missing steps are allowed. For a specified
sublist with index differences $d_i\ge1$, each increment costs at most
$C_f/\sqrt{qd_i}$ by the Poisson atom bound. The sum over possible next
indices is at most $C_f\sqrt A/Q$. Thus the $j$th binomial moment of the
number of further hits is at most $(C_f B_Q)^j$. Expanding the generating
function at $1+1/(2C_f B_Q)$ gives an exponential tail on scale $B_Q$.

**Deep cuts on a grid of moderate size in the cell.** For fixed first and
last deep sites the line is specified by its total integer count between
them. Write $\mu_i$ for the Poisson means of their successive grid cells,
nondecreasing, and $m=\nu a$ for the mean per cell of the proposed line.
On a count vector $x_i$ with the specified total and all partial sums of
$x_i-m$ nonnegative, the likelihood relative to independent
$\mathrm{Pois}(m)$ variables is at most one. In fact its logarithm is
$$
 \sum_i (x_i-m)\log(\mu_i/m)
 +\sum_i[m\log(\mu_i/m)+m-\mu_i]\le0
$$
by summation by parts and $\log t\le t-1$. Under the constant law,
at each return to the line there is probability at least $c_0>0$ to
fall strictly below on the next cell, uniformly in $m>0$. This follows
from the Poisson central limit theorem for large means and the zero atom
for bounded means. By independence at successive returns the chance of
$j$ returns while staying above is at most $(1-c_0)^{j-1}$, counting the
initial point. This bounds the joint event including the prescribed total,
without division by a bridge probability.

If $\nu\ge(2+h)^{-12}$ the number of grid points in the cell is polynomial
in $2+h$, as is the maximum relevant integer increment $O_f(1+S_Q)$.
Union over endpoints and totals for both tests. This proves (5) in this case.

**Very many grid points.** Put $R_0=2+h$, and now $\nu<R_0^{-12}$.
Treat each end sublist and the deep sublist separately. A sublist of
length at most one costs one. For each longer sublist specify $q$,
the number of steps between its first and last cuts (at most $2MA/q$
for an end sublist), and those two times rounded down on a local mesh
$\delta=c_f R_0^{-8}$. There are polynomially many choices in $R_0$.
By interpolation all possible step times lie in specified windows of length
$\delta$, with centers spaced at least $c'_f q$ for sufficiently small
$\delta$. Clip windows to the cell. For the end test, on a chosen sublist
condition on all counts inside its disjoint windows. The independent gaps
between windows have lengths at least $c''_f qd_i$. The required gap count
has at most $1+X_i+X_{i+1}$ possibilities where $X_i$ is the count in the
$i$th chosen window. The expected product of these factors is at most
$C_f^j$ by independence and bounded second moments. Count the sublists
for which some common first time and some choices
in the other windows realize the required counts. Their expected number
for size $j$ is bounded by $(C_f B_Q)^j$ by the same sum as before.
A realized list of $k$ further cuts gives at least
$\binom{k}{j}$ such sublists for each $j$. Summing with the same
generating function therefore bounds the maximum possible $k$.

For the deep test each cut except the last requires at least one observation
in the next cell by the one-sided condition. Enlarge the windows to the right
by $\nu$, reversing the direction for a decreasing piece including the
choice of the next cell. The windows are disjoint for large $h$, and the sum of their means is
$O_f((1+S_Q)(\delta+\nu))=O_f(1)$. The total number of observations there
therefore has an exponential tail. For bounded $h$ just bound all cuts by
one plus the total count in the block of bounded length. Union over the
rounded schedules to obtain (5).

## 5. Assembly

Take dyadic probability cells with $nw\asymp_f S_Q$. Only classes
$Q\gtrsim_f\max(1,\nu)$ occur, so $S_Q\lesssim_f n$. Also
$S_Q\ge h^{5/2}$. Use $2\le nw\le n$, adjusting constants if needed.
There are $O_f(1)$ portions per visited cell by §3. By (5) the marks
$c_f Z/B_Q-C_f\log(2+h)$ have exponential moment at most three.
Apply the two tree bounds of §1 to cells containing the cuts, obtaining
an expected simultaneous upper bound for their count in this class of
$$
 C_f B_Q\left(\frac{T^2}{\sqrt{S_Q}}\log(2+h)+1+\log n\right).
$$
The last terms are absorbed since $S_Q\lesssim_f n$. Dividing by $J$
gives at most
$$
 C_f\log(2+h)\left(\frac{Q}{h^{3/2}}+h^{-1/4}\right).
$$
Summing over the dyadic classes gives $O_f(h^{-1/4}\log^2(2+h))$.
With §2 and the height exceptions this yields
$$
 \frac{\mathbb E E}{J}\lesssim_f
 \frac{h}{T}+\frac{1}{1+\log h}+h^{-1/4}\log^2(2+h).   \tag{6}
$$
Since $h/T=(T/G)^{1/5}$, this proves the theorem. The upper order for
$m^+$ extends to all grids by $m^+\le G$ below $T$ and the quoted
all-grid upper bound above $n^2$.

## 6. Finite-order zeros of the derivative

Allow finitely many additional one-sided pieces, parametrized by distance
$x$ from their exceptional endpoint, with fixed sign of derivative and
$|f'|\asymp_f x^\alpha$ almost everywhere, $0<\alpha<13$. Thus the
result includes positive smooth densities with finitely many simple
critical points and no other zeros of the derivative. The restriction
13 comes from the estimate below. We do not assert sharpness.

Only §§3–5 change. Work separately for each piece and class $Q$.
On dyadic shells $r/2<x\le r$ inside the piece put $b=r^\alpha$.
As long as $r^{1+\alpha}\ge S_Q/n$, use visited cells at
$nw\asymp S_Q/b$ and end length $A_b=C_f h^{5/2}/\sqrt b$.
In the intersections with the shell the variation bound in §3 is
$O_f(b(S_Q/b)/n)$ and there are still boundedly many portions. The lower
slope bound gives the required split. The proof of (5) uses
$R_0=2+h+1/b$ throughout, since the block length is at most $C_f R_0^6$.
In particular the sum of enlarged window lengths remains bounded.
The normalized cost of this shell is at most
$$
 C_f\log(2+h+1/b)\left(\sqrt b\,Q/h^{3/2}+b^{1/4}h^{-1/4}\right).
$$
These sum geometrically with a linear factor in the shell index, costing
at most the bound in §5 up to constants depending on the piece.

The remaining central interval has length $O_f((S_Q/n)^{1/(1+\alpha)})$
in $x$, so its total variation is $O_f(S_Q/n)$. Only boundedly many runs
of this class occur there, by (2) and summation over consecutive complete
bins (the sum of the true mean differences telescopes). Across a split
the true contrast in absolute value is at least
$c_f((l+r)/n)^{1+\alpha}$, by integrating the power lower bound between
the outer quarters of the two sides. Use
$A_*=C_f(n^\alpha h^5)^{1/(2+\alpha)}$. The end and deep tests now cost
$O_f((1+\sqrt{A_*}/Q)\log(2n))$ in expectation directly, since the
entire grid has at most $n^2+1$ points. The same estimate follows after
conditioning by multiplying tail probabilities by $O(\sqrt n)$ before
integration. After the sum over $Q$ and division by $J$ the cost is
$$
 O_f\left(\frac{\log^2(2n)}{J}+
 \log(2n)\frac{h(n^\alpha h^5)^{1/(4+2\alpha)}}
 {n^{2/3}\max(1,h^5/n)}\right)=o(1).
$$
Indeed the fraction is largest at $h=n^{1/5}$, where it is
$n^{1/30-1/(2(2+\alpha))}$. This proves the extension.

## What remains

For the linear oracle the proof bounds $m^+$ in mean and in probability
on the full intermediate range, and shows that subdivisions within a
given fit cost $o_P(J)$. [A separate argument](grid-ratio-upper.md)
bounds the visible count difference by $o_P(J)$ on approach to the quadratic
scale from below. The difference on the whole middle range remains open. The rational step
separation condition is sufficient and much stronger than necessary.
We have not treated general positive tame densities with flat pieces,
infinitely flat critical points, zeros of the density, or arbitrary positive
Sobolev densities in this extension.

[Exact checks](../sim/transition/subdivision_check.py) enumerate every cell
count vector for $2\le n,G\le8$, verify collapse and the one-sided exclusion
on all the ramp optima, compare small Poisson bridge likelihoods and check
the power calculation. These finite checks do not establish the bounds
as $n$ grows.
