# Referee 007 on full-sample selection and the size of the achieving class

**Accept the mathematical claim** in [full-sample-counts.md](../notes/full-sample-counts.md)
(SHA-256 `dfe20cfae224ea090315a890248db907bb1f2131b95503b4df56b055e4d069e3`).
I checked the [oracle proof](../note/histograms.tex)
(`12e2748c2d94e0c6be83b4bc95383e9616a0e1d145660557a7e863ab586113ff`)
and [spline code](../../splines/sim/methods.R) algebraically. I did not rerun simulations.
Below I also prove an extension concerning distinct empirical histograms
and selection among them. It uses no additional regularity or tail moments.

## Audit

* Take i.i.d. observations, $n\ge2$, fixed deterministic lists and measurable kernels.
  The held-out term divided by two is exactly the ordered distinct-pair
  average, since deletion leaves the grid fixed. Its two first-order terms
  are $(P_n-P)a$ and $(P_n-P)b$. Subtracting $Pg=P_n b$ cancels the
  latter and the mean, leaving the stated sign and orientation. This check
  is essential for half-counts. Double centering is the product of two
  commuting orthogonal centering projections under $P\otimes P$. The only
  possible nonzero second-moment contributions are identical and reversed
  pairs, with reversed covariance bounded by the same second moment.
* The random pilot $g_j$ lies in the reproduced space. Thus
  $(Q_j-I)(f-g_j)=a_j-f$ holds samplewise in $L^2$. The empirical
  fluctuation being normalized is still for a deterministic function,
  so no evaluation at sample points of a random null set is involved.
  Put $u=(1+B)Z$. Before taking expectations one has
  $R_s\le R_j+2u(\sqrt{R_s}+\sqrt{R_j})+4W$.
  This gives exactly the coefficients $3,8,8$. The two remainders are
  $O_f(\log n/n)$ and $O_f(n^{-19/24}\sqrt{\log n})$.
* On a block the slope component has norm $\sqrt{D\,\overline{r^2}}$.
  The section factor $1+D r^2$ is at most $7/3$ for half-counts
  and at most $1+3(q-1)/(q+1)$ for least squares. The case $q=2$
  works in both. On the line the infinite orthogonal sum retains the
  bounds. The approximation witness belongs to $L^2$ by the Poincaré
  bound and contraction of cell averaging. The derivative averages on
  shrinking blocks converge strongly even on the line by approximation
  with continuous compactly supported functions. The extra squared
  error for averaging the line is $\sum_B |B|d_B^2/(12G^2)$.
  The little-oh bias may be arbitrarily slow. For each fixed $T$, the
  dyadic rounding increases the scaled bias bound by at most a fixed
  multiple of $T^2$, and the variance limsup after selection is at most
  $12/T$. The order of limits is sound.
* I checked the oracle dependency from the loss decomposition through
  the tail argument. In the Brownian boundary repair the cubic saving is
  valid even if there is no retained knot, and the summable maximal
  bound needs no independence from the random gap. On a fixed rescaled
  block, conditioning on the diverging binomial count gives the bridge
  independent in the limit of the count fluctuation. At zero density
  the sign maximal bound vanishes. Coupling right-continuous processes
  changes half-open prefix values by at most $n^{-1/3}$ a.s. Uniform
  process convergence alone would not control vanishing spans, but after
  the adjacent merges their number is bounded for fixed merge threshold.
  Dropping collapsed spans loses only nonnegative terms, and a newly free
  end is harmless. The one-bin fourth-moment bound suffices pointwise.
  For integration, the block averages of $|f'|^2$ converge in $L^1$ on
  each compact interval, giving uniform integrability. Snapping uses
  only $G n^{-1/3}\to\infty$. Integer unit endpoints are grid points.
  Beyond a fixed compact set the deterministic width bounds give the
  advertised integrable tail majorant. Using the unit interval directly
  requires no endpoint matching. Shortest paths have a finite core,
  common exterior and measurable tie choices. The final two triangle
  inequalities work without independence, including zero limiting risk.
* For the spline, completing the square in the opposite endpoint gives
  the $4k$ evaluation bound. Piecewise interpolation gives the derivative
  residual used in the approximation argument. With diagonal sum $d$,
  the score equals $(2d/n-(n+1)\|g\|_2^2)/(n-1)$, as in the R code.
  The dimensions in the stated runs require no augmentation since
  $2000^{1/3}<13$. In exact arithmetic the constant basis direction
  forces unit mass. Positive-part thresholding to mass one gives the
  closed convex projection by the variational inequality. This claim is
  about exact mathematical operations. A fixed numerical root tolerance
  alone would not justify an asymptotic statement about rounding errors.
  The spline also uses within-cell positions, unlike the two count rules.

## Extension 1. Arbitrary extra knots and local choices

Let $L(H)=\|H-f\|_2^2$, $S$ the minimum on the common empirical grid,
and $H_1,\ldots,H_d$ any measurable empirical paths on it using the
prescribed exterior. Keep $d$ fixed for now. For any $r$ distinct extra
core grid knots, cut every path there and recompute the empirical
heights. On each resulting **segment between cuts** take any one of
these refined paths, with arbitrary data-dependent choices. Denote the
whole finite family, allowing up to $r$ knots, by $\mathcal A_r$.
The following bound is simultaneous, so even the worst choice is covered.
For $n\ge2$ and a constant depending on the density and grid growth,
$$
 0\le \mathbb E\sup_{H\in\mathcal A_r}(L(H)-S)
 \le \sum_{j=1}^d \mathbb E(L(H_j)-S)
       + C_f d r\left(\frac{\log n}{n}
                  +\frac{G\log^2 n}{n^2}\right).
$$

Indeed let $D_n$ be the maximum of $(P_n(I)-P(I))^2/|I|$ over all
nonempty core grid intervals. There are $N=O(n)$ of them on either
domain since $MG=O(n^{1/2})$. With $x=\log(2N)+t$, Bernstein's
inequality and a union bound give, with probability at least $1-e^{-t}$,
$$
 D_n\le 4\|f\|_\infty x/n+2G x^2/n^2.
$$
Here $P(I)\le\|f\|_\infty |I|$ and $|I|\ge1/G$. Integrate the tail.
Each cut lowers or preserves the within-bin approximation cost and
adds at most $2D_n$ in noise by the loss identity, even on a path
already selected using these observations.

For each fixed set of cuts let $m_i$ be the least feasible loss on
segment $i$. Their sum, with the common exterior added once, is at
least $S$ and at most the loss of any refined path. Every segment's
excess over $m_i$ is nonnegative. Any splice's excess over this
constrained minimum is at most the sum of all refined paths' excesses
over it. Subtracting $S$ now bounds the splice excess by
$\sum_j(L(H_j)-S)+2drD_n$, uniformly in cuts and choices. This proves
the claim.

Consequently if all starting paths are sharp in expected risk,
**every measurable selector** remains sharp for
$r=o(n^{1/3}/\log n)$. For growing $d$ use the displayed bound directly
if the sum of initial expected excesses and the editing term are both
$o(n^{-2/3})$. A single starting path suffices. One may, for instance,
minimize the number of occupied bins in the family or optimize a
different observable score with deterministic ties. The bound concerns
risk only. It does not predict the selected count or give a logarithmic
rate for the starting path's convergence to the Brownian constant.

## Extension 2. Counting distinct functions

For any one sharp starting path and $G\asymp n^{5/12}$, there exists
$c_f>0$ such that with probability tending to one the family of its
refinements with up to $r$ extra knots contains at least
$$
 \binom{\lfloor c_f G\rfloor}{\lfloor r/3\rfloor}
$$
distinct functions modulo equality a.e., for $0\le r\le c_fG$.
This lower bound counts neither redundant knots nor changes on empty
regions. The selector needs no knowledge of $c_f$ or the interval used
in the proof.

Choose a fixed compact interval of positive length in the interior
where $f\ge b>0$, possible by continuity and unit mass. It eventually
lies in the core. There are $m\asymp_f G$ whole fine cells in it.
For cell $I$ let $N_I$ be its count and $p_I=P(I)$. Binomial maximal
atom bounds (Stirling at a mode) give uniformly
$$
 \Pr\{|N_I-np_I|\le\epsilon\sqrt{n/G}\}
 \le C_f(\epsilon+\sqrt{G/n}).
$$
A cell that forms a bin by itself outside this event incurs at least
$\epsilon^2/n$ loss. Hence the expected fraction of one-cell bins
among these $m$ cells, including the small-residual ones, is bounded by
$$
 C_f(\epsilon+\sqrt{G/n})+\frac{n\mathbb E L(H_1)}{m\epsilon^2}.
$$
This tends to zero by first fixing $\epsilon$ and then decreasing it.
Thus only $o_P(m)$ cells are one-cell bins. Pair consecutive cells
disjointly **inside** each starting bin intersected with the interval of
whole cells. At most two truncated bins can leave an extra singleton.
Since $\lfloor u/2\rfloor\ge u/3$ for $u\ge2$, this supplies at least
$(m-o_P(m))/3$ pairs.

Among all adjacent cell pairs in the interval only $o_P(m)$ have equal
counts. Indeed conditional on their total the left count is binomial
with success probability bounded away from zero and one. The total
exceeds $bn/G$ except with probability $\exp(-c_f' n/G)$ by Chernoff,
so the equality probability is $O_f(\sqrt{G/n})$. Markov's inequality
over **all** adjacent pairs avoids any conditioning on the chosen path.
A union bound on empty cells gives simultaneous occupancy with high
probability.

Retain $\lfloor c_fG\rfloor$ disjoint unequal-count pairs inside
starting bins. Select any $\lfloor r/3\rfloor$ of them and insert both
outer endpoints and the midpoint of each, skipping existing knots.
Selected pairs now exhibit unequal heights. Every unselected pair
still has equal heights because no inserted knot lies in its interior.
This recovers the subset from the function given the retained pairs,
proving injectivity. For example with
$r=\lfloor n^{1/3}/(\log n\log\log n)\rfloor$ for large $n$ the log
cardinality is at least a constant times $n^{1/3}/\log\log n$ while
the simultaneous additional expected loss is $O_f(n^{-2/3}/\log\log n)$.
This is a cardinality result. It asserts no fixed metric separation
or second-order optimality of a particular selector.
