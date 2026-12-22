# Phorograms relative to a beta weight

The [endpoint learning argument](learning-endpoint-powers.md) gives
a sufficient pilot for unknown powers when the ratio has positive
endpoint values and the grid is deterministic.

[Additive endpoint terms](endpoint-powers.md) · [Spline knot allocation](spline-knots.md)

## 1. Which model?

Write $w(x)=x^a(1-x)^b/B(a+1,b+1)$ with fixed $a,b>-1/2$,
so $w\,dx$ is a probability measure and $w\in L^2(dx)$.
A **weighted phorogram** here is $w v$ with $v\in V$, where $V$
is an ordinary phorogram space containing constants. The ratio
$g=f/w$ is the density relative to $w\,dx$. Multiplication acts on
every translate as well as the initial functions. The enlarged
additive model instead keeps the ordinary translates and adds a few
edge functions to the initial space.

* If every part of the target shares the same edge behavior, try $wV$.
  A beta density with matching exponents has ratio one, so the model
  with $V=\operatorname{span}\{1\}$ already fits it exactly.
* If the target is a regular background plus an independent singular
  component, try the additive model. For $f=0.3x^{-0.4}+x$ and
  $w=0.6x^{-0.4}$ the ratio is $1/2+(5/3)x^{1.4}$. It has a cusp in
  the derivative. A linear polynomial plus one pole fits the density
  exactly, whereas a polynomial ratio does not.
* The models can overlap. For example, $x^{-\alpha}A(x)$ with $A\in C^s$
  and $0<\alpha<1/2$ also admits an additive expansion with $s$ edge
  powers and an $H^s$ remainder. Their leading constants need not match.
* In the multiplicative model a regular null space $\mathcal N$ becomes
  $w\mathcal N$. The corresponding differential expression in the
  interior is $f\mapsto w\mathcal L(f/w)$, with the indicated kernel.
  For fixed $w$ the model is linear before imposing density constraints.

## 2. Fit in the reference measure

Estimate the ratio by
$$
 \widetilde g=\arg\min_{v\in V}
  \left\{\int v^2 w\,dx-2P_n v\right\},
 \qquad \widetilde f=w\widetilde g.
$$
The population minimizer projects $g$ in $L^2(w\,dx)$.
Equivalently the population loss for a candidate density $p=w v$
is $\int (p-f)^2/w$. We evaluate the resulting estimator under
ordinary integrated squared error in $dx$. For a bounded basis vector
$\phi$ solve $(\int w\phi\phi^\top)\widehat c=P_n\phi$. The matrix is
positive definite for linearly independent functions. This uses bounded
sample averages and has finite physical MISE for any fixed grid and
$f\in L^2$. Fitting $wv$ directly by ordinary empirical least squares
would instead use $P_n(w\phi)$ and can fail at the one-third threshold
in the [additive note](endpoint-powers.md).

Testing the normal equations against one gives $\int\widetilde f=1$.
For splines one can use the usual projection in physical $L^2(dx)$
onto densities to enforce positivity. The projection can change the
form of the fit. For histogram cells $I$ the estimator is already a
density,
$$
 \widetilde f(x)=\frac{N_I}{n}\frac{w(x)}{\int_I w},\qquad x\in I.
$$
In the coordinate $y=\int_0^x w(t)\,dt$ this is an ordinary histogram
on the transformed grid mapped back by the Jacobian. For a general
spline this change of coordinate would also transform the basis.

## 3. Fixed-design result for the four working families

**Proposition.** Take a fixed beta weight as above. Assume $f=wg$
is a density with $g\in C^s[0,1]$. Use degree-$(s-1)$ splines in
$y=u(x)$, $s\in\{1,2,3\}$, with simple interior knots and maximal
continuity, where $u=x$ or $u=(1-e^{-x})/(1-e^{-1})$. This includes
the ordinary histogram, linear, exponential linear and quadratic spaces.
Let $\mathcal Lg=(u')^s (g\circ u^{-1})^{(s)}\circ u$ and take the
usual $C_s=1/12,1/720,1/30240$, respectively for orders 1, 2, 3.

For deterministic equal-$q$-mass cells in $x$ with continuous
strictly positive $q$, $r=n^{1/(2s+1)}$ and
$m=\max(1,\operatorname{round}(r\int q))$, the raw fit satisfies
$$
 r^{2s}\mathbb E\|\widetilde f-f\|_2^2
 \longrightarrow\int_0^1
 \left\{C_s w^2|\mathcal Lg|^2 q^{-2s}+f q\right\}\,dx .
$$
Thus the formal minimizing intensity is
$$
 q_*=\left(\frac{2sC_s w^2|\mathcal Lg|^2}{f}\right)^{1/(2s+1)} .
$$
The limiting value is an infimum over fixed continuous positive designs
by the same clipping argument as for [unweighted designs](phorogram-null-spaces.md).
This is a written argument for fixed weights and grids. It makes no
claim about learning the exponents, general generators, or degenerating
meshes.

### Proof

Put $h=1/r$. In either coordinate the cell widths are comparable to
$h$, adjacent width ratios tend uniformly to one, and
$r\Delta y_i=u'(x_i)/q(x_i)+o(1)$ uniformly at left edges $x_i$.
Use the nonnegative partition of unity basis $\phi$ of open B-splines
in $y$. For order one these are indicators, for order two the usual
hats. For order three the three active pieces on a span of width $d$
in local coordinate $z\in[0,1]$ are $l(1-z)^2,1-l(1-z)^2-k z^2,k z^2$,
where $l=d/(d+d_-)$ and $k=d/(d+d_+)$ use the adjacent widths,
with missing widths zero. These formulas give locally linearly
independent polynomials with uniformly bounded coefficients and
uniformly bounded inverse changes of basis on quasi-uniform grids.

**Weighted Gram bounds.** Choose for index $i$ the physical midpoint
$\xi_i$ of its first active cell, and write $W_i=w(\xi_i)$,
$D_{ii}=\sqrt{hW_i}$. For
$$
 A=\int w\phi\phi^\top,\quad B=\int w^2\phi\phi^\top,\quad
 C=\int wg\phi\phi^\top
$$
write bars for normalization by $D^{-1}$ on both sides.
The eigenvalues of $\bar A$ lie between fixed positive constants.
Indeed, on each cell of midpoint $\xi$, $w$ is comparable to $w(\xi)$
on the middle half, and $\int_I w^j\le C' h w(\xi)^j$ for $j=1,2$.
The latter follows by direct integration on the end cells and bounded
ratios on the others. The polynomial norm on the middle half controls
all local coefficients by the displayed bases and quasi-uniformity.
Summing these lower and upper bounds proves the assertion. All three
matrices have bounded bandwidth. Entries of $\bar C$ are bounded and
entries of row $i$ of $\bar B$ are $O(W_i)$.

The inverse $H=\bar A^{-1}$ satisfies $|H_{ij}|\le K\theta^{|i-j|}$
for some $\theta<1$. Expand the inverse by a geometric series in
$I-\bar A/M$ for $M$ larger than the upper eigenvalue bound. The
operator norms decay geometrically and the first powers cannot reach
a distant entry by bandedness. Moreover $W_j/W_i\le
K(1+|i-j|)^{|a|+|b|}$ by the distances of the midpoints to either end.
Consequently, for the population projection $P_w$ onto the splines,
$$
 \|P_w v\|_\infty\le K'\|v\|_\infty.
$$
Indeed its coefficient $i$ is bounded by a constant times
$\sum_j |H_{ij}|\sqrt{W_j/W_i}\|v\|_\infty$.
If the local moments $\int w v\phi_j/(hW_j)$ are uniformly bounded
and tend uniformly to zero on every compact interior interval, the
same summation shows $P_wv$ tends uniformly to zero on each such
interval.

**Bias.** Write $G=g\circ u^{-1}$ in this proof only. On each span
$[y_i,y_i+d_i]$ put
$$
 e(y)=G^{(s)}(y_i)d_i^s B_s((y-y_i)/d_i)/s!,
$$
where $B_s$ denotes the Bernoulli polynomial. There exists a spline
$S$ with $G-S=e+o(h^s)$ uniformly on cell interiors. Here are the
details. Replace $G$ on each cell by its Taylor polynomial through
degree $s$ at the left edge and subtract $e$. The result has degree
at most $s-1$. Taylor's theorem, continuity of $G^{(s)}$, the neighboring
width ratios and $B_j(0)=B_j(1)$ for $j\ge2$ show that the jumps in
derivative order $l\le s-2$ are uniformly $o(h^{s-l})$. Repair them
on the next $s-1$ spans with linear combinations of
$((y_{i+j}-y)/h)_+^{s-1}$ restricted to $y\ge y_i$ for
$j=1,\ldots,s-1$. The scaled trace matrices are uniformly invertible
by the Vandermonde determinant. Near the right end use fictitious
equal spans and restrict back. These repairs have bounded overlap,
sup norm $o(h^s)$ and create no new jumps elsewhere. No repair is
needed for histograms.

For $v=e\circ u/h^s$ the local moments in the preceding paragraph
vanish asymptotically in the interior. In the at most $s$ cells of
one interior basis function freeze $w$, $dx/dy$, the widths and
$G^{(s)}$ at common values, at a uniform $o(1)$ cost in the scaled
integral. The local polynomial pieces of this basis function over
successive equal cells, placed on the same unit interval, sum to
one by the explicit formulas above. Thus its moment is proportional
to $\int_0^1 B_s=0$. The projection of $v$ is uniformly bounded
everywhere and tends to zero locally in the interior. Since
$w^2\in L^1$, dominated convergence makes this projection negligible
in $L^2(w^2 dx)$. Using the spline $S$ and the uniform projection bound
now gives the bias limit by integrating $e^2$ cell by cell on compact
interior intervals, then shrinking the omitted endpoint strips.
The endpoint contribution is bounded by a constant times their
$w^2$ integral.

**Variance.** The integrated sampling variance multiplied by $n$ equals
$$
 \operatorname{tr}(\bar B H\bar C H)-\|wP_wg\|_2^2.
$$
The second term is bounded. The $i$th diagonal entry of the product
is $O(W_i)$ by the matrix bounds. Uniformly for $\xi_i$ in a compact
interior interval this entry is $W_i g(\xi_i)+o(1)$. To see this,
truncate both inverse factors at a fixed index distance $L$, at a cost
$O(W_i\theta^L)$ by summing the geometric tails. For fixed $L$ replace
the local $\bar B$ entries by $W_i\bar A$ and the local $\bar C$
entries by $g(\xi_i)\bar A$ using continuity. Restoring the inverse
tails and using $\bar A H=I$ proves the assertion as $L\to\infty$.
The sum of $h W_i$ near the edges is bounded by a constant times the
integral of $w$ on slightly enlarged edge strips. There is one basis
index per cell apart from a bounded number of extra end indices.
Consequently the scaled trace converges to $\int f q$ by Riemann
summation on the interior followed by shrinking the strips.
Since $r^{2s}/n=1/r$, this proves the proposition.

## 4. Where the weight matters

The weighted fit is especially simple for known edges, but an incorrect
power changes the ratio's regularity. This can affect the rate even
when the ratio has ordinary Sobolev regularity. Take $w\propto x^{-0.4}$
and $g\propto 1+x^{0.6}$ normalized so $wg$ is a density. Here
$g\in H^1$. Even the best weighted histogram on a first interval
$[0,h]$ has squared error there proportional to
$$
 \inf_c\int_0^h x^{-0.8}(x^{0.6}-c)^2\,dx
 = h^{1.4}\inf_c\int_0^1 z^{-0.8}(z^{0.6}-c)^2\,dz .
$$
The final infimum is strictly positive. Thus ordinary $H^1$ smoothness
of the ratio alone does not give the $h^2$ squared bias bound for
regular grids under physical loss. A weighted smoothness theory or
graded grids would require additional analysis.

For a correctly specified pole $w\asymp x^{-\alpha}$ with $g$ and
$|\mathcal Lg|$ tending to positive finite values, the weighted
prescription grows as $x^{-\alpha/(2s+1)}$. The additive prescription
decays as $x^{\alpha/(2s+1)}$ when its *additive* residual operator
has a finite nonzero limit. There is no contradiction. Moving knots
approximates a ratio in one model and a remainder in the other.
