# Spline projection on the whole line with an expanding core

**Paper proof.** The same compression idea as in the [unit-interval rule](linear-time-sharp.md)
works without knowing the support or assuming any moments. It is important to score
the pilot only where it guides a decision. A pilot set to zero beyond the core
can have a large global bias for a heavy-tailed density.

[Core.lean](../lean/LinearStudy/Core.lean) treats the deterministic selection
inequality, the grid size and the rounding observation. The whole-line pilot
bound and the connection to the histogram below are mathematical arguments.
The [existing Lean oracle result](../lean/LineRisk.lean) supplies the unrestricted
constant. See also the [paper's grid argument](../note/histograms.tex)
and the [previous whole-line construction](whole-line-pilot.md).

## Statement and rule

Fix any probability density $f\in H^1(\mathbb R)$ and use the continuous
representative. Let $X_1,\ldots,X_n$ be iid from $f$. For $n\ge2$ put

$$
 R=\lceil 2 n^{1/12}\rceil,\quad k=\lceil 4 n^{5/12}\rceil,\quad
 D=[-R,R),\quad G=2Rk,\quad h=n^{-1/3},\quad
 M=2^{\lfloor\log_2(n^{1/3})\rfloor}.
$$

1. Fit continuous piecewise linear splines to the empirical measure **on $D$**,
   with $j$ intervals per unit, $j=1,2,4,\ldots,M$. The wider version continues
   to $4M$. Choose the smallest minimizer of the integrated least-squares
   leave-one-out score. Both denominators use the full sample sizes $n$ and
   $n-1$, including observations outside $D$.
2. Minimize squared distance to the selected spline over all empirical histograms
   on $D$ obtained by merging adjacent cells of length $1/k$. Break ties by the
   earliest predecessor. No knot is required inside $D$.
3. Append fixed cells of width $h$ extending in both directions from the core.
   Every cell uses its count divided by $n$ and by its width. Zero-height
   exterior cells are implicit. The origin and physical unit here are fixed.

If $L$ is the integrated squared error over the **entire line** and $L_*$ the
infimum for unrestricted real knots on that sample, either version has

$$
 n^{2/3}\mathbb E L\ \longrightarrow\
 C\int_{\mathbb R}(f|f'|)^{2/3},\qquad
 n^{2/3}\mathbb E(L-L_*)\ \longrightarrow\ 0 .
$$

The claims are pointwise in $f$. In the exact arithmetic table model the
sample pass and core optimization take deterministic $O(n)$ work. Storing one
count contribution per exterior observation takes linear work too. Combining
duplicate unbounded tail indices into a sparse dictionary costs expected
linear work with constant expected time hashing. Sorted exterior output and
bit complexity are separate questions.

## Pilot accuracy localized to the core

Write $f_D=1_D f$ and use the $L^2(D)$ projection $P_j$ onto the spline space.
Extend functions and projection kernels by zero outside $D$. Define

$$
 a_j=P_j f_D,\quad q_j=n^{-1}\sum_i K_j(\cdot,X_i),\quad
 B_j=\|a_j-f_D\|_2^2,\quad L_j=\|q_j-f_D\|_2^2 .
$$

Orthogonality gives $L_j=B_j+\|q_j-a_j\|_2^2$ for **each sample**.
For any spline $v$ and any interval of length $1/j$ with endpoint values
$u,w$, its squared integral there is $(u^2+uw+w^2)/(3j)$, at least
$\max(u^2,w^2)/(4j)$. Hence $K_j(x,x)\le4j$ by the norm of the evaluation
functional. In particular

$$
 \mathbb E L_j\le B_j+4j/n.
$$

There is no factor of $R$ multiplying this variance. For the bias, on each
interval the derivative of the nodal interpolant is the cell average of $f'$.
Integrating the derivative of the residual from the left endpoint gives

$$
 B_j\le j^{-2}\|f'-A_j f'\|_{L^2(\mathbb R)}^2=o(j^{-2}),
$$

where $A_j$ is averaging on the infinite $1/j$ lattice. The lattice aligns
with both ends of $D$. Convergence follows by density of continuous compactly
supported functions and the contraction property of cell averaging. This
uses no regularity of the zero extension across the moving endpoints.

For a fixed dyadic divisor $b$, eventually $j=M/b$ is available. Thus the
limsup of $n^{2/3}\min_j\mathbb E L_j$ is at most $4/b$. Let $b$ grow.

## Why cross-validation retains this rate

Write $P$ for the sampling law, $P_n$ for the empirical measure and
$F=\|f\|_\infty<\infty$. With ordered distinct-index pairs, define
$W_j$ as the average of

$$
 K_j(x,y)-a_j(x)-a_j(y)+P a_j .
$$

It is degenerate in either argument. Expansion of
$\mathrm{CV}_j=\|q_j\|_2^2-2\sum_{i\ne r}K_j(X_i,X_r)/(n(n-1))$ gives

$$
 \mathrm{CV}_j+\|f_D\|_2^2+2(P_n-P)f_D
 =L_j-2(A_j^*+W_j),\qquad A_j^*=(P_n-P)(a_j-f_D).
$$

The added terms are common across all levels. We have
$\mathbb E(A_j^*)^2\le FB_j/n$. Centering in each argument contracts the
$L^2(P\otimes P)$ norm. Since $\int K_j(x,y)^2\,dy=K_j(x,x)$, the
degenerate variance is at most $8Fj/[n(n-1)]$. Here only equal or reversed
index pairs survive in the second moment.

Let $s$ minimize CV and let $t$ be any fixed candidate. Put
$U=\sum_j(A_j^*)^2/(B_j+1/n)$ and $V=(\sum_j W_j^2)^{1/2}$.
Then $|A_j^*|\le(L_j+1/n)/4+U$ and $|W_j|\le V$ simultaneously.
Comparing the two scores and rearranging gives

$$
 L_s\le 3L_t+2/n+8U+8V .
$$

Thus $\mathbb E U\le F\,\#\{j\}/n=O_f(\log(n)/n)$ and
$\mathbb E V\le(8F\sum j/[n(n-1)])^{1/2}=O_f(n^{-5/6})$.
The sum is geometric, even for the wider menu. Consequently
$\mathbb E L_s=o(n^{-2/3})$.

## From the pilot to the histogram

Let $L_G^*$ use the same grid and the same fixed tails but fit to $f$ itself.
The expanding-grid oracle argument applies here. On any fixed integer window
the mesh is $o(n^{-1/3})$ and the integer endpoints are available. The
admissible partitions include ones with all integer boundaries forced.
Beyond the window, group grid cells in each remaining unit interval into
$\lceil n^{1/3}\rceil$ groups of as equal sizes as possible. Eventually their
widths and those of the fixed exterior cells are in $[h/2,2h]$. For each bin
of width $w$ the expected loss is bounded by $w^2\int_{\rm bin}|f'|^2$ plus
its probability divided by $nw$. After scaling, this leaves at most
$\int_{|x|\ge A}(4|f'|^2+2f)$ beyond the fixed window $[-A,A)$.
Let $A$ grow and use the unrestricted oracle lower bound.

All competitors agree in the tails. Equivalently, for the comparison alone
extend the pilot by the true density outside $D$. Its error is exactly $L_s$
and the selected partition is still optimal against that target. Hence

$$
 \sqrt{L_*}\le\sqrt L\le\sqrt{L_G^*}+2\sqrt{L_s}.
$$

Taking $L^2$ norms over the samples proves both limits. Finite comparisons
with deterministic ties are measurable, and the nonnegative exterior loss
is a countable sum of measurable terms.

## Computation

In one pass accumulate the three entries of the symmetric empirical matrix
of the two active hats on each finest spline cell. Parent hats are affine
combinations of the child hats. Changing basis on each child and adding
therefore gives the exact parent summary. Row sums give the right hand side
for the spline solve. The inverse diagonal and first off-diagonal give the
leave-one-out correction by contraction with the empirical matrices.

In units of $1/(6j)$ the Gram matrix is tridiagonal with boundary diagonal
2, interior diagonal 4 and off-diagonal 1. With $p_i$ the reciprocal pivots,
the inverse of the unscaled matrix has diagonal $d_m=p_m$,
$d_i=p_i+p_i^2d_{i+1}$ and neighboring entries $-p_i d_{i+1}$ by triangular
factorization. This takes linear work per level in its number of nodes,
$O(RM)$ total. Integrate the winning spline exactly at the $G+1$ candidate
knots, including a partial cell when needed.

Finally $G^2\le900n$ by the ceilings. Three indexed prefix differences suffice
for each of $G(G+1)/2$ candidate bins, so pruning is optional. The
[benchmark code](../sim/linear_time/spline.R) uses the existing R grid builder
and C++ shortest path, including its early exit. The arithmetic count assumes
direct cell indexing. It is not a claim about the run time of R's
`findInterval`, floating-point tails, or the reference scripts.
