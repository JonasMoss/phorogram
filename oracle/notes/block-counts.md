# Attaining the risk constant with half-block counts

**Status.** [Independently checked by a second AI agent](../reviews/block-counts-referee.md), including the clarifications below. Known support $[0,1]$.
The rule uses a signed count contrast and a dynamic program. Its criterion
is equivalent to fitting a discontinuous blockwise affine target with
arbitrary intercepts. Thus it avoids a separately fitted KDE or continuous
linear spline, but still uses local linear information.

**Claim.** For each fixed density $f\in H^1[0,1]$, the same rule gives
$$
 n^{2/3}\mathbb E\|H_n-f\|_2^2\to
 C\int_0^1(f|f'|)^{2/3},
$$
with the Brownian constant of [the paper](../note/histograms.tex).
This includes the additive zero limit for the uniform law. No assertion
about exact oracle bin counts or uniformity on a Sobolev ball is intended.

## Construction

Given iid observations from $f$, for large $n$ hold out the last $v=\lceil n^{5/6}\rceil$ points and train on
$m=n-v$. Use $G$ equal elementary cells with $G$ rounded up from
$m^{1/3}\log m$ to a multiple of 16. For each dyadic $T=1,2,4,\ldots$
up to $m^{1/3}$ take $k=\lceil m^{1/3}/T\rceil$ equal blocks and snap
their endpoints to the nearest even grid index. Use the one-bin rule
for small samples where this is infeasible.

On a block $B$ of width $w$ and midpoint $z$, let
$$
 s_B=4(N_R-N_L)/(mw^2)
$$
using the training counts in its right and left halves. Find the minimum
cost partition between the two block endpoints by shortest path with
edge costs
$$
 c(I)=p_I^2/|I|-2s_B p_I(\operatorname{mid}(I)-z),
 \qquad p_I=N_I/m .
$$
Include empty bins. Concatenate the blocks. Select the training histogram
$H$ minimizing $\|H\|_2^2-2P_v H$ on the independent validation sample.
Break ties deterministically. **Keep its edges and recount all $n$ points.**
Every candidate, including any extras, uses a partition chosen measurably
from the training data by merging adjacent elementary cells, with height
$N_I/(m|I|)$ on each resulting bin. Use left-closed, right-open bins
and include 1 in the final bin. The total candidate count must have a
deterministic $O(\log n)$ bound.

## 1. Comparison for each fixed T

For any intercept $a_B$, expansion gives the edge criterion up to a
partition-independent constant for target $g=a_B+s_B(x-z)$ on $B$.
Indeed the intercept term sums to $-2a_BP_m(B)$. In the analysis take
$a_B$ to be the unknown block average of $f$.

Write $Qf=\mathbb E g$. On each block $Q$ reproduces affine functions.
It is the orthogonal projection onto constants plus a slope term of
operator norm $4/\sqrt{12}$ by Cauchy--Schwarz. Thus for $d_B$ the block
average of $f'$, subtracting an affine function with slope $d_B$ and
using Poincare gives
$$
 \|Qf-f\|_2^2\lesssim (\max_B w)^2\sum_B\int_B |f'-d_B|^2
 =o_T(m^{-2/3}).
$$
The last step uses $L^2$ convergence of local averages for fixed $T$.
There is no prescribed rate of convergence. Each signed count is a sum
of independent variables in $\{-1,0,1\}$ with second moment $P(B)$ per draw.
Consequently
$$
 \mathbb E\|g-Qf\|_2^2
 \le \frac4{3m}\sum_B P(B)/w
 \le (4/(3T)+o_T(1))m^{-2/3}.
$$
Let $L_{m,T}$ be the minimum training histogram loss against $f$ on this
grid with these mandatory boundaries. Triangle inequality twice gives
$\|H_T-f\|_2\le\sqrt{L_{m,T}}+2\|g-f\|_2$ samplewise.

The pinned block argument in the paper, sections headed *Local limit*
through *Summing the blocks*, applies directly on this one unit interval.
The rescaled mesh tends to zero, snapped widths times $m^{1/3}$ tend
uniformly to $T$, and there are no exterior cells. We use the local proof
directly on $[0,1]$. Extending $f$ by zero could introduce endpoint jumps
and is unnecessary. Specifically,
$$
 m^{2/3}\mathbb E L_{m,T}\to J_T
 =\int_0^1 A_{|f'(x)|,f(x)}(T)/T\,dx,
 \qquad J_T\to C\int_0^1(f|f'|)^{2/3}.
$$
Here $A_{a,b}$ is the expected pinned Brownian optimum with cubic
coefficient $a^2/12$ and increment coefficient $b$. The free block
lower bound in the same argument applies to arbitrary partitions.
Minkowski now bounds the limsup of the scaled root mean squared loss of
$H_T$ by $\sqrt{J_T}+4/\sqrt{3T}$.

## 2. Width selection without a smoothness rate

Condition on training. Write $D_j=\|H_j-f\|_2$ for the candidate errors
and $Z=\max_j |(P_v-P)(H_j-f)|/D_j$, taking zero for zero denominators.
Bound the maximum squared by the sum of squares. For $K$ candidates,
$$
 \mathbb E[Z^2\mid\text{training}]\le K\|f\|_\infty/v=o(n^{-2/3}).
$$
Compact $H^1$ implies boundedness. The validation winner satisfies
$D_*^2-D_j^2\le 2Z(D_*+D_j)$, hence $D_*\le D_j+2Z$ for every $j$.
Take root mean squares and compare with each fixed dyadic $T$ in turn.
Only after taking the limsup in $n$ send $T$ to infinity. This avoids
a density-dependent diagonal choice of widths.

## 3. Reusing the validation points

For any selected partition let $V$ use the validation frequencies alone,
and let $\Pi$ average over its bins. Then
$$
 H_n-f=(1-v/n)(H_*-f)+(v/n)(V-\Pi f)+(v/n)(\Pi f-f).
$$
Orthogonal projection gives $\|\Pi f-f\|_2\le D_*$. Moreover
$V-\Pi f$ is the projection of the elementary validation histogram minus
the elementary population histogram. This bounds its norm simultaneously
for all selections, even though the validation points determined the winner.
The expected squared elementary noise is at most $G/v$. Thus
$$
 (\mathbb E\|H_n-f\|_2^2)^{1/2}
 \le (\mathbb E D_*^2)^{1/2}+\sqrt{vG}/n,
 \qquad vG/n^2=o(n^{-2/3}).
$$
Since $m/n\to1$, this proves the upper bound. The unrestricted oracle
lower bound gives equality.

## Knot placement experiment

[Code](../sim/block_counts.cpp) and [paired summary](../sim/block_summary.csv).
From the oracle directory run

~~~sh
g++ -std=c++17 -O3 sim/block_counts.cpp -o /tmp/block_counts
/tmp/block_counts 500 > /tmp/block-runs.csv
python3 sim/block_summary.py < /tmp/block-runs.csv
~~~

The optional family redistributes the same $k$ blocks by quantiles of an
estimated Brownian inverse length $(f'^2/f)^{1/3}$. In each of eight
fixed equal regions the weight is proportional to
$((N_R-N_L)^2/(N_R+N_L+1))^{1/3}$ using that region's halves. Snap and
enforce at least two grid cells per block. This is a heuristic. The proof
does not require consistency of these weights. A zero weight is allowed.

Each row below uses 500 independent replicates and divides mean loss by
the full-sample grid oracle mean. Equal and warped each validate their
own widths. Selected validates over both. Pinned uses the true density to
optimize inside the selected boundaries after recounting, so its gap from
one isolates the boundary restriction on this grid.

| $f$ | $n$ | Pinned | Equal | Warped | Selected |
|---|---:|---:|---:|---:|---:|
| $1/2+x$ | 512 | 1.94 | 4.36 | 4.52 | 4.78 |
| $1/2+x$ | 262144 | 1.33 | 2.26 | 2.09 | 2.35 |
| $8x^7$ | 512 | 1.08 | 1.70 | 1.87 | 1.83 |
| $8x^7$ | 262144 | 1.11 | 1.48 | 1.52 | 1.56 |

At the largest size the paired differences in $n^{2/3}$ times loss
(warped minus equal, with Monte Carlo standard errors) are $-0.047$
(SE $0.017$) and $+0.109$ (SE $0.073$), respectively. No consistent
advantage emerged. The selected fit can lose to both families in mean
because validation is noisy. These ratios measure finite-grid performance,
not convergence to the continuum constant. The candidate list at these
sizes stops at two blocks, so the linear case cannot exploit one globally
correct slope. The CSV codes the linear law as 0 and the power law as 1.
