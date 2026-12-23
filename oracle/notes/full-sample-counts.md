# Full-sample selection for sharp histogram risk

[Checked by a separate AI referee](../reviews/full-sample-007.md) on both domains. See also the working notes on [large lists](large-pilot-class.md) and [selection](choosing-sharp-histograms.md).
The earlier [report](../reviews/block-counts-referee.md) concerns the split-sample rule only.

**Claim.** There is one rule for $[0,1]$ and one for $\mathbb R$, each using
only counts on a deterministic fine grid, such that for every fixed density
$f\in H^1$ on the respective domain,
$$
 n^{2/3}\mathbb E\|\widehat H-f\|_2^2\longrightarrow
 C\int (f|f'|)^{2/3}.
$$
No tail moments are needed on the line. The same conclusion holds for the
compact simple linear spline pilot with its dimension list extended below.
No claim about counts, uniformity over balls or a rate of convergence.
The resulting histograms use all empirical masses. The intermediate targets
are linear smoothers and may be signed.

## Count construction

Take $G$ a power of two with $G\ge 2$, $G/n^{1/3}\to\infty$ and
$G=O(n^{5/12})$, e.g. round $4n^{5/12}$ up to a power of two.
Partition the domain into cells of length $1/G$. For each dyadic
$k=1,2,\dots,G/2$ (powers of two only), use blocks of width $1/k$,
anchored at zero. Write $q=G/k$. On cell $i=0,\dots,q-1$ in its block,
put $z=(i+1/2)/q-1/2$ and $D=q^{-1}\sum_i z_i^2=(1-q^{-2})/12$.
Choose either $r=4\,\mathrm{sign}(z)$ or $r=z/D$. For each block let
$N$ be its count and $S$ the sum of $r$ over its observations. Set
$$
 g_k(x)=\frac{k}{n}(N+z(x)S).
$$
The first choice uses only the two half counts of each block to fit
the heights. The second uses the first moment of the fine cell counts.
In either case evaluate the validation criterion using all fine counts.
On $[0,1]$ optionally include the constant one. One may also combine the lists.

Choose the lowest score, ties by list order,
$$
 \mathrm{CV}_k=\|g_k\|_2^2-\frac2n\sum_i g_k^{(-i)}(X_i),
$$
where the deleted fit uses denominator $n-1$ and the same deterministic
resolution. Only the evaluation term uses deletion. With kernel
$K_k(x,y)=k[1+z(x)r(y)]$ on a common block and zero otherwise, the
second term being subtracted equals
$$
 \frac{2}{n-1}\left[\sum_i g_k(X_i)-\frac1n\sum_i K_k(X_i,X_i)\right].
$$
Thus no individual refits are needed. On the line only finitely many
blocks are occupied at any resolution.

Find the closest empirical histogram to the selected target by the
[paper's shortest path](../note/histograms.tex) on the fine grid.
Allow edges crossing any pilot blocks. On the line use the core
$[-M,M]$, $M=\lceil 2n^{1/12}\rceil$, with mandatory endpoints. Outside
group $\lfloor G n^{-1/3}\rfloor$ fine cells per fixed exterior bin
(at least one). Exterior bins have width in $[n^{-1/3}/2,n^{-1/3}]$
eventually. The paper's grid proof applies unchanged: snapped core mesh
is $o(n^{-1/3})$, and its exterior bound uses precisely this width range.
For the compact case use the same local argument directly on the unit
interval. In particular do not extend a nonzero endpoint by zero.

## A selection bound for possibly nonsymmetric projections

Use $P$ for the distribution of an observation, $P_n$ for its empirical
version. For each deterministic candidate $j$ write
$Q_j u(x)=\int K_j(x,y)u(y)\,dy$, $a_j=Q_j f$, $g_j=P_n K_j(x,\cdot)$.
Suppose $Q_j$ is a bounded projection onto a closed linear space $V_j$
with operator norm at most $B$ uniformly, $g_j\in V_j$, and
$\sup_y\int K_j(x,y)^2\,dx\le L_n$ for all $j$ (essential sup suffices).
Let $p_n$ be the deterministic list size, $F=\|f\|_\infty<\infty$ by
one-dimensional Sobolev embedding. Write $R_j=\|g_j-f\|_2^2$.

For a kernel $K$ let $U_n K$ average $K(X_i,X_l)$ over ordered distinct
indices. Center in both arguments, writing
$K^\circ(x,y)=K(x,y)-a(x)-b(y)+\mu$, with
$b(y)=\int K(x,y)dP(x)$ and $\mu=Pa$. Then
$$
 U_n K-Pg=(P_n-P)a+U_n K^\circ.
$$
Indeed $Pg=P_n b$, so the entire $b$ term cancels. This matters for
the half-count version, whose kernel is asymmetric. Consequently
$$
 \mathrm{CV}_j= R_j-\|f\|_2^2-2(P_n-P)f
  -2(P_n-P)(a_j-f)-2U_n K_j^\circ .
$$
The first random term is common to every candidate. For
$Z=\max_j |(P_n-P)(a_j-f)|/\|a_j-f\|_2$ (zero for zero denominator)
and $W=\max_j |U_n K_j^\circ|$,
$$
 \mathbb E Z^2\le p_n F/n,\qquad
 \mathbb E W\le \sqrt{2p_n F L_n/[n(n-1)]}.
$$
For the latter, centering is a contraction in $L^2(P\times P)$,
$\mathbb E K(X,Y)^2\le F L_n$ for independent $X,Y$, and only identical
or reversed ordered pairs survive in the second moment by degeneracy.
Bound maxima squared by sums of squares. No independence among fits is used.

Reproduction gives $a_j-f=(Q_j-I)(f-g_j)$, so the normalized linear
term costs at most $Z(1+B)\sqrt{R_j}$. For the CV winner $s$ and any
fixed comparator $j$, applying $2uv\le u^2/2+2v^2$ twice yields
$$
 \mathbb E R_s \le 3\mathbb E R_j+8(1+B)^2\mathbb E Z^2+8\mathbb E W.
$$
In particular if $p_n=O(\log n)$ and $L_n=O(n^{5/12})$, both
remainders are $o(n^{-2/3})$. A constant factor on the pilot risk is
harmless. The pilot need only have risk $o(n^{-2/3})$.

## Verification on the interval and the line

The discrete averages of $z,r$ vanish and that of $zr$ is one for
both choices (the mean of $|z|$ is $1/4$ since $q$ is even). Thus $Q$
reproduces the blockwise span of $1,z$. On each block with normalized
Lebesgue measure these output vectors are orthogonal, as are $1,r$.
Hence $B\le\max(1,\sqrt{16/12})$ for the half counts and $B=1$ for
least squares. Both have $\int K(x,y)^2dx=k(1+Dr(y)^2)\le 4k$
using $q\ge2$. These bounds hold on the infinite direct sum as well.

Let $d_B$ be the average derivative on block $B$ and $\ell$ the line
on each block with slope $d_B$ and the same average as $f$. Poincare gives
$$
 \|f-\ell\|_2^2\lesssim k^{-2}\sum_B\int_B|f'-d_B|^2=o(k^{-2}).
$$
The piecewise averages converge in $L^2$ by contraction and approximation
by continuous functions of compact support, also on the whole line.
Averaging $\ell$ on fine cells gives a member of $V_k$ and adds squared
error at most $\|f'\|_2^2/(12G^2)$ relative to $\ell$. Thus
$$
 \mathbb E R_k \le o(k^{-2})+O_f(G^{-2})+4k/n,
$$
using bounded projection for the bias and the kernel section bound
for integrated variance. For **each fixed** $T\ge1$ choose the largest
dyadic $k\le n^{1/3}/T$. Eventually it is available and exceeds
$n^{1/3}/(2T)$. Therefore $\limsup n^{2/3}\mathbb E R_s\le12/T$.
Send $T$ to infinity. Selection has no $T$ parameter.

Finally, for the grid oracle $H^*$, pathwise
$$
 \|H^*-f\|_2\le\|\widehat H-f\|_2
 \le\|H^*-f\|_2+2\|g_s-f\|_2 .
$$
Taking root mean squares proves the claim. The full sample enters both
optimizations. No recount, split, or selected-boundary limit is needed.

## The simple spline from the simulation

On $[0,1]$ take the original [dimension list](../../splines/sim/methods.R)
including the constant, augmented by all powers of two up to $n^{1/3}$.
This changes none of the dimensions in the three Jones–Henderson runs.
For $k$ equal intervals use the ordinary continuous piecewise-linear
orthogonal projection kernel $\sum_\nu e_\nu(x)e_\nu(y)$ in an
orthonormal basis. Here $B=1$ and the section norm squared equals
the squared norm of evaluation. On a cell, an affine function with
endpoint values $u,v$ has squared integral $(u^2+uv+v^2)/(3k)$,
at least $\max(u^2,v^2)/(4k)$. Hence $L\le4k$ for this candidate.
Linear interpolation of $f$ has derivative $d_B$ and agrees at both
endpoints of every block, giving the same $o(k^{-2})$ squared bias
bound without cell averaging. The same comparison proves the rate.

For the orthogonal kernel $\sum_i g(X_i)=n\|g\|_2^2$, so the score
reduces exactly to the unconstrained spline score in select_models.
After selection one can project onto nonnegative unit-integral functions
on the interval as in the code, since this closed convex set contains
$f$ and projection cannot increase distance to it. The final histogram
uses the full-sample grid as above. The literal fixed cap 128 alone
has no such general asymptotic guarantee.

[Paired experiment and instructions](../sim/jh/README.md)
