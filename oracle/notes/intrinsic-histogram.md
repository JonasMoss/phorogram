# Selecting a histogram by its own local variation

Working proof, not independently refereed. The simulation is on $[0,1]$. On $[0,1]$ the theorem is now
[proved in Lean](../INTRINSIC-LEAN.md#the-rule-without-a-budget), by a shorter way.
The argument uses the [paper's local oracle limit](../note/histograms.tex).

## What the two earlier estimators have in common

Write $z_i=(i+1/2)/q-1/2$ for $q$ even fine cells in a block and let
bars denote cell averages. In [full-sample counts](full-sample-counts.md)
one can take **any deterministic contrast** $r$ satisfying
$$
 \bar r=0,\qquad \overline{zr}=1,\qquad \overline{r^2}\le C.
$$
The pilot has heights $k(N+z_i\sum_j r_j N_j)/n$ in a block of width
$1/k$. These are projections reproducing the two vectors $1,z$.
The earlier section bound for variance uses the sup of $r_i^2$,
so for direct use of that proof take $\max_i |r_i|\le C$ as well.
Half counts give $r=4\,\mathrm{sign}(z)$ and least squares gives
$r=z/\overline{z^2}$. Every other choice is the latter plus a vector
orthogonal to $1,z$. Hence least squares minimizes the contrast variance
under equal cell probabilities. Neither rule escapes fitting a target.

## A different criterion

Let $P_k$ be orthogonal projection onto blockwise affine functions on
blocks of width $1/k$. Given $k$, minimize over empirical histograms
$$
 B_k(H)=\|(I-P_k)H\|_2^2 .
$$
No pilot curve enters this minimization. On each block of width $w$
and center $c$, with bin masses $p_I=N_I/n$, the exact score is
$$
 \sum_I p_I^2/|I|-\frac{(\sum_I p_I)^2}{w}
 -\frac{12}{w^3}\left(\sum_I p_I(\operatorname{mid}(I)-c)\right)^2 .
$$
The final square couples different bins. The score removes the best
line fitted to **each candidate histogram itself**. It is a profiled
least-squares problem. It generally cannot be written as squared distance
to a single fixed target plus a constant. For example, modify a partition
independently in the two block halves. Any fixed-target score has zero
mixed difference between the two edits. Here it is $-24\Delta M_1
\Delta M_2/w^3$ when the edits change the two centered moments by
$\Delta M_1,\Delta M_2$. Both can be nonzero.

A single bin on the block would score zero. Require every candidate
to keep the boundaries of $s$ equal subblocks, $s\ge2$, and allow
arbitrary fine-grid knots within them. This preserves the observed
masses on a finer scale than that used to measure local variation.

## Rule and claim

Use the compact or whole-line setup and power-of-two grid $G\asymp
n^{5/12}$ of [full-sample counts](full-sample-counts.md), with
$G\ge 2K$, $K=2^{\lceil\log_2(n^{1/3})\rceil}$. On the line each
unit contains $G$ cells. Take dyadic $1\le k\le K/2$. Let $Q_k$ be
orthogonal projection onto the blockwise span of the two fine-cell
vectors $1,z$ above, $q=G/k$. Its kernel on a common block is
$A_k(x,y)=k(1+z(x)z(y)/\overline{z^2})$, zero elsewhere.
Select the scale minimizing the single scalar
$$
 2k/n-U_n A_k ,
$$
where $U_n$ averages over ordered distinct pairs. A block with total
$N$, sum $S$ of observed cell coordinates and sum $V$ of their squares
contributes $k[N(N-1)+(S^2-V)/\overline{z^2}]$ to the numerator.
This estimates captured energy via counts. It uses projection geometry
but never needs to construct a preliminary density for the path search.

Set $s=\max(2,2^{\lfloor\log_2\sqrt{K/k}\rfloor})$ and $d=ks$.
Fit the minimum-score path with mandatory spacing $1/d$. On the line
optimize only inside the integer-ended core of the full-sample construction,
using width $1/K$ everywhere outside. The exterior is common to all
paths and respects all mandatory boundaries. All comparisons use full
empirical frequencies. Break ties deterministically.

**Claim.** For each fixed density $f\in H^1$ on the indicated domain,
the resulting histogram attains the Brownian oracle constant in expected
integrated squared loss. No sample split or tail moments are required.

### 1. The scalar resolution choice

Put $h=n^{-1/3}$ and $b_k=\|f-Q_k f\|$. For fixed $k$ this notation
suppresses dependence on $G$. The local affine approximation in the
full-sample note gives $b_k^2=o(k^{-2})+O_f(G^{-2})$ as $k\to\infty$.
Thus $\min_k (b_k^2+2k/n)=o(h^2)$ by testing the dyadic scale just
below $n^{1/3}/T$ for each fixed $T\ge2$, then sending $T$ to infinity.

Add $\|f\|^2+2(P_n-P)f$ to every score, where $P$ denotes the sampling
law. The result is
$$
 b_k^2+2k/n-2(P_n-P)(Q_k f-f)-U_n A_k^\circ ,
$$
where the circle denotes double centering under $P$. The expected
maximum squared empirical fluctuation divided by $b_k^2$ (zero at zero)
is at most $O_f(\log n/n)$ by summing second moments. The expected
maximum absolute centered pair term is $O_f(\sqrt{K\log n}/n)$ by
degeneracy and $\int A_k(x,y)^2 dx\le4k$. Both are $o(h^2)$.
Absorb the first fluctuation by $2Z b_k\le b_k^2/2+2Z^2$ and compare
the winning score to the deterministic best. Hence for the selected $k$,
$$
 \mathbb E[b_k^2+k/n]=o(h^2),\qquad
 \mathbb E\|(I-P_k)f\|^2=o(h^2).
$$
For the latter, $Q_k$ averages $P_k$'s space over cells, not conversely.
To justify the switch, write $Q_k f$ on each block as its mean plus
$\beta z$. Its continuous affine extension (replace $z$ by $(x-c)/w$)
differs in squared norm by $\sum_B w\beta_B^2/(12q^2)$.
Since $\overline{z^2}\ge1/16$, block Poincare gives
$\sum_B w\beta_B^2\le Cw^2\|f'\|^2$, so the discrepancy is
$O_f(G^{-2})$ uniformly. Also $k/K\to0$ in probability, hence
$s\to\infty$ and $d/K\to0$ in probability, with $d$ always a divisor
of $K$.

### 2. Mass constraints control the missing part of the loss

Let $E_d$ average on the $d$ subblocks per unit. For any feasible
histogram $H$, $E_d(H-f)$ equals the ordinary empirical subblock
frequency noise $\xi_d$. On a block an affine function loses at most
$1/s$ of its norm under subtraction of its subblock means. By duality
$\|P_k(I-E_d)\|\le1/s$. Consequently, simultaneously for every path,
$$
 \|P_k(H-f)\|\le \|\xi_d\|+s^{-1}\|H-f\|. \tag{1}
$$
This is the key geometric condition. More generally the proof works
for orthogonal trend spaces with negligible approximation error and
$\|P_k(I-E_d)\|\le\alpha<1$ tending to zero in probability.

For deterministic dyadic $d$, $\mathbb E\|\xi_d\|^2\le d/n$.
Nestedness gives $\|\xi_d\|\le\|\xi_K\|$ and for fixed dyadic $A$,
$\|\xi_d\|\le\|\xi_{K/A}\|$ on $d\le K/A$. Moreover
$\mathbb E\|\xi_K\|^4=O(K^2/n^2)$: expand the fourth power of the
average of independent centered cell vectors of norm at most $2\sqrt K$.
Only coincident or paired indices contribute. This also works on the
line. Cauchy-Schwarz on $d>K/A$ followed by $A\to\infty$ gives
$\mathbb E\|\xi_d\|^2=o(h^2)$ even for the selected $d$.

### 3. Oracle comparison under random mandatory boundaries

Write $R_d$ for the true minimum squared error with these boundaries.
For fixed dyadic $A$, on $d\le K/A$ the $K/A$-grid boundaries include
all required boundaries, hence $R_d\le R_{K/A}$. Always $R_d$ is at
most the regular $K$-histogram loss, bounded by
$C K^{-2}\|f'\|^2+\|\xi_K\|^2$. Thus $R_d/h^2$ is uniformly integrable.
For fixed $A$ the pinned local limit in the [paper](../note/histograms.tex)
applies on subsequences where $A/(Kh)$ converges, with rescaled block
length in $[A/2,A]$. Its integral tends to the Brownian constant times
$J(f)$ as $A\to\infty$. On the line, outside a fixed integer compact
interval the regular $K$ histogram is feasible and bounds the scaled
expected tail loss by a constant times the tail integral of
$|f'|^2+f$. The bad event $d>K/A$ has vanishing contribution by uniform
integrability. The unrestricted oracle lower bound therefore gives
$\mathbb E R_d/h^2\to C J(f)$.

For the minimizer $\widehat H$, the triangle inequality and optimality give
$$
 (1-1/s)\|\widehat H-f\|
 \le \sqrt{R_d}+2\|(I-P_k)f\|+\|\xi_d\|.
$$
Indeed (1) controls the projected part, and the complementary part is
bounded by testing the true constrained oracle in the score. Since
$(1-1/s)^{-1}\le2$ tends to one in probability, uniform integrability
of $R_d/h^2$ and Minkowski prove the claim.

## Implementation

[Code and paired experiment](../sim/jh/README.md). Within a nonempty
block normalize width and mass to one. Write $E$ for integrated squared
height and $M$ for the centered first moment. Minimize $E-12M^2$,
equivalently minimize $E-2bM+b^2/12$ jointly in the path and $b$.
The optimizing $b=12M$ belongs to $[-6,6]$. At fixed $b$ a shortest
path gives the lower envelope of lines $E-2bM$. Query the extremes,
then recursively query intersections of active lines. If no path lies
below their intersection, the two lines cover that interval of the
envelope. Ties need only one representative. In exact arithmetic this
is finite because there are finitely many paths. The implementation
uses floating point tolerances. The theorem concerns exact minimization.
