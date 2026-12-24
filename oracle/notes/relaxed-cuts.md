# Sharp residual histograms with no prescribed interior knots

This is a paper proof for the compact budget problem. It uses the
[verified results for the pinned rule](../INTRINSIC-LEAN.md#pilot-free-budget-theorem)
as inputs. The new argument and the numerical solver have not been
verified in Lean.

## What can be removed?

Let $T=n^{1/3}$ and $B=\max(1,\lfloor\lambda T\rfloor)$ with fixed
$\lambda>0$. Use the same count selector, with $K\asymp T$, fine grid
size $G$, $k$ affine blocks and $d=ks$ original mandatory subblocks.
Write $P$ for blockwise affine projection. The known estimates are
$$
 k/K\to0,\quad d/K\to0,\quad k/d\to0
 \quad\text{in probability},\qquad
 T^2 E\|(I-P)f\|_2^2\to0.
$$
Use $b$ for the largest power of two at most $\min(K,B)$ and $R_b$
for the empirical regular histogram with $b$ bins.

**Width theorem.** Let $w$ be a sample-dependent width with $kw\to0$
in probability and $w\ge 1/d$ with probability tending to one.
On the event
$$
 A=\{d\le B,\quad 1/d\le w,\quad kw\le 1/64\},
$$
minimize $\|(I-P)H\|_2^2$ over empirical histograms on the fine grid
with at most $B$ bins and maximum width $w$. No interior knot is forced.
More generally any subfamily containing all the old pinned paths works.
Off $A$ use any budget-feasible empirical rule satisfying
$T\|H-R_b\|_2\le C$ for a fixed finite $C$. The regular fit itself works.
Require measurability throughout.

Every such minimizer satisfies, for every compact H¹ density,
$$
 T^2 E\|H-f\|_2^2\longrightarrow G_f(\lambda),\qquad
 T^2 E[\|H-f\|_2^2-L_B^*]\longrightarrow0.
$$
Thus one may have as few as zero prescribed cuts and let the number of
bin widths per block diverge arbitrarily slowly. For example take
$w=1/(k L(s))$ with $1\le L(s)\le s$ and $L(s)\to\infty$. This is a
sufficient rate, not a necessity claim. With no mesh control at all the
single unit bin has zero residual, so the guarantee for every minimizer
fails for nonconstant densities. Even keeping the $k$ block endpoints
alone admits a zero-residual fit that is constant on each block.

## Proof

For a candidate partition let $D$ be orthogonal averaging on its bins.
Two facts replace the exact mass identities at the old endpoints.

**Geometry.** For any blockwise affine $p$, and $\delta=kw\le1/64$,
$$
 \|(I-D)p\|_2^2\le (\delta^2+8\delta)\|p\|_2^2.
$$
On bins contained in a block with slope $v$, the squared error is
$v^2 |I|^3/12$. Summing and comparing to the centered affine energy
on the full block gives the first term. Bins crossing a block boundary
occupy at most $2w$ in each block $J$. Bound their error by the
energy on the crossing bins and use
$\|p\|_{\infty,J}\le 2\sqrt{k}\|p\|_{2,J}$, by the two orthonormal
affine basis functions. The square root $a$ of this bound is below
$1/2$ and tends to zero in probability on $A$.

**Empirical term.** Write $\nu=P_n-P_f$. For each deterministic dyadic
$k$, let $D_J$ be the supremum of $|\nu(I)|$ over intervals inside
the union of $J$ and its two neighbors, clipped to the domain. Then
simultaneously for every eligible partition,
$$
 |\langle H-Df,p\rangle|=|\nu(Dp)|
 \le W_k\|p\|_2,\qquad W_k=8\sqrt{k\sum_J D_J^2}.
$$
Indeed, extend each block restriction $p_J$ by zero. Its variation
including endpoint jumps is at most $4\|p\|_{\infty,J}$.
Bin averaging preserves this bound by Jensen applied to one uniform
point per bin in order, including zeros outside the domain.
$Dp_J$ is supported in the enlarged block. Summation by parts bounds
its integral against $\nu$ by variation times $D_J$. Sum by
Cauchy–Schwarz. No independence of the selected partition is used.

For completeness, if the enlarged block has probability $u$, then
$E D_J^2\lesssim u/n$ and $E D_J^4\lesssim u^2/n^2+u/n^3$.
Use an independent ghost sample and Jensen, symmetrize the differences
by independent signs and split the two samples by the triangle
inequality. Conditional on one sample the signed interval supremum is
at most twice the maximum absolute partial sum of the signs in sorted
order inside the enlarged block. Doob's inequality bounds moments two
and four by constants times $N$ and $N^2$, where $N$ is its binomial
count. Divide by the corresponding powers of $n$ and average.
Since $u\le 3\|f\|_\infty/k$ and $k\le K=O(T)$,
$$
 E W_k^2\lesssim_f k/n,\qquad E W_k^4\lesssim_f k^2/n^2.
$$
For selected $k$, the expected squared noise times $T^2$ on
$k\le\epsilon K$ is $O_f(\epsilon)$ by summing the dyadic bounds.
On the complement use Cauchy–Schwarz, $\Pr(k>\epsilon K)\to0$
and $T^4\sum_{j\text{ dyadic}\le K}E W_j^4=O_f(1)$.
Hence $T^2 E W_k^2\to0$.

**Transfer.** By orthogonality $\|(I-D)f\|\le\|H-f\|$. Testing
against unit trends and using the two facts yields
$$
 \|P(H-f)\|\le W_k+a\|H-f\|.
$$
Take the original pinned truth minimizer $C_n$, including its fallback.
On $A$ it is feasible since all its widths are at most $1/d$. Thus for
$x=T\|H-f\|$, $y=T\|C_n-f\|$,
$$
 x\le y+2\{ay+2T\|(I-P)f\|+T W_k\}.
$$
The brace on $A$ tends to zero in mean square by the estimates above
and the pinned comparator's bounded fourth moment for $y$. On $A^c$,
$x\le C+T\|R_b-f\|$, whose square is uniformly integrable by the
regular reference bound. This event has vanishing probability. The
upper limit follows from the pinned comparator theorem. The matching
lower bound and excess limit follow from the unrestricted capped oracle.

## Implementation

The [simulation](../sim/penalized/relax_study.py) uses $C=8$. For $B\ge2$,
set $k'=\min(k,b/2)$, $q=G/k'$ and use maximum width $m/G$ with
$$
 m=\min(\lfloor 3q/4\rfloor,\max(G/b,\lfloor 1.5G/d\rfloor)).
$$
This admits the regular reference, since $G/b\le q/2$. On $d\le B$,
$k'=k$ and $m\ge G/d$. Also $km/G\to0$ in probability.
On the exceptional event the solver still fits a residual histogram
using $k'$ blocks, switching to the regular fit only if the distance
test fails. At $B=1$ use the unit bin. The block-only variant retains
the $k'$ boundaries **and** the same width restriction. The simulation
isolates the cut change by setting TV to zero.

## Paired experiments

[Main study](../sim/penalized/relax.csv), 100 draws per row, $\lambda=1$.
Entries are mean scaled integrated squared losses. The oracle uses the same
fine grid and cap with no pins or width restriction. The last column
reports the paired standard error for free minus original.

| Density | n | Grid oracle | Original | Block boundaries + width | Width only | SE |
|---|---:|---:|---:|---:|---:|---:|
| $2x$ | 125 | 0.602 | 0.828 | 0.732 | 0.732 | 0.030 |
| | 1,000 | 0.577 | 0.832 | 0.799 | 0.738 | 0.045 |
| | 4,096 | 0.636 | 0.794 | 0.747 | 0.740 | 0.018 |
| | 32,768 | 0.680 | 0.759 | 0.702 | 0.695 | 0.007 |
| $1+0.8\cos(4\pi x)$ | 125 | 2.334 | 8.545 | 8.510 | 8.510 | 0.023 |
| | 1,000 | 2.856 | 5.863 | 7.139 | 4.282 | 0.126 |
| | 4,096 | 3.261 | 5.080 | 6.278 | 5.199 | 0.149 |
| | 32,768 | 3.367 | 5.099 | 6.591 | 5.612 | 0.052 |

Neither width variant used the distance fallback. At 32,768 the wave
used $G=128$, $k=16$, $d=B=32$ in all main-study samples. The old
rule had to be regular. A width cap of four cells also forces regular
bins by summing widths. At six cells the free optimizer crossed a trend
boundary on every sample, but its loss increased. Enlarging the menu
can improve the best residual without improving true loss.

A [sensitivity study](../sim/penalized/width_sweep.csv) used 100 fresh
paired draws per wave setting. Replacing 1.5 by 1.125 gave 4.213,
4.423 and 5.104 at 1,000, 4,096 and 32,768 versus 5.840, 4.935 and
5.104 for the original. The last tie again reflects a forced regular
grid. An exploratory change also halved $k$ when $d\ge B$ and $k\ge2$,
recomputing $d$ from the new scale. This gave 4.189, 3.948 and 5.156.
These are tuning diagnostics. No single width was best throughout.

For a general budget multiplier one can always treat $d\ge B$ as
exceptional and enforce the regular-reference check there even after
changing the trend. Its probability vanishes since $d/T\to0$.
