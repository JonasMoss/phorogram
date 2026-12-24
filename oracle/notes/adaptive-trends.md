# Moving the affine trend knots

A jump at a trend boundary can be invisible to the residual criterion.
For example, a histogram constant on each trend block has zero residual
whatever the jumps. On the wave, equal eighths put four boundaries
exactly where the density is steepest. Can we discourage jumps there?

## Rule

Keep the grid, budget, width and reference fit of the
[width rule](relaxed-cuts.md#implementation). Write $k_0=\min(k,b/2)$
for its effective block count when $B\ge2$. Let $Z$ be the empirical
histogram on all $G$ fine cells. Choose a trend partition $M$ on the
$4k_0$ lattice with each piece spanning 2 through 8 lattice cells.
Write $P_M$ for orthogonal projection onto independent affine functions
on its pieces. Minimize
$$
 -\|P_M Z\|^2 + 6\,\#\mathrm{pieces}(M)/n +
 \sum_{x\text{ interior knot}}
 \min\left\{16/n,\frac{(P_n[x,x+h)-P_n[x-h,x))^2}{2h}\right\},
 \qquad h=\min\{1/(2k_0),x,1-x\}.
$$
Here $P_n$ denotes empirical mass with the usual closed right endpoint
at 1. The contrast charges for breaking a trend where neighboring
windows have very different masses. The constants are exploratory.

For a piece of length $\ell$, mass $p$ and first moment $z$ about
its midpoint (using fine cell centers), the energy is
$p^2/\ell+12z^2/\ell^3$ by orthogonality. With prefix sums, each end
has at most seven candidate starts. The dynamic program takes $O(k_0)$
time after preprocessing, or $O(k_0^2)$ when tracking an exact piece count.
Then minimize $\|(I-P_M)H\|^2$ over width-limited empirical histograms
with at most $B$ bins. Trend knots impose no compulsory histogram cuts.
Use the width rule's distance check with threshold 8 outside $A$ below.
For $B=1$ return the unit bin.

## A sufficient condition for the whole class

This is a paper argument using the [width theorem](relaxed-cuts.md)
and its notation. The extension has no Lean verification yet.

**Claim.** For compact $H^1$ densities and fixed $\lambda>0$, take the
same width hypotheses and exceptional-event safeguard as in that theorem,
with $r=4k$ and
$$
 A=\{d\le B,\quad 1/d\le w,\quad rw\le1/64\}.
$$
Let $P_j$ denote projection onto independent affine pieces on $j$
equal blocks. Allow any measurable choice of trend space contained
in the range of $P_r$ whose projection satisfies on $A$
$$
 \|P_M Z\|^2\ge\|P_k Z\|^2-Ck/n
$$
for a fixed $C$. Every measurable residual minimizer on the width menu
on $A$, safeguarded outside it, has
$$
 T^2 E\|H-f\|^2\to G_f(\lambda),\qquad
 T^2 E[\|H-f\|^2-L_B^*]\to0,\qquad T=n^{1/3}.
$$
The rule above qualifies with $C=22$ since $k_0=k$ on $A$,
the original equal partition is admissible and all fees are nonnegative.

**Proof.** First $U=P_r Z$ satisfies $T^2 E\|U-f\|^2\to0$.
Indeed $P_r$ contains the original trend space with negligible scaled
bias, and $\|EZ-f\|\le\|f'\|/G$ by cellwise Poincaré, with $G/T\to\infty$.
For deterministic dyadic $j\le 2K$ put $V_j=P_j(Z-EZ)$.
In orthonormal coordinates the single-observation vector before centering
is the average of basis evaluations over its fine cell. Its squared norm
is at most $4j$ by Jensen and the normalized constant and linear functions
on a block. Hence
$E\|V_j\|^2=O(j/n)$ and $E\|V_j\|^4=O(j^2/n^2)$.
In the fourth moment expansion of the centered sum only pairs and
all-equal indices survive. For random $r=4k\le2K$, sum second moments
over dyadic $j\le\epsilon K$ to get scaled contribution $O(\epsilon)$.
For larger indices use Cauchy–Schwarz with
$T^4\sum_j E\|V_j\|^4=O(1)$ and $\Pr(r>\epsilon K)\to0$.
Send $\epsilon$ to zero. This uses no independence of the selector.

Both candidate projections factor through $P_r$. Pythagoras gives on $A$
$$
 \|(I-P_M)U\|^2\le\|(I-P_k)U\|^2+Ck/n.
$$
The triangle inequality twice and $E[k/T]\to0$ by boundedness now give
$T^2 E[1_A\|(I-P_M)f\|^2]\to0$.

Finally $\|P_M(H-f)\|\le\|P_r(H-f)\|$ for every candidate.
The width proof bounds the latter on $A$ by $W_r+a\|H-f\|$ with
$a=\sqrt{(rw)^2+8rw}\le1/2$. Its dyadic noise proof applies unchanged
up to $2K=O(T)$. Thus $T^2 E W_r^2\to0$ and $a\to0$ in probability.
The pinned comparator is feasible on $A$. The
[transfer argument](relaxed-cuts.md#proof) gives the upper bound there,
and the regular-reference fourth moment controls the vanishing complement.
The unrestricted budget oracle gives the lower bound and excess limit.

## Paired experiment

[100 draws per row](../sim/penalized/adaptive.csv), $\lambda=1$.
The wave is $1+0.8\cos(4\pi(x-s))$, with the same draws rotated modulo
one for the second phase. Entries are mean $n^{2/3}$ times integrated
squared error. Equal uses the previous width rule. Fixed moves only
the trend knots with the contrast fee. Count only optimizes placement
and count with the block price alone. Full uses both fees. SE is for
full minus equal, paired. The grid oracle has no width restriction.

| Law | n | Grid oracle | Equal | Fixed | Count only | Full | SE |
|---|---:|---:|---:|---:|---:|---:|---:|
| Wave 0 | 1000 | 2.823 | 4.313 | 4.313 | 5.797 | 4.313 | 0.000 |
| Wave 1/16 | 1000 | 2.551 | 5.750 | 4.624 | 5.028 | 4.614 | 0.055 |
| Wave 0 | 4096 | 3.135 | 5.399 | 4.389 | 9.455 | 4.123 | 0.137 |
| Wave 1/16 | 4096 | 2.860 | 5.197 | 4.458 | 4.990 | 4.054 | 0.060 |
| Wave 0 | 32768 | 3.457 | 5.714 | 4.826 | 5.018 | 4.880 | 0.054 |
| Wave 1/16 | 32768 | 3.321 | 5.467 | 4.817 | 4.965 | 4.797 | 0.055 |
| Rising $2x$ | 4096 | 0.651 | 0.775 | 0.904 | 0.835 | 0.683 | 0.037 |
| Uniform | 4096 | 0 | 0.068 | 0.054 | 0.059 | 0.052 | 0.007 |

All these designs triggered the distance check. None required replacement.
These modest samples probe finite-sample behavior outside the theorem's
good event. In particular the count price alone can perform very poorly.

![Mean profiles on the eight-block subset](../sim/penalized/adaptive.png)

On the 50 unshifted draws at 4096 with initial $k=8$, mean absolute
jumps of the **average profile** across the four dotted lines were
0.700, 0.209 and 0.089. The corresponding scaled losses were 6.948,
4.928 and 4.396. For the other 50 draws ($k=4$), all three averaged
3.850. The improvements here concentrate on the troublesome alignment.
