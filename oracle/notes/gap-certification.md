# A one-sided test for the fractional gap

This is a **statistical** certification route for the 60 focus triangles
of [the fractional comparison](fractional-gap.md). It supplies an explicit
finite-sample error probability under ideal sampling. It does not establish
the sign of an expectation with certainty. The available runs use floating
point and pseudorandom numbers and are diagnostics only.

## A simultaneous test without a mesh in barycentric weights

Fix a triangle in $1.6\le t\le2.5$, $0\le\lambda\le1$ and a common
$q\in[0.7,1]$. Use $T=128$, $K=14$, $h=1/64$. Let $M$ denote the
**single path** symmetric matrix whose quadratic $w^\top M w$ is (2)
of [the homogeneous reduction](homogeneous-gap.md), with the fractional
corrections, in raw score units before division by $q$. Thus
$M_{ij}=(d_i+d_j-(g_i-g_j)\cdot(x_i-x_j))/2$, including the diagonal.
Here $x_i=(t_i,\lambda_i/t_i)$ and $d_i$ includes the subtraction of
$q r_* t_i^{-1/3}$. The lower and upper programs use the same path.

For $m$ independent paths form the entrywise log matrices
$$
 L_{ij}^{(r)}=\log(1+M_{ij}^{(r)}/12)-\log(1+10^{-8}/12).
$$
A nonpositive log argument anywhere means this test declines to reject.
Put $S=\min_{w\in\Delta} w^\top (\sum_r L^{(r)})w$.

**Claim.** If some parameter in the triangle has true asymptotic risk
at most $r_*$, then $P(S\ge u)\le e^{-u}$ for $u>0$. More generally
the same bound holds if the strengthened comparison below is nonpositive
at some point. Testing all 60 triangles and five tilts at
$u=\log(300/0.01)=10.309\ldots$ gives familywise error at most 1%,
allowing a different successful tilt per triangle. No independence across
tests is required. A tilt fixed per triangle from independent training
data reduces the threshold to $\log(60/0.01)$. A conservative variant
replaces $S$ by the least entry of the summed log matrix.

## A fallback avoids tails of data-selected gradients

Allow one more lower competitor, the regular unit partition on the block,
discarding its nonnegative squared noise. Its score per length is
$A_0(t,s)=Z_0-t/12-s$, where $Z_0$ is the common trapezoid area minus
the unit-bin endpoint trapezoids, divided by $T$ as in the reduction.
For vertex $i$ write
$$
 J_i = A_0(t_i,s_i)+z_i-U_i-C_i-q r_*t_i^{-1/3},
$$
where $C_i$ sums the cubic, endpoint and truncation allowances.
For every fixed weight vector $w$ the raw true asymptotic comparison
margin is bounded below by
$$
 E H(w),\qquad H(w)=\max\{w^\top M w,\ \sum_i w_i J_i\}.
$$
Indeed both lower estimates apply **on the same sample** at $x=\sum w_i x_i$.
Use the maximum of the original lower program and the extra regular path
before taking expectations. The same upper chord is subtracted from both.
The regular path need not occur in the candidate list. Consequently
positivity of $E H(w)$ is sufficient, even when $E[w^\top M w]$ is
unknown. The function $E H$ is continuous by domination by the finite
integrable coefficients, so strict positivity on the simplex is uniform.

Below we show $E(-12-J_i)_+\le10^{-8}$. Convexity then gives
$E(-12-H(w))_+\le10^{-8}$. At any fixed deterministic $w$ with
$E H(w)\le0$ this yields
$$
 E(1+w^\top M w/12)_+\le E(1+H(w)/12)_+\le 1+10^{-8}/12.
$$
Multiply independent factors normalised by the last bound. On successful
runs, concavity of log with weights $w_iw_j$ shows that the log product
is at least $S$. Markov's inequality proves the claim. The unknown
witness $w$ under the null is fixed before the data. This is why no
union bound over the continuum is needed.

## Proof of the fallback tail bound

Write $D=\max_i(w_i-v_i)$ for the largest drop to a cell minimum
(here $w_i$ means the Brownian grid value). For a lattice edge of
length $l$ let $Z$ be its trapezoid cross term using grid values at
both ends, and $N=(w_j-w_i)^2/l$. Then $Z$ is centred normal with
variance $(l^3-lh^2)/3$ and independent of $N\sim\chi^2_1$. Indeed the
coefficients of the independent increments are $l-(2r+1)h$ for
$r=0,\ldots,l/h-1$, which sum to zero. Disjoint edges on each fixed
path use independent increments. The minimum substitution adds at most
$2lD$ to the cross term. Its squared noise is at most $2N+2D^2/l$.

Set $k=(1-q)/t\le3/16$, $b=(1+q)t/12\ge 2.72/12$ and
$\beta_l=T/(T-l+h)\le9/8$. For each fixed edge,
$$
 E\exp\{\beta_l(Z+2kN-b l^3)\}
 \le (1-4k\beta_l)^{-1/2}<e,
$$
since $b\ge\beta_l/6$. Let $P$ be the maximum, over the sliding-block
paths, of the sum of these exponent arguments divided by $T$.
There are at most $129(e\,8193/129)^{129}<\exp(5.24T)$ paths by
counting their increasing vertex lists, each with at most 128 edges.
Thus $P(P>u)\le\exp(T(6.24-u))$ by a union bound. Since $0\le z\le1$,
dropping the price penalty gives
$$
 U-z\le P+ 2.25 D + (27/64) D^2 + 1/8 .
$$
Here the total edge length is at most $T$, and $l\ge1$.

The regular cross term has variance at most $1/(3T)$. Reflection gives
$P(D>d)\le8193\exp(-32d^2)$ using $2\bar\Phi(x)\le e^{-x^2/2}$.
Integrated excesses are therefore bounded by
$$
\begin{aligned}
 E(P-6.5)_+ &\le e^{-0.26 T}/T,\\
 E(-Z_0-0.3)_+ &\le e^{-192(0.3)^2}/(384\cdot0.3),\\
 E[2.25(D-0.9)_++(27/64)(D^2-0.81)_+]
 &\le8193e^{-32(0.9)^2}
 \left(\frac{2.25}{64\cdot0.9}+\frac{27}{64\cdot32}\right).
\end{aligned}
$$
Their sum is below $10^{-8}$. The endpoint allowance is largest at
$k=3/16$ by monotonicity of the formula in the fractional note and is
below $0.838$. Including the two other allowances gives $C_i<0.84$.
Finally
$$
6.5+2.25(0.9)+(27/64)(0.81)+1/8+0.3+2.5/12+1/1.6+0.826+0.84<12.
$$
This proves the promised bound without treating selected knots as
independent of the path.

## Diagnostic and what it would take

Run `python3 confidence.py /tmp/holdout.csv > /tmp/confidence.csv`
in [the simulation directory](../sim/homogeneous/) after generating
the raw holdout with `fractional.cpp`. The code multiplies the matrices
from `fractional.py` by $q$ to restore raw units. On the 192-path holdout,
maximising $S$ over the five tilts separately in each triangle gave
$\min_{\rm triangles}\max_q S=0.28085$, well short of 10.309.
For those same tilts the smallest summed log entry was 0.24060.
Linear extrapolation suggests roughly 7,050 paths as a first cost estimate,
with no guarantee of power.

For an actual statistical guarantee, use fresh independent random bits,
outward-rounded enclosures of the Brownian cell draws and scores, and
lower enclosures of the log statistic. The active lower candidates may
be any certified feasible paths with their own scores and derivatives.
The upper program needs an upper enclosure over all admissible paths.
A simple safe check for the simplex step is the minimum entry, or refine
triangles in weight space and check all entries of the restricted matrices.
The current scripts use neither validated arithmetic nor certified random
bits. The bound applies to the focus region only. A statistical guarantee
would still leave the deterministic strict-gap conjecture open.
