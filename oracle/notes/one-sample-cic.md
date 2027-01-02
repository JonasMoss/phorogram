# Estimating the optimism of irregular histograms from one sample

**Paper.** For least squares at minimum width $w\sim c n^{-1/3}$ one split of the
sample suffices. Fit on each half, score each fit on both halves, and rescale
the average gap. Use the resulting correction on fits to **all** the observations.
This attains the same first-order expected loss as hindsight over
all feasible counts. Adding equal grids to the candidates gives the
[better of the two families](#comparing-with-equal-bins).

For finite samples round the block width so that a whole number of bins
fits. The limit does not need this, but [the loss does](#rounding-the-block-width).

**Lean.** Both statements are proved for the ratio of mean losses:
[`halves_match`](../lean/CountCurve/Halves.lean) for the fits and
[`joint_match`](../lean/CountCurve/Joint.lean) with equal bins added.
[Below](#what-lean-proves) is what the proof does differently and
what it leaves out.

An AI agent refereed this note at commit 08538e8f and found no gap
([report](../reviews/growing-count-cic-referee.md)). No human has read this. Below the cube-root width
[short fitted bins](count-optimism.md#a-correction-from-short-fitted-bins)
give another rule for $n^2w\le\log n$. For risk attainment at all widths see
[the spline correction](count-optimism.md#10-one-feasible-score-for-every-width).

A [different split](count-optimism.md#12-subsampling-with-a-correction-for-short-fitted-bins) uses
a vanishing validation fraction, the same counts and widths on both
fits, and a direct correction for short bins at very small widths.
Its all-width result is a paper proof without referee review.

The setting is [section 6 of count-optimism.md](count-optimism.md#6-perfect-cic-over-all-feasible-counts).
Equation numbers (1) to (6) and section numbers refer to that note.

## The rule

Use the [sample assumptions of section 6](count-optimism.md#the-result), in particular
$n^{1/3}w\to c\in(0,\infty)$. Take two disjoint blocks $X,Y$ of
size $b\to\infty$, $2b\le n$, with indices fixed or chosen independently
of the observations. For example take $b=\lfloor n/2\rfloor$. Set
$$
 w_b=w(n/b)^{1/3},\qquad T_b=1/w_b,\qquad z_k=kw .
$$
On each block fit every feasible $j$ by the same rule with floor $w_b$
and common per-observation tolerance $o(1/(b w_b))$. Use only that
block for its fits. With $P_X,P_Y$ the two empirical laws, compute
$$
 U_j=(P_X-P_Y)(\hat g_{X,j}-\hat g_{Y,j}).
$$
This is precisely the [paired estimator](count-optimism.md#a-paired-estimator) for
least squares. In particular $E U_j=O_b(j,w_b)$. For count $k$ on
the full sample, take the nearest feasible integer $j$ to
$z_k T_b=k(b/n)^{1/3}$. Use
$$
 \widehat O_n(k)=\frac{b w_b}{nw} U_j,\qquad
 \tilde k\in\arg\min_{1\le k\le\lfloor T\rfloor}
 \{R_n(\hat g_k)+\widehat O_n(k)\}.
$$
The multiplier is $(b/n)^{2/3}$. One can instead interpolate $U_j$
linearly at $z_k T_b$ after clipping to $[1,\lfloor T_b\rfloor]$.
**In practice** round $T_b$ to a nearby integer and use its reciprocal
as the block floor ([why](#rounding-the-block-width)). In general use $b^{1/3}w_b\to c$ and the displayed
multiplier $b w_b/(nw)$ with the actual floors. Averaging any number
of such pairs of the same size with deterministic convex weights
is allowed, even with overlap **between** pairs.

### What is estimated

**Paper.** For every fixed $0<\delta<1$,
$$
 \left\|\max_{z_k\ge\delta}
    nw\left|\widehat O_n(k)-O_n(k,w)\right|\right\|_2\to0 .
$$
Here and below maxima use feasible counts. Over the **whole** list,
$$
 \left\|\max_k z_k\left|nw\widehat O_n(k)-G_k\right|\right\|_2\to0,
 \qquad G_k=(D_k-S_k)/T .
 \tag{P}
$$
This holds both for the realised $G_k$ and for $E G_k=nw O_n(k,w)$.
It also gives [relative accuracy and calibration after selection](#relative-accuracy-and-the-selected-fit).
Thus the scaled pair has vanishing variance uniformly on each
$z_k\ge\delta$, including the maximum count. Near zero the error
bound is weighted. It gives no fixed-count leading constant.

In particular $nw L_{\tilde k}\to d_*$ in $L^1$,
$E L_{\tilde k}/E\min_k L_k\to1$ and the distance of $\tilde k w$
from $\arg\min d$ tends to zero in probability. The same conclusions
hold with the interpolated or averaged estimator. There is no need for
$b/n\to0$ here. The averaging in the growing number of bins is already
present in (1).

### Proof

**Training gaps.** Put $\gamma(z)=z[d(z)-s(z)]$ for $0<z\le1$ and
$\gamma(0)=0$. We first show that $\gamma$ is continuous and
$$
 \left\|\max_k |z_k G_k-\gamma(z_k)|\right\|_2\to0.
$$
Away from zero use (1), upgrading to $L^2$ by the higher moments in (4).
For the remaining counts use $G_k=2(N-X)/T$ and refine the argument
of (3) at a coarser length $H\ge1$. For fixed $H$ and $T\ge H$,
let $R_{i,H}$ be the oscillation of $U$ on consecutive cells of
length $H$ (truncate the last). Put
$Z_H=1+T^{-1}\sum_i R_{i,H}^2$. The coupling used in (3) gives
$\|R_{i,H}\|_r\le C_r\sqrt H$ for each fixed $r\ge2$, since the
bridge costs $O_r(H/\sqrt T)$. Thus all fixed moments of $Z_H$
are bounded independently of $H,T$.

Split bins of length at least $H$ into pieces of lengths in $[H,2H]$.
Their refined noise sum is at most $C T Z_H/H$, since each piece
meets at most three cells and each cell meets a bounded number of
pieces. Integration by parts on these pieces and on unchanged shorter
bins costs at most $C_H T Z$ in the cross term, using unit cells
as in (3). Restoring the original means costs at most
$C\sqrt{B T Z_H/H}$ by Cauchy–Schwarz. Consequently (3) and (4) give
$$
 \left\|\max_{z_k\le\delta} z_k|G_k|\right\|_2
 \le C_H\delta+C/\sqrt H .
$$
First let $\delta$ decrease to zero, then $H$ grow. Taking deterministic
counts with $z_k\to z>0$ in the same bound gives continuity at zero
(use $\delta>z$). This proves the claim, also for $E G_k$ by Jensen.

**Validation noise.** Use $u_j=j/T_b$ and block versions $G_{X,j}$,
$G_{Y,j}$ of the realised gap. Put
$$
 V_{X,j}=2 b w_b(P_Y-P)(\hat g_{X,j}-f)
$$
and exchange the blocks for $V_{Y,j}$. The exact identity
$$
 b w_b U_j=\tfrac12(G_{X,j}+G_{Y,j}-V_{X,j}-V_{Y,j})
$$
follows by writing $G_{X,j}=2b w_b(P_X-P)(\hat g_{X,j}-f)$.
Using the two directions cancels the common empirical fluctuation of
$f$, of order $\sqrt b\, w_b$ on this scale. The unknown $f$ appears
only in the proof.

Condition on $X$. By (4), $u_j^2 b w_b L_{X,j}\le C(1+Z_X)$,
where $Z_X$ is the block version of $Z$. The conditional variance
of $u_j V_{X,j}$ is at most
$4u_j^2 b w_b^2\|f\|_\infty L_{X,j}\le C(1+Z_X)/T_b$.
Also $\|\hat g_{X,j}\|_\infty\le\|f\|_\infty+\sqrt{L_{X,j}/w_b}$
by comparing heights with population bin averages. Since
$b w_b^2\to\infty$, each of the $b$ centred summands is bounded by
$C(1+\sqrt{Z_X})/T_b$. Bernstein's inequality and a union bound over
$j$ now give, for $x\ge0$, with conditional failure probability at most
$e^{-x}$,
$$
 \max_j u_j |V_{X,j}|\le C(1+\sqrt{Z_X})
 \left(\sqrt{\frac{x+\log(2T_b)}{T_b}}+
                \frac{x+\log(2T_b)}{T_b}\right).
$$
Integration gives $L^2$ norm $O(\sqrt{\log(2T_b)/T_b})$. The two
directions need no independence. The training result on each block
therefore gives $\|\max_j|u_j b w_b U_j-\gamma(u_j)|\|_2\to0$.

**Transfer and selection.** Each contributing $u_j$ satisfies
$|u_j-z_k|\le1/T_b$ and $z_k/u_j\le2$. Thus
$(z_k/u_j)\gamma(u_j)-\gamma(z_k)\to0$ uniformly, by continuity at zero and
uniform convergence of the ratio to one away from zero. Convex
averaging cannot increase the largest $L^2$ error bound. Applying
the training result once more on the full sample proves (P).

Write $C_k=S_k/T+nw\widehat O_n(k)$ and
$e=\max_k z_k|C_k-D_k/T|$. By (4),
$|C_k-D_k/T|\le e\sqrt{D_k/T}/\sqrt{b_0}$. Compare $\tilde k$
with hindsight. Bound the loss difference by the sum of their two
errors and divide by the sum of their square roots to get
$$
 0\le\sqrt{nw L_{\tilde k}}-\sqrt{nw\min_k L_k}
 \le e/\sqrt{b_0}.
$$
Now (P) and Cauchy–Schwarz give the loss conclusions from the hindsight
limit. The lower bound in (4) excludes small $z_k$ with arbitrarily
high probability, so (1) gives the count conclusion. No independence
between the estimated penalties and the full fits was used.

### Relative accuracy and the selected fit

**Paper.** Under the same assumptions, for each fixed $0<\delta<1$,
$$
 \left\|\max_{z_k\ge\delta}
 \left|\frac{\widehat O_n(k)}{O_n(k,w)}-1\right|\right\|_2\to0 .
$$
Indeed at each count take deterministic cuts minimising the bias $B$,
which exist by compactness. The realised fitted loss $D_k$ is at least
this minimum. The training optimum is at most the trial with those cuts
and **empirical** heights. Its expected $X$ vanishes, so allowing the
fit tolerance gives, uniformly,
$$
 nw O_n(k,w)\ge T^{-1}\sum_I\frac{p_I(1-p_I)}{|I|}-o(1)
 \ge (\min f)\,(k-1)/T-o(1),
$$
where the trial widths are in the original coordinates. For large $n$ this
is bounded away from zero on the stated range. Apply (P).

There are two targets after choosing the count. $O_n(\tilde k,w)$
evaluates the deterministic optimism curve at a random count. The
optimism of the whole selection procedure is the single number
$O_{\rm sel}=E[R(\hat g_{\tilde k})-R_n(\hat g_{\tilde k})]$. We have
$$
 nw E|\widehat O_n(\tilde k)-O_n(\tilde k,w)|\to0,
 \qquad nw\,|E\widehat O_n(\tilde k)-O_{\rm sel}|\to0.
$$
In both versions of (P), evaluate the error at $\tilde k$ and remove
its weight by Cauchy–Schwarz, since
$E z_{\tilde k}^{-2}\le nw E L_{\tilde k}/b_0=O(1)$.
For the second statement use $E G_{\tilde k}=nw O_{\rm sel}$ because
the reference $R_n(f)-R(f)$ still has mean zero. If $d$ has a unique
minimiser $z_*$, then $nw\widehat O_n(\tilde k)$ also tends in $L^1$
to $d(z_*)-s(z_*)$ by count convergence, the training gap limit and
the same weight bound. Without uniqueness the mean statement alone
does not imply concentration about $nw O_{\rm sel}$.

## What Lean proves

**Lean.** Take blocks of size $b\to\infty$ with least width $w_b$,
$n^{1/3}w\to c>0$, $b^{1/3}w_b\to c$, tolerances $o(1/(nw))$ and
$o(1/(bw_b))$, and counts $j$ with $|jw_b-kw|\le w_b$. Then the mean
loss of the choice divided by the mean loss of hindsight tends to one,
for the fits alone and for the list with equal bins. The fits and the
choice exist and are measurable, and all hypotheses hold for
$f=\frac12+x$ ([`joint_example`](../lean/CountCurve/HalvesExists.lean)).

The proof differs from the one in this note in three places.

* It compares two counts at a time. The gap of the fit with $k$ bins,
  times $nw$ and minus a common term, is close to $G(kw)$ with one
  function $G$ for the full sample and the blocks
  ([`anchor`](../lean/CountCurve/AnchorLimit.lean)). The function is
  fixed by the largest count at widths $1/T$, where only equal bins
  exist. No limit of the scores is needed.
* The score on the other block needs only that each step function
  with fixed cuts has a small error there
  ([`cross_likely`](../lean/CountCurve/HalfNoise.lean)). The two blocks
  are independent, so an exponential tail and a sum over the counts
  suffice.
* For equal bins the fourth moment of the off-diagonal part of the
  squared count errors replaces the coupling with Gaussian variables
  ([`even_likely`](../lean/CountCurve/EqualBins.lean)).

The limit $\min(d_*,e_*)$ of the two mean losses is in [`joint_limit`](../lean/NumberPrice/Joint.lean).
Lean does not cover convergence in $L^1$, (P), averages over several pairs, interpolation, or fits on a grid.

## Comparing with equal bins

**Lean** for the limits of the two mean losses, [`joint_limit`](../lean/NumberPrice/Joint.lean) and
[`hindsight_price`](../lean/NumberPrice/Main.lean), and for $d_*/e_*\to\infty$ as $c\downarrow0$, for every positive nonconstant $C^1$
density, [`even_gain`](../lean/NumberPrice/Gain.lean). **Paper** for convergence in $L^1$.

At the maximum count the limiting loss of equal bins is
$d(1)$. If equal bins may choose their own feasible count, their best
limiting loss in $nw$ units is
$$
 e_* = \min_{0<z\le1}\left(z+\frac{c^3 J}{12 z^2}\right),
 \qquad J=\int_0^1 f'^2,\qquad
 z_{\rm eq}=\min\{1,c(J/6)^{1/3}\}.
$$
The irregular rule above has limiting loss $d_*\le d(1)$, so this
comparison alone gives no ordering against $e_*$ when $z_{\rm eq}<1$.
There is a simple way to get the better of the two. Include the equal
grid at each feasible count as an additional fit. Add $2k/n$ to its
training score and the paired penalty to the irregular fit's score.
Minimise over both lists. This one-sample rule and hindsight over
the enlarged list both have loss tending to $\min(d_*,e_*)$ in $L^1$
after multiplication by $nw$.

Indeed the deterministic grid at $k$ has projection error $B_k^0$ and
expected loss $B_k^0+(k-\|f\|_2^2+B_k^0)/n$ by binomial variances.
Its exact optimism differs from $2k/n$ by $O(1/n)$ uniformly.
For $z_k\ge\delta$, $B_k^0=J/(12k^2)+o(k^{-2})$ uniformly by Taylor
expansion. The realised $N/T$ tends to $z_k$ and $X/T$ to zero
uniformly in $L^1$ on these grids. To see this, replace $U$ by $U^0$
using the coupling in (3). Each bin has bounded rescaled length, so
the increment and local oscillation of the error are uniformly
$o_{L^2}(1)$ by the uniform coupling bound and the bridge derivative
bound $\|f\|_\infty |U^0(T)|/T$. Apply Cauchy–Schwarz for $N$ and
integration by parts for $X$. For each grid the Gaussian $N$ is a
sum of independent squared standard normals with weights bounded by
$\|f\|_\infty$ and summing to $k$. The Gaussian $X$ has variance at
most $\|f\|_\infty B=O_\delta(T)$. Exponential tails and a union bound
over at most $T$ grids give the assertion.

For small counts the path estimates (3), (4) and the coarse refinement
in the proof of (P) hold for equal grids directly, since their bias is
bounded by $CT/z_k^2$ in total units. Thus (P) with the realised gap
holds for these additional fits too, using $nw(2k/n)=2z_k$ and
again upgrading convergence away from zero to $L^2$ by (4).
The bias lower bound excludes a neighbourhood of zero for either
family, as before. Uniform convergence on the rest gives the joint
hindsight limit, and the same square-root comparison proves the result.

For $f(x)=1/2+x$ the [small-$c$ result](count-optimism.md#how-far-below-the-largest-count)
shows that $d_*/e_*\to\infty$ as $c\downarrow0$. Beating the maximum
count then still leaves the irregular fits far behind well-chosen
equal bins. For $c\ge\sqrt[3]6$ we have $e_*=d(1)$, hence
$d_*\le e_*$.

## Computing the one-sample rule on a grid

**Paper.** The one-sample and joint selection results still hold if
the full and block fits use grids with spacings $w/r$ and $w_b/r_b$
for integers $r,r_b\to\infty$ at any rates. Include both endpoints,
taking multiples of the spacing from zero. Use the same tolerances
relative to the respective grid optima. Leave the equal grids in the
joint comparison unchanged.

Here is why the real-cut limit applies. Work on $[0,T]$ with the
signal $g$, noise $U$ and units of [the path bound](count-optimism.md#a-uniform-path-bound).
At arbitrary rescaled step heights $h$ (the original heights times
$\sqrt{nw}$) the total training score relative to the truth is
$$
 S(h)=\int(h-g)^2-2\int(h-g)\,dU .
$$
Minimising in the heights gives the empirical fit, even if we allow
arbitrary real heights without a mass constraint. Round every internal
cut down to a multiple of $1/r$, keeping the heights for now. Gaps
of at least one remain so, including the last. At any cut $t$ with
adjacent heights $h_-,h_+$,
$$
 |h_{-}-g(t)|^2+|h_{+}-g(t)|^2
 \le C\left(1+\int_{t-1}^{t+1}(h-g)^2\right)
$$
by the Lipschitz bound on $g$. These windows have bounded overlap.
Thus for $D=\int(h-g)^2$ the squared-error term changes by at most
$C(T+D)/r$, and the sum of squared height jumps is at most $C(T+D)$.

Let $\omega_i$ be the largest absolute increment of $U$ over
distances at most $1/r$ on $[i-1,i+1]\cap[0,T]$, for integers
$0\le i\le T$. At most one cut has integer part $i$. Cauchy–Schwarz
bounds the change of the noise term by
$C\sqrt{(T+D)\sum_i\omega_i^2}$. Uniformly in $i$,
$E\omega_i^2\to0$ by the coupling in (3), the bridge bound there
and the Brownian modulus on a bounded time interval. Reoptimising
the heights can only lower the rounded score. For the original
real-cut fits (4) now gives an $o_P(T)$ grid shortfall relative to
the real optimum, uniformly over $k/T\ge\delta>0$.

For all counts (4) itself still holds for the grid fits. Round the
equal widths as above and fit empirical heights for a trial. Its
widths are at most $T/k+1$, so (3) and the original proof of (4)
apply. To transfer (1), the training scores already agree up to
$o_P(T)$ on the indicated range. The loss proof tests the fit at
both tilts against unrestricted minima. An extra $o_P(T)$ in (6)
or in the endpoint upper bound vanishes for each fixed tilt before
taking the tilt to zero. Equation (4) again gives uniform integrability.
Apply this argument also on the blocks. The proof of (P) now goes
through unchanged. Fixed meshes in the experiments below can still
have appreciable discretisation bias.

## One-sample simulation

**Simulation.** For $f(x)=1/2+x$, the [paired rule](#the-rule)
estimates the optimism quite closely on average at large $n$.
The random error still matters for choosing a count. Averaging seven
splits of the **same sample** often helps. Which family of fits
we offer the selector can matter more.

Here are mean integrated squared errors times $n^{2/3}$ (multiply
by $c$ for $nw$ units). Each row uses the same data for every column.
CIC 1 and CIC 7 search the fitted irregular histograms, one per count.
Hindsight knows $f$ and takes the smallest realised loss on that list.
Equal searches the exact equal grids with correction $2k/n$. Both
compares the winning scores of CIC 7 and Equal. Joint hindsight
minimises realised loss over the union. All lists allow $1\le k\le T$.

| $n$ | $c$ | $r$ | CIC 1 | CIC 7 | Hindsight | Equal | Both | Joint hindsight |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 512 | 1 | 4 | 1.227 | 1.270 | 0.736 | 0.973 | 1.140 | 0.510 |
| 4,096 | 1 | 4 | 1.231 | 1.194 | 0.891 | 0.988 | 1.048 | 0.584 |
| 32,768 | 1 | 4 | 1.249 | 1.196 | 0.993 | 0.973 | 0.989 | 0.644 |
| 262,144 | 1 | 4 | 1.227 | 1.156 | 1.056 | 0.944 | 0.947 | 0.683 |
| 884,736 | 1 | 4 | 1.195 | 1.133 | 1.070 | 0.930 | 0.931 | 0.705 |
| 262,144 | 1 | 16 | 1.228 | 1.128 | 1.067 | 0.933 | 0.939 | 0.692 |
| 262,144 | 0.4 | 4 | 1.890 | 1.817 | 1.601 | 0.953 | 0.953 | 0.691 |
| 262,144 | 2 | 4 | 0.884 | 0.877 | 0.806 | 0.928 | 0.924 | 0.751 |

At $n=262144$, $c=1$, $r=4$ (2,048 repetitions), take $k=T/2=32$.
The mean full-sample gap is 2.801. One split gives mean 2.759
and standard deviation 0.443. Seven give 2.769 and 0.175. The
remaining bias estimate is $-0.032$ (Monte Carlo SE 0.010).
Mean regret against irregular hindsight falls from 0.172 (SE 0.005)
to 0.101 (SE 0.004). At $n=512$ the standard deviation also falls,
yet regret rises. Refining to $r=16$ at $n=262144$ changes the
midpoint target to 3.433 and the seven-split estimate to 3.395.
The mesh effect exceeds the estimated bias here.

At $n=262144$, $r=4$, $c=0.4$, even irregular hindsight loses to
Equal. The joint selector takes an equal grid in all 512 trials.
At $c=2$ both versions of irregular CIC beat Equal, though just taking
the largest count does better still (0.820). This last fit is an
equal grid too. For comparison, the best equal grid with count fixed
**before** sampling using the true density has expected loss 0.809
at $c=0.4,1$ and 0.816 at $c=2$, by the [exact formula](#comparing-with-equal-bins).

### Rounding the block width

**Simulation.** The displayed width $w_b=w(n/b)^{1/3}$ usually has a
non-integer reciprocal. The largest half-sample fit then has room to move
its cuts, which the largest full-sample fit lacks. So the correction is too
large there. The program above uses $1/B$ with $B$ rounded. The referee
compared the two with an independent program, at $c=1$, $r=4$ (loss times
$n^{2/3}$, SE at most 0.013). The last column is the mean estimated correction
over the mean true gap at $k=T$, in the same units.

| $n$ | Block width | CIC 1 | CIC 7 | Hindsight | Correction / gap |
|---:|---|---:|---:|---:|---:|
| 32,768 | $1/B$ | 1.253 | 1.196 | 1.007 | 1.91 / 1.94 |
| 32,768 | $w_b$ | 1.372 | 1.346 | 1.007 | 2.43 / 1.94 |
| 262,144 | $1/B$ | 1.205 | 1.139 | 1.044 | 1.90 / 1.95 |
| 262,144 | $w_b$ | 1.381 | 1.345 | 1.044 | 2.54 / 1.95 |

A smaller [rerun](../sim/cic/rounding.txt) of the [program](../sim/cic/rounding.cpp) with
another seed agrees.

Interpolating from $U_1=0$ also biases the correction at the smallest
counts. At $k=2$ and $n=32768$ it is 0.78 against 1.39. The weighted
bound (P) allows this.

### Design

Write $n=q^3$, $T=q/c$, $B=\operatorname{round}(T/\sqrt[3]2)$.
Full and half samples have minimum widths $1/T,1/B$ and cut spacings
$1/(rT),1/(rB)$. Interpolate the paired gaps at $kB/T$, clipped to
$[1,B]$, and multiply by $T/(2B)$. To reuse observations exactly, draw
eight independent groups of $n/8$ multinomial counts on the union of
all grid boundaries. Label the groups by three bits. The first split
uses the low bit. The seven splits use the parity of every nonempty
subset of bits. Average the penalties before selecting. The true
density enters sampling, hindsight and diagnostics only.

Run the [program](../sim/cic/full_range.cpp) above with `--paired`
(add `-fopenmp` at compilation for parallel repetitions). The second
part of the [output](../sim/cic/full_range.txt) gives all 18 designs.
`mid_gap` uses the same conditionally centred reference as the
[experiment with independent calibration](count-optimism.md#a-finite-sample-check). `weighted_max` averages the largest absolute difference
between the penalty and this centred gap, weighting each by $k/T$.
Standard errors for bias and regret use within-sample differences
across independent repetitions. Checks include a two-bin calculation
with different fitted cuts, the squared difference of the two frequency
vectors at $k=T$ times $B$ for the unscaled pair, and the exact means
of the packed loss and penalty. These fixed meshes illustrate finite
samples. The [grid result](#computing-the-one-sample-rule-on-a-grid)
requires refinement as $n$ grows.
