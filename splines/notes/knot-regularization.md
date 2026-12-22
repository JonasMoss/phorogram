# Regularizing knot placement

## Recommended single weight

Use $r=n^{1/3}$ and $\eta=r^{-1/2}=n^{-1/6}$, with no second mixture.
The intensity is $(1-\eta)U+\eta\max(1,\int U)$ before the optional
boundary correction. The [R implementation](../sim/boundary.R) is
**bin_scale_hist**. Source methods.R, balanced.R and boundary.R in order.

**Motivation.** Under the positive-density, nondegenerate-extrema
conditions in [the discrete argument](discrete-shrinkage.md), shifting
the oracle toward its constant reference costs asymptotically
$H\eta^2/(2r^2)$ in the unscaled leading risk functional. A bin in a
region of order-one density contributes order $1/n$ in sampling variance.
Matching these orders yields $\eta^2=1/r$. This is an order calibration,
not a calculation of the optimal multiplier or the actual excess risk.
The argument for sharp first-order risk below has broader assumptions.

**Proposition.** The [full-sample theorem](full-sample.md) holds with
$\eta_n=n^{-1/6}$ and $\lambda_n=0$ for every fixed $H^2$ density,
including the count-based boundary decision with its local linear fit.
As in that theorem use exact quantiles.

**Proof.** Use the notation and proof of the single-weight extension
below. On its good events $\eta_n\asymp K^{-5/6}$, so the contribution
of $P(e^2)/Q^2$ has integral at most $O(K^{-1/3}\log n)=o(1)$.
The mesh is $O(r^{-1/2})$ and $r\eta_n\to\infty$. The geometry,
intensity convergence and sampling arguments still apply. The only
borderline term is the oscillation $b$ of $g=f'$ on each final bin.
Keep the actual width $w(x)$ instead of replacing it by the mesh:
$$
\int b^2/Q^2\le \int r^2 w(x)^4 |g'(x)|^2\,dx .
$$
This follows on each bin from Cauchy-Schwarz and $Q=1/(rw)$.
The multiplier $r^2w^4$ is uniformly bounded. Where $g(x)\ne0$
in the interior we have $f(x)>0$ and the pilot intensity is bounded
below on a neighborhood of $x$ for all sufficiently large $n$.
Indeed the fine height slopes converge uniformly to $g$ there on
the good events by the slope estimates in the full-sample proof,
and the square-root slopes converge uniformly to $g/\sqrt f$ there.
Thus $w(x)=O_x(1/r)$ and the multiplier tends to zero.
On $\{g=0\}$ the derivative $g'$ vanishes almost everywhere by
absolute continuity (at differentiability points accumulated by other
zeros, use difference quotients along those zeros). Dominated convergence
now proves the oscillation estimate on every sequence of good outcomes.
This completes the extension.

**Numerical check.** [bin_scale.R](../sim/bin_scale.R) replays the same
19,200 paired draws used by the two previous comparisons and checks
the resolution estimates against the saved results. The
[paired results](../sim/jh/bin_scale.csv) contain unscaled target-level
MISEs and Monte Carlo standard errors of the differences. They are
exploratory comparisons on the development targets.

See [the second-order analysis](second-order.md) for the optimal weight
in the continuous allocation problem under stronger regularity conditions.

## A single resolution-based weight

Without a boundary replacement, let $A=\int U$, $B=\max(1,A)$,
$V=(1-\eta)U+\eta B$. The final intensity is
$$
(1-\lambda)V+\lambda\int V
=(1-\eta)(1-\lambda)U+\eta B+\lambda(1-\eta)A.
$$
If $A\ge1$ this is one mixture with weight
$1-(1-\eta)(1-\lambda)$. If $0<A<1$ it is still a single mixture
after normalization, with uniform weight
$1-(1-\lambda)(1-\eta)A/[(1-\eta)A+\eta B]$.
The count depends only on the first mixing step. When $A=0$ the
shape is uniform. The nonlinear boundary decision can break the
equivalence since it compares a fitted slope to the stabilized intensity.

One alternative uses only $\eta=K/(K+r)$ and $\lambda=0$, where
$r=n^{1/3}$ and $K$ is the fine pilot resolution. In units of the
nominal count scale $r$, it assigns one unit of regularization weight
per fine pilot cell. Equivalently minimize
$r\|v-U\|_2^2+K\|v-B\|_2^2$ over nonnegative intensities before
the endpoint correction. The motivation is resolution: $r/K$ counts
nominal final bins per pilot cell, so the penalty odds are its reciprocal.
This is a design convention, not an estimate of the optimal odds.

### Extension of the full-sample proof

The [theorem](full-sample.md) remains true with its lower bound on
$\eta_n$ replaced by $\eta_n\gtrsim K/r$. Here is the extra argument.
Keep its high-probability events and notation. The geometric bounds
give mesh $h_*\lesssim1/(r\eta_n)=O(1/K)$ and
$Q\gtrsim\eta_n$. Intensity convergence and the run-count sampling
argument are unchanged. The latter does not use the maximum width.
Only the approximation proof needs replacing.

Write $g=f'$, and on each fine pilot cell let $D$ be the ordinary
empirical height difference times $K$ to one incident neighbor,
oriented left to right. The population version averages $g$ with
triangular weights on the two cells. Its pointwise error is bounded
by the oscillation of $g$ there. Cauchy-Schwarz and bounded overlap
give squared integrated error $O(K^{-2}\|g'\|_2^2)$. The uniform
sampling error is $O(\sqrt{K^3\log n/n})$ by the same Bernstein
event as in the original proof. The square-root difference identity
and bounded pilot heights give $|D|^2\lesssim U^3+K^3/n$.
Consequently $|g|\le C U^{3/2}+e$ where $e\ge0$ and
$\|e\|_2^2=O(K^{-2}\log n)$.

Let $P$ average over the final bins and let $b$ be the oscillation
of $g$ on each such bin. Then $\|b\|_2^2\le h_*^2\|g'\|_2^2$.
For $x,y$ in one final bin, bound $|g(x)|$ by $|g(y)|+b(x)$,
raise to power $2/3$ and average over $y$. Cubing and using Jensen
gives $g^2\lesssim (PU)^3+P(e^2)+b^2$. The endpoint correction
stays above a constant times the original intensity everywhere, so
$Q\gtrsim PU+\eta_n$. Thus
$$
g^2/Q^2\lesssim PU+\eta_n^{-2}(P(e^2)+b^2).
$$
The first term converges in spatial $L^1$ to the oracle intensity by
contraction and vanishing mesh. The second has integral
$O(K^{-2}\eta_n^{-2}\log n)=o(1)$ since $r\asymp K^{5/3}$.
This gives uniform integrability, including across pilot boundaries.
For the line approximation use the left derivative value on each
bin as slope. The error in scaled norm, including replacement of
the slope by $g$, is bounded by $C\|b/Q\|_2=o(1)$ by the same estimate.
This completes the extension for deterministic weights. The separate
data-driven selection proposition below retains its logarithmic floor.

### Numerical check

[single.R](../sim/single.R) replays the 19,200 samples of
the spacing experiment. See [paired comparisons](../sim/jh/single.csv).
Scheduled uses both the log floor and 200/(200+n). Log-only drops
the second step. Single uses the resolution rule alone. The standard
errors are paired against scheduled. These comparisons are exploratory.

There are two decisions in [the full-sample rule](full-sample.md).
The floor $\eta_n$ acts on the intensity, so it can affect the bin
count. The final mixing weight $\lambda_n$ acts on the normalized
density and preserves the count. This note keeps the pilot unchanged.

## A noise-based choice

Set $\eta_n=1/\log(en)$ for $n\ge3$. This satisfies the proof's
asymptotic floor condition and removes the persistent first-order
distortion of a fixed 15% mixture. It is a sufficient schedule, not
a derived optimum. Write $p$ for the normalized corrected intensity.

For $K$ fine pilot cells, a first-order Taylor expansion of the square
root at two positive neighboring population heights gives the
linearized variance of the square-root slope
$$
\frac{K^3}{n}
\left[2-(\sqrt{p_{j+1}}-\sqrt{p_j})^2\right],
$$
where $p_j$ here denotes a population **observation** probability.
Indeed the linearized count-proportion contrast has coefficients
$K^{3/2}(-1/\sqrt{p_j},1/\sqrt{p_{j+1}})$ and the multinomial
covariance subtracts the square of their weighted mean.
This ignores the pseudocount and is only a noise scale at sparse
cells. The pilot already subtracts the nominal level $2K^3/n$ from
squared slopes. Since $q^3=S^2/6$ in the population formula, the
nominal noise contribution in cubic intensity units is $d=K^3/(3n)$.

Consider the following quadratic criterion over probability densities
$u$ on the unit interval, using the uniform density as reference:
$$
\|u-p\|_2^2+d\|u-1\|_2^2.
$$
Completing the square yields the unique minimizer
$$
u=(1-\lambda)p+\lambda,\qquad \lambda=\frac{K^3}{K^3+3n}.
$$
Both terms are finite even with the linear endpoint correction,
whose worst singularity is proportional to $x^{-1/3}$.
The unit reference scale is a modeling choice. This is not a calculation
of the actual variance of $p$ or a claim of optimal MISE. The weight
is $O(n^{-2/5})$, so the full-sample theorem gives sharp efficiency.

A Beta prior on an interpolation weight alone specifies no likelihood.
A Dirichlet prior on equal-width cell probabilities regularizes the
observation density, a different target. One could instead add a
uniform pseudomass to the knot measure, producing exactly the mixture
above after normalization. Calling this a posterior would require a
sampling model for knot observations.

## A second option with a risk guarantee

For each candidate partition $P$ minimize
$$
D(P)=-\|\hat f_P\|_2^2+\frac2n\widehat V(P),\qquad
\widehat V(P)=\sum_{I\in P}\frac{N_I}{n|I|}.
$$
The first term is the empirical least-squares contrast at the histogram.
The penalty estimates twice the leading fixed-grid variance. It does
not claim exact unbiasedness for a selected partition.

**Proposition.** Under the full-sample theorem's assumptions with
$\eta_n=1/\log(en)$, minimizing $D$ over any finite set of mixing weights
in $[0,1]$ containing zero attains the same sharp risk constant as
the unshrunk candidate. Use a deterministic tie rule. This is a written
proof for exact quantiles.

**Proof.** Use $r=n^{1/3}$, empirical measure $\mathbb P_n$ and
$\nu_n=\mathbb P_n-\mathbb P$. On the good pilot events all candidates
have the same $O(r)$ bins, mesh $h=O(\log n/r)$, minimum width
$w\gtrsim n^{-7/10}$ and at most
$k=O(K+1+rK^{-1/3})$ equal-width runs. Indeed mixing with the constant
preserves the floor, and endpoint mass increases by at most $O(1/K)$.
These bounds hold even for weight one.

With $P f$ denoting bin averages, direct expansion gives
$$
D(P)+\|f\|_2^2+2\nu_n f-\|\hat f_P-f\|_2^2
=-2\nu_n(P f-f)+2(\widehat V(P)-S(P))/n,
$$
where $S(P)=n\|\hat f_P-Pf\|_2^2$. The
[uniform sampling theorem](uniform-sampling.md) gives
$S(P)=V(P)+o(r)$ uniformly with polynomially small failure probability.

For completeness, snap the knots at resolution $n^{-6}$.
Each elementary grid interval has at most five observations with
failure probability $O(n^{-24})$ by a binomial union bound.
Uniformly over grid intervals of length at least $w/2$, Bernstein
and a union bound give errors in empirical average heights of order
$\sqrt{\log n/(nw)}+\log n/(nw)=o(1)$. Moving each endpoint back
changes counts by $O(1)$ and lengths by $O(n^{-6})$, so
$\widehat V(P)=V(P)+o(r)$ uniformly.

By the run count in Corollary 2, rounded partitions have log cardinality
$O(k\log n)$. For any rounded partition $R$, $\|Rf-f\|_\infty=O(h)$
by Lipschitz continuity. Hoeffding and a union bound imply
$$
\sup_R|\nu_n(Rf-f)|=O(h\sqrt{k\log n/n})=o(r^{-2}).
$$
Off the boundary strips corresponding averages differ by $O(n^{-6})$
by coupling uniform points at the same relative bin location. On the
strips they differ by $O(h)$ and the total empirical plus population
mass there is $O(r/n+rn^{-6})$. This proves the same bound before
rounding. Choose all tail probabilities $O(n^{-10})$ or smaller.

Thus minimizing $D$ minimizes the realized loss up to $o(r^{-2})$
uniformly, since the other terms are common. Comparison to weight zero
gives the sharp upper bound after taking expectations. For the lower
bound the same uniform sampling theorem compares the selected loss in
expectation to the expected deterministic risk of the selected grid,
bounded below by the infimum over deterministic grids. Polynomial
width bounds handle bad events as in the full-sample proof. Apply
the [deterministic oracle theorem](optimal-placement.md). This result
concerns risk and does not require the selected weight to tend to zero.

## Paired comparison

Run [spacing_run.R](../sim/spacing_run.R) from the project root with Rscript.
The [size summary](../sim/jh/spacing_sizes.csv) and [per-target data](../sim/jh/spacing.csv)
use 200 common draws for each of the 96 Jones–Henderson settings.
Original uses 0.15 and 200/(200+n). All other variants use the logarithmic
floor. Scheduled retains 200/(200+n), selected minimizes the score over
0, 0.2, ..., 1, raw uses zero, regular uses one, and noise uses the cubic
noise rule. The lambda column is the selected weight averaged over draws.
Delta and se concern selected minus scheduled. The noise rule was added
after inspecting the selector comparison and replayed on the same draws.

The penalized selector won only three comparisons against scheduled.
The noise weight helped on several simple targets but raised JH13 error
by about 29% at n=1000. The scheduled comparator uses a
half-shrinkage calibration at n=200. Equivalently minimize the quadratic
criterion with d=200/n. The penalty strength is a tuning choice, not a
universal optimal constant. Simulation defaults are unchanged.
