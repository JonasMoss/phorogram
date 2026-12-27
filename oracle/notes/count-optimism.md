# AIC for irregular histograms and the cube root information criterion

For a fixed number of bins the cube root information criterion (CIC)
charges **four times the leading excess risk** under the smoothness and
identification conditions of section 2.
There are two ways to compute the correction. The limiting Brownian maximum
has a fast recursion. A paired subsample estimate avoids estimating the
density derivative. Neither justifies extrapolating a fixed-count formula
to the counts used for density estimation.

For growing counts we give a different route. In the local Brownian
experiment a supporting price lets us read both risk and optimism from
the existing penalised problem. The key step is to attain the
training value at an exact count. Section 5 gives a block argument for
interior count densities supported by a positive price.

*No human has read this version. All **Paper** arguments below are drafts
without an AI referee. The literature check is incomplete. Build the Lean
results with* `lake build HistogramAIC` *from the repository root.*

## 1. Three problems with different targets

Let $X_1,\ldots,X_n$ be iid with density $f$ on $[0,1]$, law $P$ and
empirical law $P_n$. Partition the interval by $0=t_0<\cdots<t_k=1$,
with widths $\ell_j=t_j-t_{j-1}\ge w$. Use left-closed bins and include
1 in the last one. A histogram with masses $v_j$ has heights $v_j/\ell_j$.
Write $R$ for $R_n$ with $P$ in place of $P_n$.

| Fit | Training contrast per observation $R_n(g)$ | Loss $R(g)-R(f)$ |
|---|---|---|
| Least squares | $\int g^2-2P_ng$ | $\int(g-f)^2$ |
| Likelihood | $-P_n\log g$ | $\mathrm{KL}(f\Vert g)$ |

The [repository price convention](../entries/width-and-price.md) uses
twice the likelihood contrast. The [MSc thesis](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/JonasMaster.lyx#L34596-L34890)
maximises rewards. It treats **four** CICs, crossing these two contrasts
with estimated masses $v_j=P_n(I_j)$ or prespecified positive masses
summing to one. In the second case only cuts are fitted. Equal masses are
a special case. We use minimisation and ordinary empirical scores throughout.

Let $\hat g_k$ be the fitted histogram, $g_k^*$ the population minimiser
and $L_k=R(\hat g_k)-R(f)$. Include the width and scoring convention in the
definition of each candidate.

1. **Estimating risk.** For each $k$ estimate the optimism
   $O_n(k,w)=E[R(\hat g_k)-R_n(\hat g_k)]$. Adding it to the training
   contrast estimates $E L_k$ up to $R(f)$. This is the AIC question.
2. **Choosing a count.** Compare $E L_{\hat k}$ both with $\min_k E L_k$
   and with the stronger $E\min_k L_k$. The second lets truth choose
   among the fitted histograms on this sample. The [partition oracle](../entries/oracle-loss.md)
   can also move the cuts using truth. Pointwise unbiasedness does not
   control the regret of minimising a random criterion.
3. **Choosing the search space.** Varying $w$ or charging for the positions
   of cuts can change the fit even at fixed $k$. For likelihood a constant
   price per bin leaves that fit unchanged. The usual weighted least-squares
   price in this repository can change it.

**Paper.** For any deterministic reference $g_k^*$ and finite expectations put
$$
 A_n=R(\hat g_k)-R(g_k^*),\qquad
 B_n=R_n(g_k^*)-R_n(\hat g_k).
$$
Then $O_n=E(A_n+B_n)$ by unbiasedness at the reference. For fixed cuts and
empirical heights, least-squares optimism is exactly
$2\sum_j p_j(1-p_j)/(n\ell_j)$ with $p_j=P(I_j)$ by binomial variances.
It is generally wrong to treat the selected cuts as predetermined.

The analogy with a jump information criterion is to evaluate the **noise at
the selected point** of the local optimisation. In a change-point problem
with displacement $1/n$ and linear population loss the gain can be order
one on the total scale. Here quadratic loss and $n^{-1/3}$ displacement
give order $n^{1/3}$ on that scale. The multiplier below uses Brownian
scaling and quadratic curvature. A jump limit would need its own calculation.

## 2. Fixed count and a width floor with slack

**Paper.** Fix $k\ge2$, $0<w<1/k$ and $f$ positive and $C^1$ on $[0,1]$.
Use either mass rule above. Keep any prespecified masses fixed across
sample sizes. For each cut vector $t$ let $g_t$ use population masses
(or the prescribed ones), and $g_{n,t}$ use the corresponding sample rule.
Assume that $M(t)=R(g_t)$ has a unique minimiser $t^*$ with all widths
strictly above $w$, positive definite Hessian $H$, and distinct neighbouring
heights $c_j=g_{t^*}|_{I_j}$. Take a measurable fit within deterministic
$o(n^{-2/3})$ of the infimum of the raw training contrast. For likelihood
with empirical masses score the raw fit after mixing with uniform mass
$1/n$ on **both** training and test data. This avoids infinite forward KL
on rare empty bins. We use $n\ge2$.

Set $Q(u)=u^\top Hu/2$ and
$$
 W_\sigma(u)=\sum_{j=1}^{k-1}\sigma_j W_j(u_j),\qquad
 \sigma_j=\sqrt{f(t_j^*)}
 \begin{cases}
 2|c_{j+1}-c_j| & \text{least squares},\\
 |\log c_{j+1}-\log c_j| & \text{likelihood}.
 \end{cases}
$$
Use independent two-sided standard Brownian motions. Define
$C=E\sup_u\{W_\sigma(u)-Q(u)\}$. The proposed fixed-count result is
$$
 n^{2/3}(E A_n,E B_n,O_n)\ \longrightarrow\
 (C/3,C,4C/3).
$$
Thus minimise $R_n(\hat g_k)+4\widehat C_k/(3n^{2/3})$.
For an integrable limiting maximiser $Z$ with finite expected quadratic
cost this agrees with the thesis expression $E W_\sigma(Z)$. Indeed
$E\sup(W_\sigma-aQ)=a^{-1/3}C$ by $u=a^{-2/3}v$.
Testing $Z$ at every $a>0$ gives a supporting line of slope $-E Q(Z)$
at 1, hence $E Q(Z)=C/3$. The fixed-count proof below avoids any
uniqueness or moment transfer for selected locations.

### Proof via expected minimum values

**Lean, conditional.** [cube_root_correction](../lean/HistogramAIC/Calibration.lean)
takes scaled expected excess $A$, improvement $B$, and expected tilted
minima $F_n(q)$. It assumes for $|q|\le1/2$
$$
 F_n(0)\le -B\le F_n(0)+d_n,\qquad F_n(q)\le -B+qA,\qquad
 d_n\to0,\qquad F_n(q)\to-C(1+q)^{-1/3}.
$$
Then $A\to C/3$, $B\to C$ and $A+B\to4C/3$. Two secants at zero
squeeze the slope. This reuses [the price argument](../lean/Penalised/Secant.lean).
The following verification of the expected-value hypothesis is on paper.

**Paper.** Write $A_n(t),B_n(t)$ for the same comparisons using $g_{n,t}$
with the stated scoring convention and reference $g_{t^*}$. Take
$$
 F_n(q)=E\inf_t n^{2/3}\{-B_n(t)+qA_n(t)\}.
$$
The selected fit gives the upper tests in the Lean statement with
$A=n^{2/3}EA_n$, $B=n^{2/3}EB_n$. Uniform mixing raises raw training
negative log likelihood by at most $-\log(1-1/n)$, since it preserves
at least $1-1/n$ of every occupied height. Raw empirical heights minimise
that contrast at fixed cuts. Thus the expected scaled shortfall tends
to zero. Infima may use the finitely many count allocations, closing
their feasible cut sets from within by positive rational slack on strict
faces, as in [the measurable fit argument](h1-fixed-width.md).

Put $\Delta(t)=M(t)-M(t^*)$, $e_n=\sup_x|(P_n-P)[0,x)|$ and
$s_t=-2g_t$ or $-\log g_t$. Uniformly over feasible cuts,
$$
 A_n(t)=\Delta(t)+O((e_n+1/n)^2),\qquad
 -B_n(t)=\Delta(t)+(P_n-P)(s_t-s_{t^*})+O((e_n+1/n)^2)
$$
on $2e_n<w\min f/2$. Indeed empirical masses differ by at most $2e_n$.
The deterministic heights minimise population contrast at fixed cuts,
so the first variation in a mass perturbation of sum zero vanishes.
For the sample expansion use the same Taylor bound plus the product
of mass and empirical errors. All heights stay in a fixed positive
compact interval there. With prescribed masses the remainders vanish.
The exceptional event has exponentially small probability by DKW and
the scored contrasts are $O(1+\log n)$ everywhere. Thus the uniform
scaled remainder tends to zero in every fixed finite moment.

Here are details for passing the infimum through the limit. Write
$G_n(x)=(P_n-P)[0,x)$, $r=\|t-t^*\|_\infty$. Telescoping the bin
scores gives a sum of the fixed jumps times
$G_n(t_j)-G_n(t_j^*)$, plus $O(r e_n)$ since the heights and scores
are Lipschitz. The [KMT coupling](../../vendor/kmt/README.md) replaces
$G_n(x)$ by $n^{-1/2}$ times a bridge at $F(x)=P[0,x]$, with uniform
error $O_{L^m}(\log(n)/n)$ for every fixed finite $m\ge1$. Continuity
and one-sided limits cover strict cuts. For $t=t^*+n^{-1/3}u$ on a
fixed box the bridge's linear term disappears after scaling. The remaining
Brownian increments lie in disjoint neighbourhoods, with time changes
$n^{1/3}(F(t_j)-F(t_j^*))\to f(t_j^*)u_j$ uniformly. Scaling and continuity
give the local limit $(1+q)Q-W_\sigma$ in the uniform topology, signs
absorbed by symmetry.

For a ball $r\le R n^{-1/3}$, $R\ge1$, the supremum of the absolute
scaled noise has $L^m$ norm at most $K_m\sqrt R$ up to the diameter
of the scaled domain. This follows from the Brownian maximal inequality
on the two sides of each cut, and $R n^{-1/6}=O(\sqrt R)$ for the
coefficient and bridge errors. Compactness, uniqueness and curvature
give $\Delta\ge c r^2$ globally for some $c>0$. On a shell $R$ to $2R$
the positive improvement above zero is therefore bounded by
$(U_{2R}-cR^2/2)_+$ apart from the single uniform remainder, with
$\|U_{2R}\|_m\le K_m\sqrt{2R}$. Its expectation is $O(R^{2-3m/2})$
by the moment bound. Summing over dyadic shells controls the tails
uniformly, and the same estimate holds for the limit. The value at
$t^*$ is zero up to the remainder. This proves convergence of expected
minima, with the claimed constant by Brownian scaling.

The same comparison against $t^*$ bounds the probability of selecting
a shell by $O_m(R^{-3m/2})$ using the remainder's bounded moments.
Taking $m$ arbitrarily large gives bounded moments of every fixed order
for $n^{1/3}r$ at the fit and for $n^{2/3}A_n,n^{2/3}B_n$ (use
Cauchy–Schwarz on each shell). These bounds use fixed $k,w$ throughout.

**Conjecture.** The associated joint parameter limit is
$n^{1/3}(\hat t-t^*,\hat c-c)\Rightarrow (Z,Dc(t^*)Z)$.
This needs a unique limiting argmax or a tie argument. At fixed cuts
the empirical height error is only $O_P(n^{-1/2})$. The derivative here
is of the deterministic height map, which differs between mass rules.

## 3. Estimating the correction from the observations

**Lean.** [overlap](../lean/HistogramAIC/Calibration.lean) treats an
arbitrary training block, an independent nonempty iid validation block
and integrable training and validation scores (integrable per-point
score for almost every training block). If $r=b/n$ and $S$ is a uniform
size-$b$ subsample without replacement, independent of the iid data,
exchangeability gives the same block experiment. With the **same**
fit in both terms and a contrast affine in the empirical measure,
$$
 E[R_n(\hat g_S)-R_S(\hat g_S)]=(1-r)O_b(k,w).
$$
Indeed the full score mixes training and validation with weights $r,1-r$.
Lean proves the product-block identity. The reduction by exchangeability
is the usual iid reordering.

**Paper.** The [archived implementation](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/OppgaveR/cicBias.R#L79-L87)
uses this comparison in reward units, by default with a half sample.
When $O_n\sim D n^{-\alpha}$ at the same fixed candidate, the ratio of
the unadjusted mean to the target tends to $(1-r)r^{-\alpha}$ for a
limiting fraction $0<r<1$. At half size this is 1 for $\alpha=1$ and
$2^{-1/3}\approx0.794$ for $\alpha=2/3$. Multiply by $r^{2/3}/(1-r)$
in the latter regime. This corrects a mean, without guaranteeing
concentration. The archived [score function](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/OppgaveR/histogram_base.R#L66-L86)
also transfers $1/m$ mass from the first to last bin when evaluating
on $m$ observations. For a fixed histogram this adds $(d_k-d_1)/m$
to its reward, with $d_j=\log c_j$ or $2c_j$. Undo this term to use
the exact identity. Its size is lower order for bounded endpoint scores
at fixed count. The calculation alone cannot diagnose the historical
simulation results.

### A paired estimator

**Lean.** Let $R_X(g_Y)$ denote the contrast on block $X$ of the fit
learned from $Y$. For independent identically distributed blocks of size $b$ use
$$
 U_b=\tfrac12\{R_Y(g_X)-R_X(g_X)+R_X(g_Y)-R_Y(g_Y)\}.
$$
[paired_mean and paired_center](../lean/HistogramAIC/Pairs.lean) give
$E U_b=O_b$ under integrability and exact cancellation of any reference
score depending only on the evaluation block. [replicas_mse](../lean/HistogramAIC/Pairs.lean)
gives mean squared error about the mean of $\operatorname{Var}(V)/m$
for the average of $m>0$ independent copies of any square-integrable $V$.

**Paper.** Under section 2's assumptions, split the sample into
$m=\lfloor n/(2b)\rfloor$ independent pairs with $b\to\infty$, $b/n\to0$.
Refit at the same $k,w$ and use
$$
 \widehat O_n=(b/n)^{2/3}\frac1m\sum_{i=1}^m U_{b,i}.
$$
Then $n^{2/3}(\widehat O_n-O_n)\to0$ in mean square. Indeed the bias
claim follows from the common limit. To bound the variance, subtract the
reference $g^*_k$ in each score. The training terms are covered by the
moment bounds above. The independent test term conditional on $X$ has
mean $A_b(X)$ and variance at most
$P(s_{g_X}-s_{g^*_k})^2/b$, where $s_g=-2g$ or $-\log g$.
On the good event the numerator is $O(r_X+r_X^2+e_b^2+b^{-2})$ with
$r_X$ the largest cut displacement. The changed intervals have total
length $O(r_X)$ and elsewhere heights change by $O(r_X+e_b+1/b)$.
On the exceptional event use the logarithmic bound. Thus $b^{2/3}U_b$
has bounded second moment. Pairing removes the larger root-$b$ fluctuation
of the reference. The pairs need only be independent of each other.
The final full-sample fit can reuse their observations.

## 4. Computing the Brownian constant

**Paper.** Each population bin contributes a function of two consecutive
endpoints. For both mass rules the Hessian is tridiagonal. On an ordered
grid of $M$ possible displacements per cut, initialise
$V_1(x)=\sigma_1W_1(x)-H_{11}x^2/2$. For $2\le j<k$ use
$$
 V_j(x)=\sigma_j W_j(x)-H_{jj}x^2/2+
 \max_y\{V_{j-1}(y)-H_{j-1,j}yx\}.
$$
Finally take $\max V_{k-1}$. Induction over the last cut proves the
recursion. The inner maximum is the upper envelope of lines with
ordered slopes (reverse if needed). Drop dominated lines at the back,
then advance through breakpoints in query order. Each line enters and
leaves at most once. Handle equal slopes by retaining the largest intercept.
This costs $O(kM)$ operations and $O(M)$ working space for the value
given rows in sequence. It addresses the $M^{k-1}$ obstacle discussed
in the thesis. Grid error, truncation, and estimation of $H,\sigma$ remain.

For $f(x)=1+a(2x-1)$ with $0<a<1$, least squares and empirical masses,
projection error is $a^2\sum \ell_j^3/3$ by direct integration. The
optimum is equally spaced if $w<1/k$. Setting $u_0=u_k=0$ gives
$$
 Q(u)=\frac{a^2}{k}\sum_{j=1}^k(u_j-u_{j-1})^2,\qquad
 \sigma_j=\frac{4a}{k}\sqrt{f(j/k)}.
$$
For $k=2$ the maximiser is distributed as $(2/a)^{2/3}\xi$,
$\xi=\arg\max_s\{W(s)-s^2\}$. Hence $C/3=2^{4/3}a^{2/3}E\xi^2$.

**Simulation.** [Code](../sim/cic/linear.cpp) and [output](../sim/cic/linear.txt)
for $a=0.8$. Compile with `g++ -O3 -std=c++17 oracle/sim/cic/linear.cpp -o /tmp/cic`
and run `/tmp/cic`. The code checks 100 small grids against exhaustive search.
For two bins, $w=0.1$, the finite-sample calculation checks both one-sided
limits at every observation and the width boundaries. The reward is convex
between observations. A one-sided optimum denotes the limiting fit and
training score from that side. Entries are scaled by $n^{2/3}$, with
4,000 independent repetitions per row.

| $n$ | Mean excess | Mean improvement | Sum (Monte Carlo SE) | Improvement / excess |
|---:|---:|---:|---:|---:|
| 250 | 0.846 | 1.823 | 2.668 (0.027) | 2.16 |
| 2,000 | 0.638 | 1.730 | 2.367 (0.023) | 2.71 |
| 16,000 | 0.601 | 1.727 | 2.328 (0.023) | 2.88 |

The predicted ratio is 3. On $[-8k,8k]$ with mesh $1/512$, the estimated
grid maxima $C$ are 1.659, 2.922 and 3.921 for $k=2,4,8$.
Coarsening the mesh by four on the same paths lowers them by 0.041,
0.061 and 0.069. These are biased approximations to continuum values.
No fitted pilot enters the experiment.

## 5. Growing counts in the local Brownian experiment

In the linear example neighbouring population heights differ by $2a/k$,
while the height noise at fixed cuts is of order $\sqrt{k/n}$. At
$k\asymp n^{1/3}$ fixed-cut estimation, approximation and the putative
split correction can all matter. Independent single-cut limits ignore
both shared observations and the coupling in $Q$.

Use the [local model](fixed-relative-width.md) on $[0,T]$ for integer
$T$, minimum width one, and $dY=\theta x\,dx+dW$ for fixed real slope
$\theta$. The fitted height on $I$ is $Y(I)/|I|$ in increment notation.
Write
$$
 B=\theta^2\sum_I |I|^3/12,\quad N=\sum_I W(I)^2/|I|,\quad
 X=\theta\sum_I\int_I(x-\operatorname{mid}I)\,dW(x).
$$
Use integration by parts on each interval. Define training cost relative
to truth $S=B-N+2X$ and test loss $D=B+N$. For each feasible ordinary
count $m$ minimise $S$ over partitions of that count. Denote the resulting
values by $S_{T,m},D_{T,m}$ using measurable ties. Put
$$
 H(p,q)=\lim_{T\to\infty} T^{-1} E\min_\pi\{S+p|\pi|+qD\},\qquad
 C(p)=\partial_q H(p,0).
$$
Here $|\pi|$ counts bins. The dependence on $\theta$ is suppressed.
To translate the unit-slope, width-$\delta$ formulation to these units,
set $x=\delta u$ and divide the cumulative observation by $\sqrt\delta$.
Then $\theta=\delta^{3/2}$, $T$ is the old length divided by $\delta$,
and the total loss is unchanged. A count density per original length
becomes $\delta$ times that density.
For $p\ge0$ the [mean limit](../lean/Penalised/Mean.lean) and
[derivative at zero](../lean/Penalised/BrownianPeak.lean) are available.
Price is per ordinary bin in this homogeneous experiment.

**Lean.** [free_optimism](../lean/HistogramAIC.lean) gives limiting mean
optimism per length $C(0)-H(0,0)$ for any almost surely optimal unpriced
fit with free count. This is a baseline for the cost of the whole search.

**Lean, conditional.** [count_optimism and risk_of_mean_recovery](../lean/HistogramAIC.lean)
apply to tilings with integrable training and test costs. For $m_T/T\to z$,
if $p\ge0$ and $E S_{T,m_T}/T\to H(p,0)-pz$, then
$$
 E D_{T,m_T}/T\to C(p),\qquad
 E(D_{T,m_T}-S_{T,m_T})/T\to C(p)-H(p,0)+pz.
$$
Indeed adding back the price makes the mean gap $o(T)$. Test the selected
partition at both signs of $q$ in the **unconstrained** minimum.
The existing derivative squeezes the expected loss. This avoids a
differentiability hypothesis on any constrained value.

### Recovering the training cost with an exact count

**Paper.** Fix $0<z<1$ for which some $p>0$ supports $z$, meaning
$$
 H(s,0)\le H(p,0)+(s-p)z\qquad(s\ge0).
$$
For any deterministic feasible $m_T/T\to z$ the training hypothesis
above holds. Both normalised costs also converge almost surely to their
respective constants on one Brownian path. We allow a deterministic
$o(T)$ shortfall in the fixed-count training cost. The proof below uses
positive prices on both sides of $p$.

1. **Lower bound and integrability.** On integer horizons the priced
   minimum divided by $T$ converges almost surely to $H(p,q)$ by Kingman's
   theorem for stationary subadditive costs. The integer shift on Brownian
   increments is ergodic. Concatenation is feasible, and subtracting an
   affine trend from the cumulative signal on a shifted block leaves the
   relative costs invariant when the deterministic slope is recentered.
   For $|q|\le1/2$ the [coercive bound](../lean/Penalised/Coercive.lean)
   bounds cost below by $D/4$ minus a constant times the sum of squared
   unit-window Brownian oscillations. The upper bound uses twice the bias,
   the price and the same oscillation sum. These give integrable bounds
   by equal-bin comparison. In particular $S_{T,m_T}/T$ has lower limit
   at least $H(p,0)-pz$. For $m/T$ in a compact subset of $(0,1)$,
   equal bins have bounded length, so the supremum of $|S_{T,m}|/T$
   and $D_{T,m}/T$ there has bounded second moment, uniformly in $T$.
2. **Bracket the count.** On a fixed integer block of length $M$ take
   optimal rules at $p-\epsilon,p+\epsilon$ with $0<\epsilon<p$.
   Measurable choices exist by compactness of the finite union of cut
   simplices and continuity in cuts and path. Let $h_M(s)$ be the mean
   minimum per length at price $s$, tilt zero, and $z_-,z_+$ the two
   expected counts per length. Testing each at $p$ gives
   $$
     z_-\ge [h_M(p)-h_M(p-\epsilon)]/\epsilon,\qquad
     z_+\le [h_M(p+\epsilon)-h_M(p)]/\epsilon .
   $$
   For fixed $\epsilon$ the first lower bound tends to a number at least
   $z$ and the second upper bound to one at most $z$. Thus a deterministic
   mixture can get arbitrarily close to $z$ by choosing $M$ large.
   Both rules have expected cost at $p$ per length at most
   $h_M(p)+2\epsilon$, since counts never exceed length.
3. **Reserve room to finish.** Fix $0<\eta<1/2$. Make the mixture error
   less than $\eta\min(z,1-z)/8$ and $|h_M(p)-H(p,0)|<\epsilon$.
   Tile the first $\lfloor(1-\eta)T/M\rfloor$ blocks by the two rules
   in deterministic proportions rounded to whole blocks, first one rule
   then the other. The strong law applied to both sequences on the same
   blocks gives the required proportions of costs and counts, by subtraction
   of prefix sums. The remaining length $r_T\sim\eta T$ then needs a number
   of bins between $zr_T/2$ and $(1+z)r_T/2$ eventually almost surely.
   Fill it with exactly that number of equal bins. They have lengths at
   most $2/z$. Even though their count is random, the pathwise upper
   bound in step 1 on this final interval costs $O_{z,\theta,p}(\eta T)$
   almost surely in the limit, by subtracting prefix sums of squared
   oscillations. This comparison needs no control of a failure event
   in expectation.
4. **Pass to loss.** Let $\epsilon,\eta$ decrease along countable
   sequences. The upper bound matches step 1. Apply the same lower
   comparison at rational tilts tending to zero from both sides to squeeze
   $D_{T,m_T}/T$ to $C(p)$. Uniform integrability from step 1 gives the
   expected limits. In particular if two positive prices support the
   same $z$, they give the same loss there.

**Paper.** This range is nonempty for $\theta\ne0$. The lower bound
$B/T\ge\theta^2/(12(m/T)^2)$ and coercivity give
$H(p,0)\ge c_\theta p^{2/3}-O(1)$ by minimising over counts.
Equal bins of length comparable to $p^{1/3}$ give $H(p,0)=O_\theta(p^{2/3})$
as $p\to\infty$. Thus for every sufficiently small positive $z$ the
continuous function $H(p,0)-pz$ attains its maximum at a positive finite
price. Continuity follows from the count bound. The scale $p$ here is
local and is unrelated to the price divided by a logarithm at fast widths.

### What this gives for selection

**Paper.** On a compact interval $K\subset(0,1)$ all of whose points
have a positive supporting price, define $s(z)=H(p,0)-pz$ and
$d(z)=C(p)$ using any such price. Both curves are continuous on $K$
and the two realised curves converge uniformly almost surely and in
mean there. To see this, at each $z$ and fixed tolerance, first choose
two small fixed tilts giving accurate secants. Choose the allowed training
error small compared to the tilt magnitudes. The lower bounds and the
block construction above work simultaneously for **every** count with
$m/T$ in a sufficiently small neighbourhood of $z$. Indeed only the
reserve calculation and $pm/T$ change, and both have slack. The secants
then place all their losses near $d(z)$. Passing to deterministic sequences
at neighbouring points gives continuity. A finite subcover for each of
countably many tolerances proves uniformity, with step 1 giving convergence
in mean.

Consequently, **restricted to these counts**, the best deterministic
count and the best realised count have the same leading risk per length
$\min_K d$ for a nondegenerate interval. Minimising
$S_{T,m}/T+d(m/T)-s(m/T)$ achieves it as well. Indeed the corrected
curve differs from the realised loss curve by a uniformly vanishing
error, so regret is at most twice that error. A uniformly consistent
estimated correction would work under the corresponding moment control.
This is an oracle calibration in a homogeneous Brownian experiment.
We have not located the unrestricted minimiser.

## 6. Remaining problems for samples

* **Conjecture.** For $n^{1/3}w\to c>0$, seek joint limits of
  $n^{2/3}L_k$ and $n^{2/3}[R_n(\hat g_k)-R_n(f)]$ at $k/n^{1/3}\to z$
  with $0<cz<1$. Subtracting the common random reference matters.
  Use [the existing rate and local reduction](fixed-relative-width.md)
  and [the fixed-price law](h1-fixed-width.md). Allocate an ordinary
  count across regions. In least squares an ordinary price becomes
  position dependent after local normalisation. The [fixed-price MISE
  theorem](../lean/Penalised/EdgeLimit.lean) does not itself give this
  count curve. Address zero or negative supporting prices and endpoints
  before minimising over all counts.
* **Conjecture.** For subsamples in this regime try
  $k_b\approx k(b/n)^{1/3}$ and $w_b\approx w(n/b)^{1/3}$, preserving
  the two scaled parameters. Scoring on fresh data is feasible. Prove
  uniformity in the count and variance control for the scaled pairs.
  In the sparse regime ask how far the fixed-count factor four survives
  as $k\to\infty$, $k^3/n\to0$. The common factor $1/k$ in the linear
  example cancels from the argmax, but long collective movements can
  be cheap, so a scale comparison alone cannot settle this.
* **Paper.** At much smaller widths the [Brownian count oracle](least-squares-count.md)
  incurs a logarithmic cost even with perfect count selection (AI-refereed
  paper argument in that note). The [sample count curve](unified-fit-loss.md)
  for polynomial widths $w=n^{-\beta}$, $1/3<\beta<1$, remains a
  **Conjecture** here. Its proposed scale is $(\Lambda/n)^{2/3}$ with
  $\Lambda=2\log(n^{-1/3}/w)$. See [Fit then count](fit-then-count.md)
  for the cusp in the proposed homogeneous curve. Convergence in
  probability alone would still leave expected optimism open.

### Suggested Lean milestones

Start with the fixed-count sample problem for $k=2$, least squares,
$f(x)=1/2+x$ and $w=1/10$. Here $t^*=1/2$, $H=1/2$ and $\sigma=1$.
The target for the expected tilt is the hypothesis of
[cube_root_correction](../lean/HistogramAIC/Calibration.lean). First
prove the uniform profile expansion by completing squares at each cut,
then the dyadic tail estimate using [the interval coupling](../lean/Penalised/FastKmtInterval.lean).
The other independent target is the zero-tilt mean upper bound in
section 5. Formalise the exact-count reserve construction first.
The existing count theorem then supplies the derivative step.

## Earlier work

The [MSc source](https://github.com/JonasMoss/cuberoot) credits Nils Lid
Hjort, *Model selection for cube root asymptotics* (2007), for the CIC
name and the fixed-mass likelihood version. See its
[bibliography](https://github.com/JonasMoss/cuberoot/blob/f58eb26569fa9c6d16ab049a6206d4ae55002de9/bib.bib#L394-L402).
Other starting points are Akaike's information criterion, Kim and Pollard's
*Cube Root Asymptotics* (1990), and Banerjee and McKeague's *Confidence
sets for split points in decision trees* (2007) for regression stumps.
The [search degrees of freedom note](search-df.md) gives a deletion
comparison for a different, piecewise affine estimator.
