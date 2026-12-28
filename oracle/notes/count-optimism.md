# AIC for irregular histograms and the cube root information criterion

For a fixed number of bins the cube root information criterion (CIC)
charges **four times the leading excess risk** under the smoothness and
identification conditions of section 2.
There are two ways to compute the correction. The limiting Brownian maximum
has a fast recursion. A paired subsample estimate avoids estimating the
density derivative. Neither justifies extrapolating a fixed-count formula
to the counts used for density estimation.

For two bins and the linear density, the expected risk and correction
are proved in Lean directly for iid data. Even **perfect CIC**, using
the exact expected optimism, can pay for a split the population does
not need. Section 2 gives the limiting regret for a fixed versus a free
split and explains why one versus two bins is an easier comparison.

**With growing counts, perfect CIC matches hindsight to first order**
in the least-squares setting of section 6. This is a paper proof for
strictly positive nonconstant $C^1$ densities, all feasible counts and
minimum width $w\to0$ with $n^{1/3}w$ tending to a positive constant
or to infinity. It uses exact expected optimism at each count. The
proof includes a limit formula at the maximum count. For the linear
density that count is [locally best](#does-perfect-cic-take-the-largest-count)
in the limit but loses for small positive width constants (Paper).
The Brownian derivative at signed prices and the final selection
bound are in Lean.

**One split suffices to estimate growing-count optimism** (Paper).
When $n^{1/3}w$ tends to a positive finite constant, rescale both the
width and the count on the two blocks. [The resulting CIC](#estimating-growing-count-optimism-from-one-sample)
matches hindsight to first order. Adding [equal grids](#comparing-with-equal-bins)
to the candidates gives the better of the two families to first order.

[Section 7](#7-perfect-cic-below-the-cube-root-width) extends the risk
comparison to much smaller widths, including $w=1/n$. The common
risk then pays for extreme counts. [Section 8](#8-the-threshold-for-perfect-cic)
gives the sharp threshold on paper. For $w=o(n^{-1/3})$, matching
hindsight in expected least-squares risk holds exactly when
$n^2w\to\infty$ under the hypotheses there. At $w=1/(100n^2)$
section 7 gives a finite-sample counterexample for the linear density.

**Likelihood behaves differently** (Paper). With uniform mixing
at weight $1/n$, [section 9](#9-likelihood-below-the-pair-scale)
gives a regime far below $n^{-2}$ where perfect CIC still matches
hindsight in forward KL.

*No human has read this version. Two independent AI referees reviewed
section 8 and the sparse cluster argument it uses at commit 6f737523.
Two more reviewed sections 6 and 7 at e63d59ff, one each, and found
no gap ([reports](../reviews/perfect-cic-referee.md)). The paper arguments
in sections 2 to 4 and the later one-sample and largest-count
arguments in section 6, as well as section 9, remain unrefereed drafts. The literature
check is incomplete. Build the Lean results with* `lake build HistogramAIC`
*from the repository root.*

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

**Paper.** The [fixed-bin notes](../note/fixed-bin/README.md) give the
[split and height limit](../note/fixed-bin/histogram-curvature.pdf) on
page 4 for a vanishing width floor.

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

**Lean.** [cube_root_correction](../lean/HistogramAIC/Calibration.lean)
takes scaled expected excess $A$, improvement $B$, and expected tilted
minima $F_n(q)$. It assumes for $|q|\le1/2$
$$
 F_n(0)\le -B\le F_n(0)+d_n,\qquad F_n(q)\le -B+qA,\qquad
 d_n\to0,\qquad F_n(q)\to-C(1+q)^{-1/3}.
$$
Then $A\to C/3$, $B\to C$ and $A+B\to4C/3$. Two secants at zero
squeeze the slope. This reuses [the price argument](../lean/Penalised/Secant.lean).
The general verification below is on paper. For the linear two-bin
case the hypothesis is proved in Lean further down.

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

### Two bins under iid sampling

**Lean.** For least squares, empirical heights, $f(x)=1/2+x$ and
$w=1/10$, [linear_cic and unconditional](../lean/HistogramAIC/Linear.lean)
prove all three limits above. Here $t^*=1/2$, the population heights
are $3/4,5/4$, and
$$
 M=\sup_{u\in\mathbb R}\{W(u)-u^2/4\},\qquad C=E M.
$$
[peak_int and constant_pos](../lean/HistogramAIC/Peak.lean) give
$0<C<\infty$. Thus [factor_four](../lean/HistogramAIC/Linear.lean)
gives $O_n/E A_n\to4$. The [fitting rule](../lean/HistogramAIC/Sample.lean)
allows any measurable rational cut within $1/(1+m)$ of the best **scaled**
training score, $m=n^{1/3}$.
One exists by taking the first acceptable cut in an enumeration.
[compete, mise and optimism_contrast](../lean/HistogramAIC/Contrast.lean)
show that the bound holds against **every real cut**, that
$m^2(\mathrm{MISE}-1/48)\to C/3$, and that the correction is exactly the
expected test minus training contrast for $n>0$. The strict left count
is locally constant from the left, even with ties. The rational lower
endpoint is included. This avoids requiring attainment at a discontinuity.

Here is how the proof controls the error in the Wiener approximation.
Write $F(t)=(t+t^2)/2$, $e_t=P_n[0,t)-F(t)$,
$h_t=e_t^2/[t(1-t)]$ and $\Delta_t=(t-1/2)^2/4$. Exactly,
$$
 A_n(t)=\Delta_t+h_t,\qquad
 B_n(t)=e_{1/2}-e_t-\Delta_t+h_t.
$$
The [tilted value theorem](../lean/HistogramAIC/Mean.lean) applies the
[empirical bridge coupling](../lean/HaarRisk/PaperKmt.lean) to the
difference of the two counts. DKW gives $E\sup_t m^2 h_t\le100/m$.
The [uniform comparison](../lean/HistogramAIC/Sandwich.lean) absorbs
the bridge correction into an arbitrarily small change of curvature
and an integrable error. More precisely, if $r_n\to0$ bounds the second
moment of the scaled coupling error, take
$\epsilon=\sqrt{|r_n|+1/m}$. The two bounding Gaussian problems have
curvatures $1+q\pm\epsilon$, with mean error at most $6\epsilon+200/m$.

The [Gaussian field identity](../lean/HistogramAIC/Clock.lean) uses the
exact clock $m(F(t)-F(1/2))$. At curvature $b>0$ the maximum has the law
of $b^{-1/3}$ times the maximum at curvature one with $m$ replaced
by $mb^{2/3}$. [window_mean](../lean/HistogramAIC/Window.lean) uses an
[integrable quadratic envelope](../lean/HistogramAIC/PathBound.lean)
on both half-lines. This gives convergence in mean before taking
secants. No finite-sample equality to a Wiener process is assumed.

### What perfect CIC selects

Use **perfect CIC** to mean minimisation of $R_n(\hat g_i)+O_n(i)$ with
the exact deterministic expectation for each candidate. **Hindsight**
minimises the realised loss of the same fitted candidates. The following
comparisons isolate the role of the population gap.

**Lean.** In the linear experiment above, offer one bin and the fitted
two-bin histogram. [perfect_cic, leading_cic and regret](../lean/HistogramAIC/Selection.lean)
give the same expansion for perfect CIC, CIC with penalty $4C/(3m^2)$
and hindsight,
$$
 E L_{\rm selected}=\frac1{48}+\frac{C}{3m^2}+o(m^{-2}).
$$
In fact any deterministic penalty difference tending to zero works.
The expected regret relative to hindsight is $O(1/n)$. One bin has
loss $1/12$, leaving a gap of $1/16$. Once the scaled fitting tolerance
and the unscaled penalty difference are at most $1/256$ and $m\ge1$,
both choices agree on two bins whenever the CDF discrepancy is at most
$1/256$. Bounded losses and the DKW second moment suffice.

**Paper.** Now keep two bins and choose between the fixed midpoint
and the free fit above. This is a choice of width floor ($1/2$ versus
$1/10$). Both population losses are $1/48$. With $\tau=4C/3$,
$$
 \Pr(\text{perfect CIC chooses free})\to\Pr(M>\tau),\qquad
 m^2(E L_{\rm CIC}-1/48)\to \tfrac13 E[M\,\mathbf 1_{\{M>\tau\}}]>0.
$$
Hindsight and the best deterministic choice have zero limit at this
scale. Thus the expression on the right is also the limiting scaled
regret. The same result holds for any deterministic free minus fixed
penalty with scaled limit $\tau$.

To see this, $A_n(1/2)=B_n(1/2)=h_{1/2}$ has expectation $15/(16n)$
by the binomial variance. The fixed penalty is twice that, so the scaled
penalty difference $\tau_n$ tends to $\tau$. Put
$J_n(q)=\sup_t m^2[B_n(t)-qA_n(t)]$. For each fixed $|q|\le1/2$,
$J_n(q)$ converges in law and first moment to $(1+q)^{-1/3}M$.
Indeed the same pathwise comparisons as above sandwich it between
variables with that limiting law, up to errors vanishing in mean.
The Gaussian window convergence applies also along the two varying
curvatures. The midpoint gives $J_n(q)\ge0$, so first moment convergence
gives uniform integrability.

There is no atom at $\tau>0$. Regress $W(u)$ on
$Z=(W(1)+W(-1))/2$. The coefficient is $\min(|u|,1)$ and the residual
process is independent of $Z$. Conditional on the residual, increasing
$Z$ strictly increases any positive maximum, by testing a maximiser
away from zero. Maxima exist by the quadratic tail bound. The normal
variable $Z$ has no atoms. Also $M\ge W(1)-1/4$ gives the positive tail.
This proves the selection probability since the free fitting error is
$o(1)$ on the $m^2$ scale and the midpoint term tends to zero.

For the loss, take expected maxima over the **two search spaces**,
$$
 V_n(q)=E\max\{(1-q)m^2h_{1/2},J_n(q)-\tau_n\}
 \ \longrightarrow\ V(q)=E[((1+q)^{-1/3}M-\tau)_+].
$$
Testing the selected fit at both signs of $q$ gives
$V_n(q)\ge V_n(0)-o(1)-qm^2 E A_{n,\rm selected}$.
Take $n\to\infty$ at fixed positive and negative $q$, then $q\to0$.
The no-atom argument and domination by a constant times $M$ give
$-V'(0)=E[M\,\mathbf 1_{\{M>\tau\}}]/3$. The secants therefore
give the formula without taking a joint argmax limit.

**Simulation.** [Code](../sim/cic/selection.cpp) and
[output](../sim/cic/selection.txt) give $\Pr(M>4C/3)\approx0.2493$
and scaled regret $0.1879$, compared with $C/3\approx0.4185$ for always
fitting freely. The Monte Carlo standard errors are $0.0004,0.0002,0.0003$,
respectively. Each of 32 independent batches uses 16,384 paths and
estimates its own threshold. On $[-12,12]$ replace the parabola by
chords of length $h=1/16$, shifting the maximum by at most $h^2/16$.
Given the two drifted endpoint values $a,b$, the bridge crosses
$v\ge\max(a,b)$ with probability $\exp(-2(v-a)(v-b)/h)$, so we can
sample each interval maximum directly. The standard errors omit
truncation, chord and finite-batch bias. Compile with
`g++ -std=c++17 -O3 oracle/sim/cic/selection.cpp -o /tmp/cic-select`
and run `/tmp/cic-select`.

**Paper.** A count comparison can also have a tie. For uniform data
offer one bin and a freely fitted split with $w=1/10$. Here the regular
cube root hypotheses fail. The two-bin ISE and training gain over one
bin are **both** $M_n/n$ with
$M_n=\sup_t n(P_n[0,t)-t)^2/[t(1-t)]$ up to $o(1)$ in $M_n$ for an
$o(1/n)$ near fit. Hence the exact penalty is twice the expected ISE.
The empirical process limit and DKW give convergence of $M_n$ in law
and mean to $U=\sup_{w\le t\le1-w}\mathbb B(t)^2/[t(1-t)]$ for a standard
Brownian bridge $\mathbb B$. Its law has no atoms by conditioning on
the residual after regression on $\mathbb B(1/2)$. The coefficient is
strictly positive throughout the interval, so any fixed positive
maximum of the absolute standardised bridge has at most two possible
values of the conditioning variable. Consequently
$n E L_{\rm CIC}\to E[U\,\mathbf 1_{\{U>2 E U\}}]>0$, whereas one bin
and hindsight have zero loss.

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

## 5. Signed prices and exact counts

**Lean.** The local Brownian experiment uses $[0,T]$, minimum width
one, $dY=\theta y\,dy+dW$ and the increment of $Y$ divided by width
as fitted height. Use ordinary counts and the total costs
$$
 B=\theta^2\sum_I |I|^3/12,\quad N=\sum_I W(I)^2/|I|,\quad
 X=\theta\sum_I\int_I(y-\operatorname{mid} I)\,dW(y),
 \qquad S=B-N+2X,\quad D=B+N .
$$
Here $W(I)$ is the increment and integration by parts defines the
integral for data-dependent cuts. For **every real** price $p$ and
$|q|\le1/2$, [mean_limit_signed](../lean/Penalised/Mean.lean) gives
the limit along integer horizons
$$
 H_\theta(p,q)=\lim_{T\to\infty}\frac1T E\min_\pi
       \{S+p|\pi|+qD\}.
$$
Write $C_\theta(p)=\partial_q H_\theta(p,0)$ and
$$
 J_\theta(p,q)=(1-q)H_{\theta/(1-q)}(p/(1-q),0).
$$
[brownian_deriv_signed](../lean/Penalised/BrownianPeak.lean) proves
that both derivatives in $q$ at zero exist and equal $C_\theta(p)$.
Changing the slope and price in this way adds $q^2B/(1-q)$ to the
tilted objective. It permits use of the ordinary least-squares
maximisation argument at every small tilt.

The sign matters. Forcing many bins may require a subsidy.
The [common cut proof](../lean/Penalised/CommonCut.lean) uses a
Brownian event that forces a cut at the same point in four overlapping
optimisations. Its main local comparison survives either sign.
[clipped_trial](../lean/Penalised/ThreeKnots.lean) inserts at most two
cuts without deleting any, then replaces at most ten interior bins by
four. The count changes by at most six either way. A sufficiently
large tent absorbs $6|p|$ in the comparison, uniformly for nearby
tilts after [rescaling](../lean/Penalised/Localize.lean). In the
integrability and rare-event bounds, a signed price costs at most
$|p|$ per unit length because every bin has length at least one.

**Lean.** For every $0<z<1$, [support_interior](../lean/HistogramAIC/Support.lean)
gives a finite $p$ such that
$$
 H_\theta(s,0)\le H_\theta(p,0)+(s-p)z\qquad(s\in\mathbb R).
$$
Indeed $H_\theta(p,0)-pz$ is continuous. Unit bins drive this objective
to $-\infty$ at the negative end, and repeating bins of integer length
$m>1/z$ does so at the positive end. For $\theta\ne0$ the earlier
[support_interval](../lean/HistogramAIC/Support.lean) also gives
strictly positive prices for a range of small count densities.

**Lean, conditional.** [count_optimism and risk_of_mean_recovery](../lean/HistogramAIC.lean)
apply at any fixed signed price to tilings with integrable costs.
For $k_T/T\to z$, assume their mean unpriced training cost satisfies
$E S_{T,k_T}/T\to H_\theta(p,0)-pz$. Then
$$
 E D_{T,k_T}/T\to C_\theta(p),\qquad
 E(D_{T,k_T}-S_{T,k_T})/T\to C_\theta(p)-H_\theta(p,0)+pz.
$$
Adding back the price gives a mean shortfall $o(T)$ in the free
optimisation. Two tilt secants squeeze the expected loss. At price zero
[free_optimism](../lean/HistogramAIC.lean) gives the corresponding
unconditional calibration for an optimal fit with free count.

### Recovering the training cost with an exact count

**Lean.** [repair_bracket](../lean/HistogramAIC/ReserveBracket.lean)
is a pathwise sufficient condition. Use $n$ consecutive blocks of
integer length $M$, let $B(s)$ sum their minima at price $s$, and
put $r=T-nM>0$. Suppose $p\in\mathbb R$, $\epsilon,u>0$,
$2M+r/u\le r$, and
$$
 B(p)-B(p-\epsilon)\ge\epsilon(k-r),\qquad
 B(p+\epsilon)-B(p)\le\epsilon(k-r/u).
$$
Then some exact $k$-bin tiling has priced cost at most
$$
 B(p)+\epsilon nM+(\theta^2u^2/6+|p|)r
 +600[\operatorname{account}(W,T)-\operatorname{account}(W,nM)].
$$
The account sums squared local oscillations with boundary terms.
Switching individual blocks between the two prices changes the count
by at most $M$ per block. The slack permits the
[equal-bin completion](../lean/HistogramAIC/Reserve.lean).
Only three sums of optimal **values** need probability bounds.
In section 6 the sample version spreads the reserve across the interval
so that the remaining blocks see the full density profile.

## 6. Perfect CIC over all feasible counts

### The result

**Paper.** Let $f$ be a strictly positive, nonconstant $C^1$ probability
density on $[0,1]$. The derivative can vanish or change sign. Let
$w=w_n$ satisfy $n^{1/3}w\to c\in(0,\infty)$ and $T=1/w$.
Use least squares and empirical heights. At **each** count
$1\le k\le\lfloor T\rfloor$ take a measurable fit within a common
deterministic $o(1/(nw))$ of the infimum of the per-observation training
contrast. Allow all real cuts with widths at least $w$. Set
$$
 \hat k\in\arg\min_k\{R_n(\hat g_k)+E[R(\hat g_k)-R_n(\hat g_k)]\},
 \qquad k^\circ\in\arg\min_k L_k .
$$
For any measurable ties there is a finite $d_*>0$ such that
$$
 nw\,L_{\hat k}\longrightarrow d_*,\qquad
 nw\,L_{k^\circ}\longrightarrow d_* \quad\text{in }L^1,\qquad
 nw\min_k E L_k\longrightarrow d_*.
$$
In particular the expected regret is $o(n^{-2/3})$ and the ratio of
the two expected losses tends to one. Neither selector receives an
interior restriction. Equality of the selected counts is not asserted.
The result includes $f(x)=1/2+x$. The correction is the **exact mean**
for each sample size and each candidate. Extrapolating the fixed-count
CIC formula is a separate problem.

The same proof applies to section 5 with $\theta\ne0$,
$T\to\infty$, cost tolerance $o(T)$, training cost $S$, loss $D$,
correction $E(D-S)$ and normalisation $1/T$ in place of $nw$. The proof
below treats both experiments together. It uses the signed derivative
in Lean. The uniform stochastic bounds and their assembly for these
experiments are paper arguments.

### The count curve

Set $v(x)=f(x)$ and $a(x)=c^{3/2} f'(x)$ in the sample experiment.
Use $v=1,a=\theta$ in the homogeneous experiment. Put
$\theta_x=a(x)/\sqrt{v(x)}$ and
$$
 j(p,q)=\int_0^1 v(x) J_{\theta_x}(p/v(x),q)\,dx,\qquad h(p)=j(p,0).
$$
The position dependence $p/v(x)$ is needed for an **ordinary** price.
For $0<z<1$, choose any maximiser $p_z$ of $h(p)-pz$ on $\mathbb R$,
and set
$$
 s(z)=h(p_z)-p_z z,\qquad
 d(z)=\partial_q j(p_z,0)=\int_0^1 v(x) C_{\theta_x}(p_z/v(x))\,dx.
$$
Set
$$
 s(1)=\int_0^1(a^2/12-v),\qquad d(1)=\int_0^1(a^2/12+v),\qquad
 d_*=\min_{0<z\le1} d(z).
$$
Below we show that these definitions are unambiguous, that $s,d$
are continuous on $(0,1]$ and that $d(z)$ diverges at zero.
In the sample case write $S_k=n[R_n(\hat g_k)-R_n(f)]$,
$D_k=n L_k$. In the Brownian case use the totals in section 5.
For every fixed $0<\delta<1$ the key assertion is
$$
 E\sup_{\delta\le k/T\le1}
 \left(\left|S_k/T-s(k/T)\right|+\left|D_k/T-d(k/T)\right|\right)\to0.
 \tag{1}
$$
The supremum only includes feasible integers. The common random
reference $R_n(f)$ is crucial when estimating fluctuations and cancels
from the choice of count. Its expectation is $R(f)$.

### A uniform path bound

Rescale the sample by $y=x/w$. On $[0,T]$ use the signal and cumulative
noise
$$
 g(y)=\sqrt{nw}\, f(wy),\qquad
 U(y)=\frac{\#\{i:X_i<wy\}-nF(wy)}{\sqrt{nw}},
$$
where $F$ is the population CDF. Endpoints have no observations almost
surely. In the Brownian model $g(y)=\theta y$ and $U=W$. In either
case define, for an arbitrary partition,
$$
 B=\sum_I\int_I(g-\bar g_I)^2,\quad
 N=\sum_I U(I)^2/|I|,\quad
 X=\sum_I\int_I(g-\bar g_I)\,dU .
$$
Here $\bar g_I$ is the spatial average. Integration by parts uses
the left count at both ends. Expanding the fitted contrast and loss
gives **exactly** $S=B-N+2X,\ D=B+N$. Adding a constant to $g$ has
no effect. For $|q|\le1/4$ write
$$
 P_{p,q}=(1-q)S(g/(1-q),U)+pk
       =S+pk+qD+\frac{q^2}{1-q}B .                           \tag{2}
$$
For the rescaled signal the derivative is uniformly bounded and
$g'(Tx)\to a(x)$ uniformly.

Let $R_i$ be the oscillation of $U$ on the $i$th closed unit cell
truncated at $T$, and $Z=1+T^{-1}\sum_i R_i^2$. All fixed moments of
$Z$ are uniformly bounded. Indeed the
[empirical bridge coupling](../lean/HaarRisk/PaperKmt.lean) couples $U$
to
$$
 U^0(y)=\int_0^y \sqrt{f(wt)}\,dW(t)
$$
up to a uniform count error with $L^r$ norm
$O_r(\log n/\sqrt{nw})$ and a rank-one bridge term
$-F(wy)U^0(T)$. This follows by writing a standard bridge at time
$F(wy)$ as a Brownian motion minus its endpoint times $F(wy)$ and
rescaling. The KMT exponential tail gives the stated moment bound,
also for strict counts by left limits. The bridge increment over any
fixed length $M$ is $O_{M,r}(\sqrt w)$ in $L^r$. Gaussian maximal
bounds on each cell and Jensen give the claim. In the Brownian
experiment use $U^0=U$.

The following estimates hold **simultaneously** for all partitions,
with constants independent of $T$. The same local estimates hold for
a subcollection of bins using only the cells they meet.
$$
 N\lesssim TZ,\qquad |X|\lesssim TZ+\sqrt{B\,TZ},\qquad
 P_{p,q}\ge B/2-C_p T Z.                                    \tag{3}
$$
For $N$ telescope the increment through its cells and use
Cauchy–Schwarz. Each interval of length $\ell\ge1$ meets at most
$\ell+2$ cells and each cell meets a bounded number of bins.
To bound $X$, refine each bin to widths in $[1,2]$. On those pieces,
integration by parts bounds the contribution by a constant times
the sum of local oscillations. On going back to the original means,
the extra sum pairs differences of means with increments. The sum
of squared differences weighted by piece lengths is the decrease of
$B$, at most $B$. The other squared norm is the refined $N$.
This argument permits flat regions. Young's inequality gives the
last bound in (3), locally with a charge $C_p\sum(1+R_i^2)$ over
the touched cells. For bounded widths the same charge bounds the
absolute cost, with a constant depending also on the width bound.

Equal bins of width $T/k$ have $B\lesssim T(T/k)^2$. Testing the fit
against them at $q=p=0$ gives
$$
 D_k/T+|S_k|/T\lesssim (T/k)^2+Z,\qquad
 |D_k-S_k|/T\lesssim Z+(T/k)\sqrt Z.                         \tag{4}
$$
Conversely $D_k/T\ge B/T\ge b_0(T/k)^2$ for some $b_0>0$
for all large $T$. On a fixed positive fraction of the interval
$g'$ has one sign and absolute value bounded below. Restrict each
bin to this patch, optimise its constant again and use the pairwise
variance identity to lower bound the error by a constant times the
cubed intersection length. Jensen over at most $k$ pieces proves
the claim. All bounds allow the stipulated fitting tolerance.

### A free minimum at signed price

Let $V_T(p,q)=\inf_\pi P_{p,q}(\pi)$. For each fixed $p,q$,
$$
 V_T(p,q)/T\longrightarrow j(p,q)\quad\text{in }L^1.         \tag{5}
$$
Here and below one can use measurable infima. For sample fits, on
each block and at each count there are finitely many assignments of
ordered observations to bins. The widths and assignments give linear
constraints on cuts, with some faces strict. Replace strict inequalities
by slack $1/j$ for positive integers $j$ and take the union. On
each nonempty compact feasible polytope the objective for the fixed
assignment is continuous in cuts, by the expansion of least squares.
Its infimum and a near fit are measurable, for example by enumerating
vertices from linear systems and rational convex combinations of
them. This also handles a singleton feasible grid. For Brownian
paths the objective is continuous on compact cut simplices.

1. **Freeze on fixed blocks.** Partition into blocks of integer length
   $M\ge8$, leaving one last block of length in $[M,2M)$.
   Recenter signal and path at the left endpoint $t$. On the ordinary
   blocks uniformly in $t$, the signal differs from $a(t/T)y$ on
   $0\le y\le M$ by $o(1)$ in $C^1$. The noise differs from
   $\sqrt{v(t/T)}(W(t+y)-W(t))$ by $o(1)$ in every fixed $L^r$
   norm of the supremum, by the coupling above and the maximal
   inequality for the integral of the difference of amplitudes.
   The latter Brownian blocks are independent. For bounded block
   length the error in $P_{p,q}$ is $o_{L^1}(1)$ uniformly over
   tilings. Indeed there are at most $M$ bins with denominators at
   least one, the differences of squares use bounded second moments
   of the path suprema and the cross terms use integration by parts.

   Let $j_M(x;p,q)$ denote the expected frozen minimum divided by
   $M$. It is continuous in $x$ by the same estimates. Second
   moments of the frozen minima are bounded for fixed $M$. Therefore
   the sum of ordinary block minima divided by $T$ converges in
   $L^1$ to $\int j_M(x;p,q)\,dx$, by the variance bound for the
   independent sum and Riemann sums. Keeping any fixed periodic
   subset of blocks multiplies this limit by its retained fraction.
   No independence is claimed for the original sample blocks.
   The last block is negligible for fixed $M$. Now let $M$ grow.
   Scaling by the local noise amplitude gives the pointwise limit
   $v(x)J_{\theta_x}(p/v(x),q)$. Bound (3) and the unit-grid trial
   dominate the normalised means independently of $M$.

2. **Force the block boundaries.** Concatenation gives one inequality.
   Conversely, at each intended boundary $t$ use two auxiliary cuts,
   each within one of $t-2$ and $t+2$, respectively. Keep an existing
   cut if near enough, otherwise insert the target. All widths stay
   at least one. Refinement can only decrease the unpriced part of
   (2), since splitting increases the sum of squared increments
   divided by widths for the rescaled cumulative observation.
   Insertion thus costs at most $2|p|$. Replace the intervening
   tiling by two bins meeting at $t$. Both the old and new costs
   there are bounded by the local charge in (3), since the whole
   stretch has length at most six. These neighbourhoods are disjoint.
   The expected total cost of the repairs divided by $T$ is at most $C_p/M$.
   This proves (5) by taking $T$ first and $M$ second.

The signed price bound makes $h$ 1-Lipschitz. The integer-grid trials
in section 5, integrated over $x$, show that $p_z$ exists for every
$0<z<1$. Differentiating $j$ at zero is justified by dominated
convergence. On each frozen block the optimisers at zero and at
$q$ have expected $B+D$ bounded by a constant times $M$ uniformly
in $x$ and $|q|\le1/4$, by (3) and the unit-grid trial. Testing each
at the other tilt in (2) bounds the mean difference quotients uniformly.
The bound passes to the limit and section 5 identifies the derivative.

### Recovering every interior count

Fix $z\in(0,1)$ and $p=p_z$. The inequality $S_k+pk\ge V_T(p,0)$
gives the lower bound. For the upper bound we show that for each
$\xi>0$ there is a neighbourhood of $z$ on which
$$
 \sup_{k/T\ \text{in the neighbourhood}}
     |(S_k+pk)/T-h(p)|\le \xi                                \tag{6}
$$
with probability tending to one. The neighbourhood may depend on
$\xi$, and only finitely many block statistics enter each test.

* Fix $0<\epsilon<1$ and reserve every $L$th ordinary block plus
  the last block. Put $\eta=1/L$. On the retained blocks let $B(s)$
  sum the minima at prices $s=p,p\pm\epsilon$ and tilt zero. By
  step 1 of (5), in the successive limits $T\to\infty$ and
  $M\to\infty$, $B(s)/T$ approaches $(1-\eta)h(s)$. Since $p$
  supports $z$, the limits of the left and right secants of these
  sums per $T$ are respectively at least and at most $(1-\eta)z$.
  Using the last fraction of the interval as a single reserve could
  change this calculation when $f$ varies.
* In each retained block choose a fit within $\gamma$ of the
  minimum at each of $p-\epsilon,p+\epsilon$. If there are $J$
  retained blocks, the summed counts $K_-,K_+$ satisfy
  $$
   K_-\ge [B(p)-B(p-\epsilon)-J\gamma]/\epsilon,\qquad
   K_+\le [B(p+\epsilon)-B(p)+J\gamma]/\epsilon .
  $$
  This follows by testing the same fits at $p$. Every mixture
  obtained by switching blocks one at a time costs at most
  $B(p)+\epsilon T+J\gamma$ at $p$, since each block count is at
  most $M$. We may take $\gamma=T^{-1}$.
* If the reserve has total length $r$, then $r/T\to\eta$. It can
  fill every integer between the sum of $\lceil\ell/u\rceil$ and
  the sum of $\lfloor\ell\rfloor$ over its block lengths $\ell$,
  where $u=2/z$. These integer intervals are nonempty for large
  $M$. Use equal bins inside each block. The normalised endpoints
  are within $\eta/M+o(1)$ of $\eta/u$ and $\eta$, respectively.
  For $k/T=z$ the target retained-count interval divided by $T$
  therefore contains $(1-\eta)z$ with margins approaching
  $\eta(1-z)$ and $\eta(z-1/u)$. Both are positive.
  Take $M$ large, then a small fixed neighbourhood of $z$.
  With probability tending to one $K_-$ is above the lower
  endpoint and $K_+$ below the upper endpoint simultaneously
  for all these $k$. A single switch changes the count by at
  most $M$, less than the interval length. Thus a mixture enters
  each target interval, even if the successive counts are not
  monotone.
* Filling the reserve costs at most $C_{p,u}$ times its unit-cell
  charge. This is $O(\eta T)$ with probability tending to one
  for fixed $M,L$, by the same independent frozen block argument
  applied to the sum of $1+R_i^2$ (its expected cost per cell is
  uniformly bounded). The last block contributes $o_P(T)$.
  Choose $\epsilon$ and $\eta$ small compared with $\xi$, then
  $M$ large compared with the required secant accuracy. The upper
  bound and (5) give (6), including the chosen fits' tolerance.

To recover loss, test the selected tiling at both signs of $q$.
By (2),
$$
 V_T(p,q)/T\le(S_k+pk)/T+qD_k/T+\frac{q^2 B_k}{(1-q)T}.
$$
For $k/T$ near $z$, (4) bounds the last coefficient $B_k/T$ in
probability simultaneously. In fact $Z$ is bounded by a fixed
constant with probability tending to one, using the frozen unit
cells as above. Choose small fixed positive and negative tilts
first, then take the error in (6) small compared with their
magnitudes. The secants of $j$ at zero place every $D_k/T$ in the
neighbourhood within the prescribed tolerance of $d(z)$ with
probability tending to one. This also shows that all supporting
prices give the same $d(z)$ by taking any deterministic $k/T\to z$.

### The nearly packed endpoint

**Lean.** [few_bad and extract](../lean/HistogramAIC/Packed.lean)
give the geometry for any tiling. For a bin $[x,y]$ of length $\ell$,
put a charge of density $\min(\ell-1,1)$ on $[x-1,y+1]$. The total
charge is at most $4(T-k)$ since
$(\ell+2)\min(\ell-1,1)\le4(\ell-1)$. Among disjoint consecutive
blocks of integer length $M\ge 8$ starting from zero, at most
$4(T-k)/\gamma$ can have charge exceeding $0<\gamma<1/2$.
Every remaining block contains $M-2$ consecutive complete bins with
both endpoints within $2\gamma$ of a unit grid of some phase in
$[0,1]$ relative to the block.

**Paper.** At $k/T\to1$ the slack $T-k$ is small but may still diverge.
It would be incorrect to replace all cut locations by the integer
grid. Instead let $p=0$ and fix $q$. We prove a uniform lower
bound on $P_{0,q}/T$ near this endpoint, with limiting value
$$
 e(q)=\int_0^1 \left[\frac{a(x)^2}{12(1-q)}-(1-q)v(x)\right]\,dx .
$$
For every $\xi>0$ there is $\delta'>0$ such that with probability
tending to one **every** tiling with $k/T\ge1-\delta'$ has
$P_{0,q}/T\ge e(q)-\xi$. For equal-bin tilings the corresponding
upper bound holds too.

1. **Unit grids with arbitrary phase.** On a frozen length-$M$
   block take $M-2$ unit intervals starting at
   $\alpha,\alpha+1,\ldots,\alpha+M-3$, $0\le\alpha\le1$.
   Their cost per $M$ approaches the integrand in $e(q)$ uniformly
   in phase in expected absolute supremum, uniformly for bounded
   $a,v$. For fixed phase, successive unit costs are iid with that
   mean and bounded variance. For phases at distance at most $\rho$,
   each summand varies by at most its modulus of continuity on a
   length-two Brownian path segment. Indeed the linear trend can be
   recentered for each unit bin. The modulus tends to zero in mean
   as $\rho\downarrow0$ by path continuity and the integrable bound
   $C(1+\sup_{0\le t\le2}|W(t)|^2)$, also taking the supremum over
   the compact parameter range. Average these moduli and use a finite
   phase net. For fixed $M$, moving the endpoints by at most
   $2\gamma$ within the block, with lengths still at least one,
   likewise costs $o_{\gamma\downarrow0}(1)$ per block in expected
   supremum by compactness and continuity.
2. **Extract grids.** Use the charge test above. Each bin meeting
   the block in positive length contributes at least
   $\min(\ell-1,1)$ there, by enlargement. Hence in a good block
   the total excess of the touching bins is at most $\gamma$.
   Start with the first cut at or after the left edge. Its offset
   is at most $1+\gamma$. Clip the offset to one and the subsequent
   cumulative excess gives the claimed $2\gamma$ error.
3. **Discard the rest.** The total length omitted by these complete
   bins is at most $2T/M+CM(T-k)/\gamma+2M$. All omitted bins have
   length at least one, so the fraction of cells they touch is at
   most a constant times this bound divided by $T$. By (3) their
   cost from below is controlled by the charge on those cells.
   Cauchy–Schwarz bounds that charge divided by $T$ by the square
   root of this fraction times
   $[T^{-1}\sum_i(1+R_i^2)^2]^{1/2}$, bounded by a fixed constant
   with probability tending to one by freezing. For equal bins
   near saturation the widths are at most two, so the same argument
   bounds the absolute omitted cost. Omitting the deterministic
   target on the bad blocks costs at most a constant times their
   length.

Choose $M$ large, then $\gamma$ small, then $\delta'$ small.
The independent frozen-block averaging of (5) applies to the
suprema in step 1 before choosing any good blocks or phases, since
the nonnegative errors can be summed over **all** blocks. This proves
the bounds. At zero tilt equal bins bound the training optimum from
above. Applying (2) with the two lower tests at nonzero tilts gives
the loss as before, since $e(0)=s(1)$ and $e'(0)=d(1)$.
No derivative at an infinite supporting price is needed.

The neighbourhood conclusions for each $z\in(0,1]$ imply continuity
by testing a deterministic sequence of counts approaching each nearby
point and using uniqueness of limits in probability. A finite subcover
of $[\delta,1]$ gives uniform convergence in probability. Bound (4)
provides uniform integrability, proving (1). The lower bound in (4)
and its proof give $d(z)\ge b_0/z^2$, so the minimum exists and
is strictly positive.

### From the count curve to selection

**Lean.** [exact_regret](../lean/HistogramAIC/Regret.lean) gives a
finite-sample check on a restricted family. If the gaps $G_i=D_i-S_i$
and both selected losses are integrable and $|G_i-c_i|\le U$ almost
surely simultaneously for deterministic $c_i$ and integrable $U$,
the expected regret of minimising $S_i+E G_i$ against hindsight is
between zero and $4 E U$. This follows by comparing both choices
with the realised loss curve.

**Lean.** [Controls.localize, full_regret and Row.oracle_limit](../lean/HistogramAIC/FullRange.lean)
handle unrestricted families. Here $D_i$ denotes loss in any common
units, $C_i=S_i+E(D_i-S_i)$ the corrected criterion. Suppose
simultaneously for deterministic weights $b_i$ and a nonnegative
random $A$ that
$$
 D_i\ge b_i^2,\qquad |C_i-D_i|\le A b_i,\qquad
 D_j\le A^2\ \text{for some } j.
$$
The hindsight minimiser $o$ has $b_o\le A$. The CIC minimiser $a$
satisfies $b_a^2\le D_a\le2A^2+A b_a$, hence $b_a\le2A$ and
$D_a\le4A^2$. If $U_R\ge0$ bounds $|C_i-D_i|$ for $b_i\le R$,
compare the choices on $2A\le R$ and bound the remaining loss by
$8A^3/R$. Thus with integrable gaps, selected losses, $U_R$ and $A^3$,
$$
 0\le E(D_a-D_o)\le 2 E U_R + 8 E A^3/R .
$$
For a sequence of experiments, a uniform third moment bound and
$E U_R\to0$ at each fixed $R>0$ suffice. No restriction on the
competing indices or their growth enters this conclusion.

**Paper.** Apply this result to $S_k/T,D_k/T$ with
$b_k=\sqrt{b_0}\,T/k$. Equation (4) bounds the absolute **centred**
gap by $A b_k$ with $A=C(1+Z)$ after increasing $C$ to absorb the
expectation. The maximum feasible count supplies the benchmark.
For fixed $R$, $b_k\le R$ implies $k/T$ bounded below. By (1) the
gap there differs from $d(k/T)-s(k/T)$ uniformly in $L^1$ by $o(1)$.
The same holds after taking expectations, so the supremum of the
absolute centred gap on that set (zero for an empty set) supplies
$U_R$. This proves vanishing expected regret.

Finally the oracle loss is at most the loss at a deterministic count
approaching a minimiser of $d$. For the lower bound, all sufficiently
small $k/T$ have deterministic lower bound $b_0(T/k)^2>d_*+1$,
and (1) handles the rest. This gives $L^1$ convergence for hindsight,
then also for CIC by nonnegative regret. The deterministic optimum
lies between the expected oracle loss and the deterministic test
above. This completes the proof.

### The limiting correction also works

**Paper.** The same conclusion holds over the full range if we minimise
$$
 R_n(\hat g_k)+\frac{d(kw)-s(kw)}{nw}.
$$
For Brownian data minimise $S_k/T+d(k/T)-s(k/T)$. Indeed (4) and
the limit along deterministic counts approaching $z$ imply
$|d(z)-s(z)|\le C(1+1/z)$ with a common constant for $0<z\le1$.
So the same $A b_k$ bound holds for the discrepancy of this criterion
from realised loss in the units of (1), and (1) again supplies $U_R$.
The pathwise [Controls.regret](../lean/HistogramAIC/FullRange.lean)
applies to either criterion. This correction depends on the unknown
density. At the packed endpoint $d(1)-s(1)=2$ for the sample, so
the limiting penalty there is $2/(nw)$. For the linear example
$d(1)=1+c^3/12$.

In fact for either correction there is **uniform relative calibration**.
Use $C_k$ for the corrected criterion after subtracting the common
reference, in the units $S_k/T$. Then
$$
 E\max_{1\le k\le\lfloor T\rfloor}
 \left|\frac{C_k}{D_k/T}-1\right|\to0.
$$
For $k/T<\delta$, divide the $A b_k$ bound by $b_k^2$ to obtain
$A\delta/\sqrt{b_0}$. For $k/T\ge\delta$ use (1) and
$D_k/T\ge b_0$. This relative statement uses the common reference $R_n(f)$.

For both criteria and for hindsight the distance of $k/T$ from
$\arg\min d$ tends to zero in probability. Indeed (4) and the lower
bound on approximation error exclude a neighbourhood of zero with
arbitrarily high probability. On the remaining compact set use (1)
and the positive separation outside any neighbourhood of the minimisers.
Thus a unique minimiser would give the same limiting count density.

For the homogeneous Brownian experiment on a single path and integer
horizons, the uniform errors in (1) also go to zero almost surely.
For each fixed block size use the strong law on the independent blocks,
including each periodic subsequence, in all the preceding averages.
The last bounded-length interval is negligible almost surely by the
second moment bound and Borel–Cantelli. The finite covers and estimates
need only countably many choices, taking tolerances down to zero. The
same pathwise lower bound excludes coarse counts eventually, since
$Z$ stays bounded almost surely. Thus the selected losses per length
also converge almost surely.

### Estimating growing-count optimism from one sample

**Paper.** One split suffices at the width of section 6. Fit on
each half, score each fit on both halves, and rescale the average
gap. Use the resulting correction on fits to **all** the observations.
This attains the same first-order expected loss as hindsight over
all feasible counts. No AI agent has refereed this argument or the
equal-bin comparison below. No human has read this.

#### The rule

Use the [sample assumptions of section 6](#the-result), in particular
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
This is precisely the [paired estimator](#a-paired-estimator) for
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
One can also round $T_b$ to a nearby integer and use its reciprocal
as the block floor. In general use $b^{1/3}w_b\to c$ and the displayed
multiplier $b w_b/(nw)$ with the actual floors. Averaging any number
of such pairs of the same size with deterministic convex weights
is allowed, even with overlap **between** pairs.

#### What is estimated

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

#### Proof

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

#### Relative accuracy and the selected fit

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
where the trial widths are in the original coordinates. This is bounded
away from zero on the stated range. Apply (P).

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

### Comparing with equal bins

**Paper.** At the maximum count the limiting loss of equal bins is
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

For $f(x)=1/2+x$ the [small-$c$ result](#how-far-below-the-largest-count)
shows that $d_*/e_*\to\infty$ as $c\downarrow0$. Beating the maximum
count then still leaves the irregular fits far behind well-chosen
equal bins. For $c\ge\sqrt[3]6$ we have $e_*=d(1)$, hence
$d_*\le e_*$.

### Computing the one-sample rule on a grid

**Paper.** The one-sample and joint selection results still hold if
the full and block fits use grids with spacings $w/r$ and $w_b/r_b$
for integers $r,r_b\to\infty$ at any rates. Include both endpoints,
taking multiples of the spacing from zero. Use the same tolerances
relative to the respective grid optima. Leave the equal grids in the
joint comparison unchanged. No AI agent has refereed this argument.
No human has read this.

Here is why the real-cut limit applies. Work on $[0,T]$ with the
signal $g$, noise $U$ and units of [the path bound](#a-uniform-path-bound).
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

### Does perfect CIC take the largest count?

**Paper.** No. For $f(x)=1/2+x$ the largest count is a **strict local**
minimum of the limiting loss for every fixed $c>0$. But for small
fixed $c$ it loses to counts far below it. The arguments in this
subsection have had no AI referee. No human has read this.

With very little spare width, freeing the cuts lets the fit capture
extra noise faster than the number of fitted heights decreases. Far
from the maximum the balance can reverse. If the width floor is very
small, using every available bin spends almost the entire loss on
estimating heights.

Use the assumptions of [the result](#the-result) in section 6. Write
$d_c$ for its loss curve in $nw$ units, $z=kw$ for the fraction of
available bins up to rounding, and $Z_c=\arg\min d_c$. The benchmark
$d_c(1)=1+c^3/12$ is the loss of equal bins at the width floor.
Equal bins with a freely chosen width are a separate benchmark. They
minimise $1/c+c^2/12$ in $n^{2/3}$ units at $c=\sqrt[3]6$.

Only when $1/w$ is an integer does the largest count force all widths
to equal $w$. Even $\hat k w\to1$ would allow a growing number of
missing bins. For a literal finite-sample example take $n=T^3$ and
$w=1/T$ for integer $T\ge2$. With positive probability each unit
of the rescaled grid gets $T^2$ observations. The packed fit then
ties one bin in training score but has strictly positive fixed-cut
optimism, so perfect CIC cannot take it.

#### How far below the largest count?

**Paper.** As $c\downarrow0$, uniformly over $z_c\in Z_c$,
$$
 z_c\sim\frac{c}{(18\log(1/c))^{1/3}},\qquad
 d_c(z_c)\sim\frac{c}{12}(18\log(1/c))^{2/3}.
$$
Thus the optimal fraction and the ratio of the optimal loss to the
packed loss both tend to zero. These are limits of the curves obtained
by first sending $n$ to infinity at fixed $c$.

To see this, take arbitrary $c_j\downarrow0$, $z_j\in Z_{c_j}$.
At each fixed $c_j$ use $w=c_j n^{-1/3}$ and a deterministic feasible
count nearest $z_j/w$. Use fits within one unit of total score,
which suffice in both sections 6 and 7. By (1) and the hindsight
limit, choose $n_j$ increasing so fast that at this count $kw/z_j$,
$nw E L_k/d_{c_j}(z_j)$ and $E L_k/E\min_i L_i$ are all within
$1/j$ of one. Also require $nw/\log n\ge j$.

Along this diagonal [the small-width count curve](fit-then-count.md#statement-and-consequences)
applies with $\Lambda\sim2\log(1/c_j)$ and $v=f$. By the hindsight limit there,
$E L_k/(\Lambda/n)^{2/3}$ tends to the minimum of the small-width loss
curve. The tail bounds (7) therefore keep $k/(n/\Lambda)^{1/3}$ in
a compact subset of $(0,\infty)$.
By (6) there and [uniqueness for the linear density](#explicit-answer-for-the-linear-density),
this rescaled count tends to $(6\max f)^{-1/3}=9^{-1/3}$, and
$E L_k\sim(9\Lambda/n)^{2/3}/12$. Multiplying by $w$ for the count
and $nw$ for the loss gives the two equivalents. The diagonal uses
no uniformity in $c$ of the fixed-width theorem.

#### An explicit range

**Paper.** For every $0<c\le1/50$,
$$
 d_c(1/500)<0.83<d_c(1).
$$
Consequently for each such $c$, with probability tending to one both
perfect CIC and hindsight leave a positive fraction of the bins unused,
by [count localisation](#the-limiting-correction-also-works).
This conservative bound needs no small-width asymptotic.

Take $k/T\to1/500$, put $a=\sqrt{nw^3}$ and use $B,N,X$ from
[the path bound](#a-uniform-path-bound) for the fitted partition.
Write $b=\limsup E B/T$, finite by (4). In $E N/T$ and $E X/T$ we
may replace $U$ by $U^0$ while keeping the selected cuts. Indeed the
uniform coupling error $e$ excluding the bridge is $o_{L^2}(1)$.
Its noise sum divided by $T$ is at most $4e^2 k/T$ and the bridge's
is bounded by $9U^0(T)^2/(4T^2)$. Apply Cauchy–Schwarz and (3) to
the mixed terms. In $X/T$, integration by parts costs at most $2ae$
for the coupling error. The bridge has derivative bounded by
$3|U^0(T)|/(2T)$, so Cauchy–Schwarz against $\sqrt{B/T}$ suffices.

For lengths in $[h,2h)$, $h=1,2,4,\ldots\le T$, group starts in
cells of length $h$. At most one such bin starts in each cell.
Its contribution to $N$ is bounded by $Y$, the squared oscillation
of $U^0$ over that cell and the next two, truncated at $T$, divided
by $h$. On this window $U^0$ runs for at most $9h/2$ units of Brownian time.
Thus $\Pr(Y>u)\le4e^{-u/9}$. Indeed the maximum rise and fall each
have the law of the maximum of absolute Brownian motion by reflection
at the running minimum or maximum. Use the reflection principle and
the bound $\Pr(Z>x)\le e^{-x^2/2}/2$ for standard normal $Z$, $x\ge0$.
Charge 81 per selected bin and
$(Y-81)_+$ for **all** cells, at most $2T+O(\log T)$ over all scales.
This gives
$$
 \limsup E N/T\le81/500+72e^{-9}<0.171.
$$

For the cross term take $r=0.06$ and
$M_x=\sup_{0\le y\le T}\{U^0(x)-U^0(y)-r|x-y|\}$.
In either direction the Brownian clock runs at speed at most $3/2$,
so the supremum on that side is bounded in law by the all-time
maximum of Brownian motion with drift $-2r/3$, of mean $3/(4r)$.
Hence $E M_x\le25$. On $I=[l,u]$ the contribution to $-2X$ is
$$
 a\int_I[2U^0(x)-U^0(l)-U^0(u)]\,dx
 \le a r |I|^2+2a\int_I M_x\,dx .
$$
Since $a\sum_I |I|^2\le\sqrt{12TB}$, this bounds $-2E X/T$ by
$r\sqrt{12 E B/T}+50a+o(1)$. The equal-width trial at this count
has expected training cost per length at most $a^2(T/k)^2/12$,
with limit at most $1/6$. Optimality for $B-N+2X$ now gives
$$
 b\le1/6+0.171+0.06\sqrt{12b}+50(1/50)^{3/2},
$$
so $b<0.65$ and (1) gives the claim.

#### Why removing a small fraction of the bins hurts

**Paper.** For each $c>0$ there is $\eta_c>0$ with
$d_c(z)>d_c(1)$ for $1-\eta_c<z<1$. Here the fraction $z$ is fixed
in the limit in $n$. The result does not compare adjacent integers.

First use the homogeneous curves $\bar s_t,\bar d_t$ of section 6 with slope
$t>0$ and unit noise variance, writing $H_t(P)=H_t(P,0)$.
For $y=1/(1+\epsilon)$ and sufficiently small $\epsilon>0$,
$$
 \bar d_t(y)-\bar d_t(1)\ge A\sqrt\epsilon,\qquad
 \bar s_t(1)-\bar s_t(y)\ge A\sqrt\epsilon
$$
for some $A>0$, uniformly for $t$ in any compact subinterval of
$(0,\infty)$. Indeed take horizon $m(1+\epsilon)$ and $m$ bins.
The [many-cut comparison](knot-tilt.md#many-movable-knots-near-the-largest-count),
equations (1)–(3), bounds both the expected excess $E(N-m)$ of an
exact fit and the expected improvement in training score over equal
bins from below by a constant times $m\sqrt\epsilon$. For the latter,
the maximum of $C$ there dominates the equal-bin trial in expectation,
since replacing $N$ by $m$ preserves its mean on that trial. For loss,
the bias is at least that of equal bins by Jensen. The equal-bin
benchmarks per length differ from their endpoint values by
$O(\epsilon)$. Let $m\to\infty$ and use (1) here.

For uniformity in $t$, the positive margin
$E|t+\sqrt2 Z|-t$ for standard normal $Z$ has positive minimum on the
compact interval. In the linked proof the ramp comparison is independent
of $t$ before multiplication by $2t$. In its remainder bound use the
smallest $t$ in the negative quadratic drift defining $V_j$, bounding
all prefactors by their compact suprema. The strip estimate (6) is
independent of $t$, and the bias and linear errors on the strips have
bounded coefficients there. The trial block sizes in the two cases
of the proof and the estimates on $h_k$ do not depend on $t$. Thus
the same small slack suffices throughout.

For every finite $P$,
$$
 H_t(P)=\min_{0<y\le1}\{\bar s_t(y)+Py\}<\bar s_t(1)+P.
$$
The equality follows from (1) and (5). Indeed (3) and the bias
lower bound $B/T\ge t^2/(12y^2)$ exclude small counts with arbitrarily
high probability by comparison with a nearly packed grid. On the
remaining compact range use (1) and continuity. The strict inequality
follows from the training improvement above. Any minimiser $y$ is
therefore interior, and $P$ supports it since
$H_t(Q)-Qy\le \bar s_t(y)$ for every $Q$, with equality at $P$. In particular
$C_t(P)=\bar d_t(y)$. As $P\to-\infty$ all these minimisers tend to one
uniformly in the compact slope range, since
$|P|(1-y)\le \bar s_t(1)-\bar s_t(y)$ for $P<0$ and (3) bounds $\bar s_t$ below
uniformly. Hence for all sufficiently negative $P$,
$C_t(P)>1+t^2/12$ throughout that range.

Finally integrate with $v=f$, $t=c^{3/2}/\sqrt v$ and $P=p/v$.
The strict training inequality gives $h(p)<s(1)+p$ at every finite
$p$. Thus every supporting $p_z$ tends to $-\infty$ as $z\uparrow1$.
A finite limit point would contradict continuity of $s$ at 1, and
testing $h$ with bins of length two excludes $+\infty$. For $z$ close
enough to one the strict loss inequality now holds at every $x$.
Integrating it against $v$ gives the result.

#### Can the best count approach the endpoint continuously?

**Paper.** In fact
$$
 \frac{d_c(z)-d_c(1)}{1-z}\longrightarrow+\infty\qquad(z\uparrow1)
$$
uniformly for $c$ in compact subintervals of $(0,\infty)$. If the
largest count ever becomes globally optimal at finite $c$, then at
the first such $c$ it ties a **separated interior minimum**.

Write $h_c,s_c$ for the sample curves to display their dependence on
$c$. The functions $s_c(z),d_c(z)$ are jointly continuous for $c>0$,
$0<z\le1$. Indeed, given $(c_j,z_j)\to(c,z)$ choose $n_j\to\infty$
so large that with $w=c_j n_j^{-1/3}$ and the nearest feasible count
to $z_j/w$, the normalised mean scores and losses differ from the
two curves at $(c_j,z_j)$ by less than $1/j$. This is possible by (1)
and continuity at fixed $c_j$. Apply (1) again along that sequence
with limiting parameters $(c,z)$. The same argument with (5) and
the price Lipschitz bound gives joint continuity of $h_c(p)$. Thus
the preceding proof that $p_z\to-\infty$ works along every such
sequence with $z_j\to1$ from below. This gives uniformity on compact
intervals by passing to a converging subsequence of the width constants.

Let $y_t(P)$ be the smallest minimiser of $\bar s_t(y)+Py$ in the
homogeneous model. It is the right derivative of $H_t(P)$.
Indeed the forward secant lies between $y_t(P+u)$ and $y_t(P)$ for
step $u>0$, and any limit point of the former minimisers as $u\downarrow0$
minimises at $P$ by continuity and coercivity at zero. Thus at $p=p_z$
$$
 \int_0^1 y_t(p/v)\,dx=h'_{c,+}(p)\le z .
$$
Here $t=c^{3/2}/\sqrt v$, $v=f(x)$, and the difference quotients
under the integral lie in $[0,1]$. The inequality uses support at $z$.

Given any $K>0$, the homogeneous square-root bound and uniform approach
of $y_t(P)$ to one give
$C_t(P)-1-t^2/12\ge 2K(1-y_t(P))$ for all sufficiently negative $P$
uniformly over the slopes in question. Multiply by $v\ge1/2$ and
integrate at $P=p_z/v$ to obtain $d_c(z)-d_c(1)\ge K(1-z)$.

Finally the set of $c$ with $1\in Z_c$ is relatively closed by
continuity and misses $(0,1/50]$. If nonempty it has a least element.
Approach that point from below and choose any minimisers. They stay
away from one by the uniform bound just proved and away from zero
by Jensen's bound $d_c(z)\ge c^3/(12z^2)$. Any subsequential limit
therefore gives the asserted interior tie. This argument leaves open
whether the set is nonempty or an interval.

#### Slope and mesh check

**Simulation.** At $c=0.4$ substantially fewer bins win. At $c=1$
the maximum beats all 16 prices tried. Near $c=0.5$ refining the
mesh can reverse the comparison. These are Brownian estimates of
the limiting curve at ordinary prices, with the maximum count
included separately. They do not simulate the finite-sample selector.

[Program](../sim/cic/packed.cpp) and [output](../sim/cic/packed.txt).
Keep least width one, slope $a=c^{3/2}$ and price $p$. The rows
labelled `unit` use standard Brownian motion. The `linear` rows below
use noise $\sqrt v W$ with $v=1/2+x$, integrating over $x$ by taking
one uniform draw in each of eight equal subintervals in each of 16
independent batches. This gives the local slope $a/\sqrt v$, price
$p/v$ and loss multiplier $v$ in [the count curve](#the-count-curve).
The same paths serve all prices, slopes and nested meshes.

The table gives mean loss in $nw$ units for horizon 240. The four
mesh columns use step $1/m$ in floor units. The standard error and
mean count per unit length refer to $m=256$. The last column gives
the theoretical packed loss.

| $c$ | $p$ | $m=4$ | $16$ | $64$ | $256$ | SE | Count/length | $1+c^3/12$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.4 | 9 | 0.777 | 0.812 | 0.839 | 0.855 | 0.008 | 0.1086 | 1.005 |
| 0.45 | 9 | 0.875 | 0.905 | 0.936 | 0.952 | 0.006 | 0.1205 | 1.008 |
| 0.475 | 9 | 0.917 | 0.946 | 0.976 | 0.993 | 0.007 | 0.1267 | 1.009 |
| 0.5 | 9 | 0.963 | 0.990 | 1.024 | 1.042 | 0.007 | 0.1319 | 1.010 |
| 0.5 | 8 | 0.922 | 0.971 | 1.017 | 1.048 | 0.009 | 0.1419 | 1.010 |
| 1 | 5 | 1.531 | 1.576 | 1.645 | 1.691 | 0.010 | 0.3167 | 1.083 |
| 1 | -80 | 1.117 | 1.217 | 1.331 | 1.407 | 0.011 | 0.9966 | 1.083 |

At $c=0.5$, $p=8$, the squared bias changes from 0.775 to 0.761 between
the coarsest and finest meshes, while fitted noise almost doubles
from 0.147 to 0.286. Even the two finest meshes give different
estimates. On the mesh $1/64$, increasing the horizon from 240 to
960 changes the loss at $(c,p)=(0.4,9)$ from 0.839 to 0.829 and
at $(0.5,8)$ from 1.017 to 1.006. The output also gives differences
from the packed fit on the same paths. Standard errors across batches
omit mesh and horizon bias and are pointwise in the price.

The program minimises the training score on each grid by dynamic
programming. It discards long bins only after checking on that path
that splitting them gains more than the largest price. It checks
scores, counts and both loss terms against exhaustive enumeration
on 80 small grids and tests the rescaling of prices. The build and
run commands are at the top of the source.

**Conjecture.** For the linear density the set of $c$ for which the
maximum is globally best is a half-line containing 1. These runs
leave the location of any transition for real cuts open.

### Larger minimum widths

**Paper.** Still assume $f>0$ nonconstant and $C^1$. If $w\to0$
and $n^{1/3}w\to\infty$, the same three losses divided by $w^2$
converge to $\int_0^1 f'(x)^2\,dx/12$ (in $L^1$ for the random
losses). Use the same accuracy requirement or, more generally,
a common deterministic $o(w^2)$ shortfall. Indeed let
$\lambda=\sqrt{nw^3}\to\infty$. Divide total costs by $T\lambda^2$
and use signal $g/\lambda$ and noise $U/\lambda$. The Lipschitz
bound is now uniform and (3)–(4) still give the approximation lower
bound and an affordable benchmark. Both on the equal-bin trials
and on the fitted partitions the absolute gap in these units is
bounded by $C(1+Z)(T/k)/\lambda$ by the same refinement estimate.
After centring it meets the hypotheses of the full-range bound.

For the common loss constant, refine any partition to widths in
$[w,2w]$ in the original coordinates. Its projection error can only
decrease. On each refined interval of length $\ell$ the error is
$f'(x_I)^2\ell^3/12+o(\ell^3)$ uniformly for $x_I\in I$.
Since $\ell^3\ge w^2\ell$, this gives the claimed lower bound.
Equal bins at the maximum count attain the bound asymptotically.
Their noise and training gap vanish in the stated units, as does
the fitted gap at that count. Training optimality transfers the
upper bound to the fit. This proves the claim without locating
the optimal counts.

By subsequences the ratio of expected perfect CIC and hindsight
losses tends to one whenever $w\to0$ and $\liminf n^{1/3}w>0$, with
the original $o(1/(nw))$ tolerance. Every subsequence has a further
one with a positive finite or infinite scaled width limit.

### The flat exception

**Paper.** For uniform data and $n^{1/3}w\to c\in(0,\infty)$,
hindsight has zero loss by taking one bin, so there is no risk ratio.
Perfect CIC still has $nw\,E L_{\hat k}\to0$. This conclusion is at
a coarser scale than the $1/n$ comparison with a fixed positive width
floor in section 2.

Indeed $D=N=-S$. The proof of (1) away from zero still applies, since
it never uses $b_0$ there. For $k\le\delta T$ group the bins by
length in $[h,2h)$, $h=1,2,4,\ldots\le T$. If a bin starts in
$[jh,(j+1)h)$, its contribution to $N$ is at most
$$
 Y_{hj}=h^{-1}\operatorname{osc}_{[jh,(j+3)h]\cap[0,T]}(U)^2 .
$$
These variables have uniformly bounded second moments by the same
coupling and Brownian scaling. The bridge increment divided by
$\sqrt h$ has bounded fourth moment since $h\le T$. At most one
bin in the group starts in each such cell, and at most $\delta T$
cells are used. Hence, simultaneously for these partitions, the
contribution per $T$ is at most
$T^{-1}(\delta T\sum_jY_{hj}^2)^{1/2}$, of expectation
$O(\sqrt{\delta/h})$. Summing the geometric series gives
$E\sup_{k\le\delta T}D_k/T=O(\sqrt\delta)$. Thus the expected
supremum of the centred gap tends to zero over all counts by first
using (1), then sending $\delta$ down to zero. Apply the restricted
family bound above to the entire family.

### A finite-sample check

**Simulation.** [Program](../sim/cic/full_range.cpp) and
[output](../sim/cic/full_range.txt) for $f(x)=1/2+x$, $n=T^3$ and
$w=1/T$. This diagnostic uses cuts on a mesh $w/4$, with **all**
counts $1,\ldots,T$. Each of 12 batches estimates the expected gaps
from 1,024 training experiments and evaluates the resulting penalties
in 512 independent experiments. The penalties therefore include Monte Carlo
error. All losses and gaps in the table are multiplied
by $n^{2/3}$. The mesh matters. In the [local model](../sim/cic/packed.txt)
with unit variance, slope 1, least width 1 and price 0 the loss is
1.55, 1.76, 1.93 and 2.18 on meshes of 1/4, 1/8, 1/16 and 1/64.
See the [mesh check](#slope-and-mesh-check) for the linear density.

| $n$ | $T$ | Calibrated CIC | Hindsight | Mean regret (batch SE) | Same count |
|---:|---:|---:|---:|---:|---:|
| 512 | 8 | 1.124 | 0.743 | 0.381 (0.004) | 15% |
| 4,096 | 16 | 1.155 | 0.902 | 0.252 (0.005) | 24% |
| 32,768 | 32 | 1.135 | 1.004 | 0.131 (0.003) | 48% |
| 262,144 | 64 | 1.099 | 1.054 | 0.046 (0.001) | 78% |
| 884,736 | 96 | 1.091 | 1.067 | 0.024 (0.001) | 88% |

The program draws multinomial cell counts. Dynamic programming fits
each count using only training scores, carrying the loss along the
winning partition. The common score of $f$ is replaced by its
conditional expectation given the cells to reduce calibration noise.
The code checks 100 small instances by enumeration and compares the
mean gap at $k=T$ against the exact $2(1-\sum_j p_j^2)$ in scaled units,
where $p_j$ are the unit-grid probabilities. The standard errors omit
bias from the cut mesh and finite calibration size. Run from the root
with `g++ -O3 -std=c++17 oracle/sim/cic/full_range.cpp -o /tmp/full-cic`
and `/tmp/full-cic`.

### One-sample simulation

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

**Design.** Write $n=q^3$, $T=q/c$, $B=\operatorname{round}(T/\sqrt[3]2)$.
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
`mid_gap` uses the same conditionally centred reference as the preceding
experiment. `weighted_max` averages the largest absolute difference
between the penalty and this centred gap, weighting each by $k/T$.
Standard errors for bias and regret use within-sample differences
across independent repetitions. Checks include a two-bin calculation
with different fitted cuts, the squared difference of the two frequency
vectors at $k=T$ times $B$ for the unscaled pair, and the exact means
of the packed loss and penalty. These fixed meshes illustrate finite
samples. The [grid result](#computing-the-one-sample-rule-on-a-grid)
requires refinement as $n$ grows.

### Open problems

* **Conjecture.** When $kw\to0$, can one estimate the leading
  optimism itself? The [weighted bound](#what-is-estimated) controls
  selection but loses precision in that range.
  In particular ask how far the fixed-count factor four survives
  as $k\to\infty$, $k^3/n\to0$. The common factor $1/k$ in the linear
  example cancels from the argmax, but long collective movements can
  be cheap, so a scale comparison alone cannot settle this.

### Next Lean steps

For fixed count, extend the two-bin proof to several coupled split
locations and formalise the tied comparison in section 2. For growing
counts, formalise the block averages in (5), then the distributed
reserve and the phase estimate at saturation. The remaining step is
to instantiate the full-range bound with the empirical estimates (1)
and (4).

## 7. Perfect CIC below the cube-root width

**Paper.** For the iid least-squares fits of
[Fit then count, section 5](fit-then-count.md#5-the-least-squares-count-curve-in-mean)
perfect CIC matches hindsight over **all** feasible counts. In particular,
allow continuous positive nonconstant $f$ that is piecewise $C^1$ up to the
ends of finitely many pieces, real cuts, empirical heights, a common
one-unit total fit tolerance, and
$$
 w=o(n^{-1/3}),\qquad \log^+(1/(nw))=o(\log n).
$$
Use the exact expected optimism at each $n,k$ as in section 6.
Then
$$
 \frac{E L_{\hat k}}{E\min_k L_k}\to1,\qquad
 \frac{\min_k E L_k}{E\min_k L_k}\to1 .
 \tag{9}
$$
The width condition alone $w=o(n^{-1/3})$ does **not** imply (9).
The close-pair example below gives a counterexample even for $f(x)=1/2+x$.

More precisely, use the scale $h$, count unit $d$, cost unit $T$
and curve $r$ of the linked proof. Along each subsequence with
$nw/\log(n^{-1/3}/w)$ converging in $[0,\infty]$,
$$
 L_{\hat k}/h^2,\quad \min_k L_k/h^2
 \ \longrightarrow\ r_*=\min_{z>0}r(z)>0\quad\text{in }L^1.
$$
Both selected counts, divided by $d$, approach the minimiser set in
probability. For $nw/\log n\to\infty$ the common leading loss is
$r_*[2\log(n^{-1/3}/w)/n]^{2/3}$. Matching hindsight still costs
the logarithmic factor. At $w=1/n$ the common leading loss is
$$
 \frac{\int_0^1 |f'|^{2/3}}{2\sqrt[3]6}
 \left[\frac1n\left(\frac{(2/3)\log n}{\log\log n}\right)^2\right]^{2/3}.
$$
This closed form is slow to become accurate. With $\psi(t_1)=(2/3)\log n$
the form $\int_0^1|f'|^{2/3}(t_1^2/n)^{2/3}/(2\sqrt[3]6)$ is larger by a factor
of 2.2 at $n=10^3$ and 2.4 at $10^6$.
In this last case both counts divided by $d$ converge to
$6^{-1/3}\int |f'|^{2/3}$. These results concern ordinary least
squares. They leave the separate likelihood question in
[Fit then count, section 4](fit-then-count.md#4-the-rmg-penalty-with-an-imposed-width-of-1n-is-a-separate-question)
open.

### Why expected optimism is enough

Use total costs $S_k=n[R_n(\hat g_k)-R_n(f)]$, $D_k=nL_k$,
and $\rho_k=E D_k/T$. Subtracting the same $R_n(f)$ throughout
does not affect selection. The corrected criterion in $T$ units is
$$
 C_k=\{S_k+E(D_k-S_k)\}/T=\rho_k+(S_k-E S_k)/T.
 \tag{10}
$$
Thus we need concentration of the **optimised training value** on
the full range. The realised loss only needs to concentrate where
$\rho_k$ is bounded. Here is the quantitative selection step.

**Lean.** [SmallWidth.centered, localize and mean_upper](../lean/HistogramAIC/SmallWidth.lean)
give (10) and the following bound for integrable scores and losses
in common units. Write $D'_k=D_k/T$, and take a deterministic
competitor $j$ with $\rho_j\le A$, $A\ge0$. Suppose $0\le\delta\le1/3$,
and on a good event
$$
 |C_k-\rho_k|\le\delta(1+\rho_k)\quad\text{for all } k,\qquad
 D'_k\le\rho_k+U\quad\text{whenever }\rho_k\le 2A+1 .
$$
On its complement take $V\ge D'_{\hat k}$, with $U,V$ nonnegative
integrable random variables. On the good event, comparison to $j$
gives $\rho_{\hat k}\le2A+1$, then
$$
 E D'_{\hat k}\le \rho_j+(3A+3)\delta+E U+E V .
$$
Only the mean-risk localisation is restricted to the good event.

### Concentration over every feasible count

**Paper.** Write $m=nw$, $R_k^0=n/k^2+k$ and
$M=(1+1/m)\log^2 n=n^{o(1)}$. We show that for any fixed large
$A_0$, outside an event of probability $O(n^{-A_0})$,
$$
 |S_k-E S_k|\le C_{A_0}\big(1+M\sqrt{R_k^0\log n}\big)
       \qquad(1\le k\le\lfloor 1/w\rfloor).
 \tag{11}
$$
The large common fluctuation in the uncentred training score is
why (11) uses the reference $R_n(f)$.

For two independent samples, with failure probability $O(n^{-A_0})$
the counts of either sample on every interval of length $L$ obey
$$
 |N_I-nP(I)|\le C_{A_0}(\sqrt{nL\log n}+\log n).
$$
Use Bernstein on a grid of step $n^{-4}$ and sandwich. This bounds
the total noise $N$ from the linked proof by $C M k$, and $Z$ in
its cross-term bound (8) by $C\log n$. Comparing to equal bins and
absorbing half the approximation error as there gives, simultaneously,
$$
 D_k\le C M R_k^0 .
$$
Here $R_k^0\ge n^{1/3}$ and the one-unit tolerance is harmless.
For $g$ fitted to either sample, the sum of $(g-f)^2$ over **both**
samples is at most $C M D_k+C M n w^2\le C M^2 R_k^0$.
Indeed split each bin into lengths in $[w,2w]$. On each piece
the supremum of $(g-f)^2$ is at most twice its spatial average
plus $Cw^2$ by Lipschitz continuity of $f$, and the pooled count
is at most $C M$ times $n$ times its length.

Pair the two samples coordinatewise and randomly exchange the two
entries in each pair using independent uniform signs. Freeze the
pairs. For each sign vector where both resulting samples satisfy the
count bound, keep the fitted histogram $g$ of the first sample at
count $k$. As a function of **variable** signs, the negative training
cost of this fixed $g$ relative to truth is affine,
$$
 -n\|g-f\|_2^2+2\sum_{i=1}^n[(g-f)(X_i)-P(g-f)] .
$$
Its Euclidean Lipschitz constant is at most $C M\sqrt{R_k^0}$, by
the pooled bound on the sum of squared differences within pairs.
Take the maximum of these affine functions, zero if the list is
empty. This is convex and has the same Lipschitz bound. At each good
sign vector its value lies between $-S_k$ and $-S_k+1$. Indeed it
includes the chosen fit, and every other fixed histogram is beaten
by refitting its heights on the current sample, then up to one unit
by optimising its cuts. This argument allows any measurable ties.

Use Talagrand's convex distance inequality on the uniform sign cube
(*Concentration of measure and isoperimetric inequalities in product
spaces*, 1995). A convex $L$-Lipschitz function has probability at
most $4\exp[-t^2/(16L^2)]$ of deviating from a median by more than
$t$. Apply it to the signs and their negatives about the **same**
conditional median, then sum over at most $n^{1+o(1)}$ counts.
Unfreeze the pairs and discard bad samples. The two swapped samples
are independent unconditionally. Their $S_k$ values therefore differ
by at most the right side of (11) with the claimed probability.
To centre, condition on the first sample and use Markov's inequality
on the conditional failure probability, starting with exponent
$2A_0+10$. All costs are bounded by $O(n/w+n)=O(n^3)$ everywhere
since $\sum\hat p_I^2\le1$. Taking conditional expectations over the
second sample proves (11).

It remains to relate this bound to the means. For every $k$,
$E D_k\ge c n/k^2$ on a sloping subinterval by the projection bound.
For the equal-bin trial the expected noise is
$k(1-\sum_I P(I)^2)\ge k-\max f$, and $E X=0$. Thus
$E S_k\le Cn/k^2-k+C$. Since $-S_k\le D_k+C n^{1/3} Z$ by (8) of
the linked proof with $E Z=O(1)$, we have
$$
 R_k^0\le C(T+E D_k).
$$
As $M=n^{o(1)}$ and $R_k^0\ge n^{1/3}$, (11) gives the first good
event bound with deterministic $\delta=o(1)$.

Choose $j/d$ approaching a minimiser of $r$ and take $A>r_*+1$.
The [two count tails and compact convergence](fit-then-count.md#statement-and-consequences)
put every $\rho_k\le2A+1$ in one fixed compact range of $k/d$.
There the maximum of $|D'_k-\rho_k|$ tends to zero in mean. Use
this maximum as $U$ and the crude polynomial loss bound on the bad
event as $V$, zero elsewhere. The Lean inequality proves the desired
upper bound in mean. Hindsight gives the lower bound on every sample.
Consequently the nonnegative regret in these units goes to zero in
mean and the $L^1$ hindsight limit transfers to CIC. Continuity and
compact separation give the count assertion, using (7) of the linked
proof for hindsight. The subsequence principle gives (9) without
assuming convergence of the width ratio.

The limiting optimism on compact positive count ranges follows as
well. In per-observation units it is
$$
 O_n(k,w)=h^2[2p_z z-4H(p_z)/3+o(1)],\qquad z=k/d ,
$$
uniformly there by (6) of the linked proof. Extrapolation to the
largest counts is unnecessary for (9). The proof used the exact
mean at those counts.

### Explicit answer for the linear density

**Paper.** Let $f(x)=1/2+x$. Put $F=3/2$ and use the count
threshold $t_F$ from [the scan scale](fit-then-count.md#5-the-least-squares-count-curve-in-mean).
Over the whole positive range of widths in this section, put
$$
 A_n=t_F^2/(nw),\qquad k_n=(n/(6A_n))^{1/3}.
$$
Then $\hat k/k_n\to1$ and $k^\circ/k_n\to1$ in probability, and
the two expected losses are both asymptotic to $1/(12k_n^2)$.
For $w=n^{-1/2}$ this gives
$$
 k_n\sim(n/(3\log n))^{1/3},\qquad
 E L_{\hat k}\sim\frac1{12}(3\log n/n)^{2/3}.
$$
At any deterministic count asymptotic to $k_n$ the exact optimism
is $o(h^2)$. The correction matters for comparisons with higher
counts even though its leading term at the optimum vanishes.

To prove this, use the notation of the count curve (5) in the
linked proof. Its noise profile satisfies $v(x)/V\ge f(x)/F$.
Indeed $\psi(s)/s^2$ decreases for $s>0$ by the integral remainder
$\int_0^1(1-u)/(1+us)\,du$. Hence $t_y^2/y$ decreases in $y$,
as seen by taking $s=t_y/(my)$, which decreases with $y$.

For an interior supporting price $p$, write $u,y'$ for the long
and short count densities from the proof of (10) in that note.
Substitution into (5) gives
$r(z)=\int(a/u^2+v y')$ since $t_p^* u=2a/u^2$ and
$p(u+y')-v y'=t_p^* u$. Write $\kappa=6^{-1/3}/2$.
At $p=V$ the smallest supported count $z_*=(6V)^{-1/3}$ uses
$y'=0$, so $r(z_*)=s(z_*)=\kappa V^{2/3}$. Larger counts tied at
this price strictly increase loss. At $p>V$ the loss is
$\kappa p^{2/3}$.

For $V/2<p<V$, write $x_0=p/V$. Where $v>p$ the integrand in
units of $\kappa$ is
$$
 (2p-v)^{2/3}+2v(2p-v)^{-1/3}\ge3p^{2/3}.
$$
Elsewhere it is at least $p^{2/3}$. The first region contains
$\{f>Fx_0\}$, of length $3(1-x_0)/2$. Thus
$$
 r(z)/r(z_*)\ge x_0^{2/3}(4-3x_0)
 \ge x_0(4-3x_0)=1+(3x_0-1)(1-x_0)>1 .
$$
The strict margin persists down to $x_0=1/2$. At the endpoint
price use continuity followed by the increasing linear ray in (5)
if there is a finite endpoint count. This proves uniqueness.
Finally $A_n/\Lambda\to V$ on every profile subsequence. Apply
the count and optimism limits and then the subsequence principle.

**Lean.** [SmallWidth.active_lower and SmallWidth.price_gap](../lean/HistogramAIC/SmallWidth.lean)
prove the two scalar inequalities for the region $v>p$ and for
the total risk given the stated lower bound on its length.

### A width where perfect CIC fails

**Paper.** Let $f(x)=1/2+x$ and $w=1/(100 n^2)$. Keep the same
one-unit total fit tolerance at every count. Then for **every** $n\ge200$,
$$
 E[L_{\hat k}-\min_k L_k]\ \ge\ 3/2,\qquad
 \frac{E L_{\hat k}}{E\min_k L_k}\ \ge\ 19 .
 \tag{12}
$$
Here even consistency fails. The counterexample uses all counts,
with just **one** competitor needed to force the mistake.

Work per observation without subtracting the common reference.
Put $F=\max f=3/2$ and
$Q_k=\int\hat g_k^2=\sum_I N_I^2/(n^2|I|)$. Training cost is $-Q_k$,
so
$$
 -2F\le O_n(k,w)=2E[Q_k-P\hat g_k]\le2 E Q_k,\qquad
 L_k\ge Q_k-2F.
$$
One bin always has loss $1/12$. We first show $E Q_3<125$ for this range of $n$.

For an arbitrary middle interval the largest contribution from
exactly one point is at most $100$. For $j\ge2$ the probability
that some interval containing $j$ points contributes more than $x$
is at most
$$
 n\binom{n-1}{j-1}\left(\frac{Fj^2}{n^2 x}\right)^{j-1}.
$$
Choose the leftmost observation, then place the others within
$j^2/(n^2x)$ to its right. For $j=2$ this is at most $4F/x$ and
the contribution never exceeds $400$. For $j\ge3$ the bound is at
most $n(3eFj/(2nx))^{j-1}$. Its integral over $x\ge100$, summed over
$3\le j\le n$, is bounded by
$$
 \frac{100}{n}\sum_{j\ge3}\frac{j^2}{j-2}(1/10)^{j-1}
 \le \frac{300}{n}\sum_{j\ge3}j(1/10)^{j-1}<\frac{11}n .
$$
Here $n(j/n)^{j-1}\le j^2/n$ and $3eF/200<1/10$. Thus the expected
middle maximum is at most $100+4F\log4+11/n$.

For an interval anchored at either endpoint there is no search
over the first point. The corresponding bound for $j\ge1$ is
$(eFj/(nx))^j$. Integrate above $2eF$, stopping at $100$ for
$j=1$. That term contributes at most $eF\log(100/(2eF))/n<13/n$.
The other terms sum to at most
$$
 \frac{2eF}{n^2}\sum_{j\ge2}\frac{j^2}{j-1}2^{-j}
 \le \frac{4eF}{n^2}\sum_{j\ge2}j2^{-j}<\frac{25}{n^2}.
$$
Adding the two endpoint maxima gives, using $e<2.72$ and $\log4<1.4$,
$$
 E Q_3\le100+4F\log4+4eF+11/n+2(13/n+25/n^2)<125 .
$$

Now let $E_n$ be the event that two observations in $[2w,1-2w]$
are less than $w$ apart. Its probability is at least $107/10000$.
Write $\lambda=\int f^2/100=13/1200$. The expected number of such
unordered pairs is at most $\lambda$ and at least
$(1-1/n)(\lambda-14w/100)$. Indeed for the upper bound integrate
the linear density over the whole symmetric window about the first
observation. For the lower bound restrict that observation to
$[3w,1-3w]$, losing at most $6w F^2$ from $\int f^2$.
The sum of two-event intersections over disjoint pairs of pairs
is at most $\lambda^2/2$ by independence. Overlapping pairs contribute
at most $3\binom n3(2wF)^2\le45/(100000n)$ by conditioning on the
shared observation. Bonferroni therefore gives
$$
 \Pr(E_n)\ge(1-1/n)(\lambda-14w/100)-\lambda^2/2
             -45/(100000n)>107/10000 .
$$

On $E_n$ a middle bin of width $w$ can capture both observations
and yield $400$. Hence $Q_3\ge400-1/n\ge399$. Its correction is at
most $250$, while every correction is at least $-3$. Comparing with
three bins forces $Q_{\hat k}\ge399-250-3$ and $L_{\hat k}\ge143$.
Outside this event regret is nonnegative. This proves (12) by
multiplication and the one-bin upper bound on hindsight.

**Lean.** [SmallWidth.pair_inputs, rare_gain and pair_regret](../lean/HistogramAIC/SmallWidth.lean)
check the numerical implications for $n\ge200$ and prove the selection
and integration step giving the $3/2$ lower bound. The interval tail estimates
and the close-pair probability are paper arguments.

## 8. The threshold for perfect CIC

**Paper.** The threshold is **$n^2w\to\infty$**. Take iid observations
from a continuous positive nonconstant density on $[0,1]$, piecewise
$C^1$ up to the ends of finitely many pieces. Let $0<w=o(n^{-1/3})$.
At every $1\le k\le\lfloor1/w\rfloor$ fit ordinary least squares
with empirical heights and arbitrary real cuts at least $w$ apart,
including the two end widths. Allow any measurable choices within
one unit of the optimal total score. Use perfect CIC, adding
$E[R(\hat g_k)-R_n(\hat g_k)]$ to the per-observation training
contrast. Write $L_k=\int(\hat g_k-f)^2$. Then
$$
 \boxed{\quad
 \frac{E L_{\hat k}}{E\min_k L_k}\longrightarrow1
   \quad\Longleftrightarrow\quad n^2 w\longrightarrow\infty .
 \quad}
 \tag{13}
$$
The denominator is positive for each $n$ by projection error on
a sloping interval. The proof uses the sample count curves in
[Fit then count, sections 5–6](fit-then-count.md#5-the-least-squares-count-curve-in-mean).

In particular **every** fixed $1<\beta<2$ works for $w=c n^{-\beta}$,
$c>0$. Failure starts at $\beta=2$, including $w=1/n^2$.
The constant in the loss changes several times before selection
fails. For example for $7/5<\beta<2$, set $d=(n^2 w)^{1/3}$,
$J_0=\int |f'|^{2/3}$. Both selectors satisfy
$$
 \frac{k}{d}\to\frac{J_0}{\sqrt[3]{24}}\quad\text{in probability},
 \qquad
 E L_k\sim\frac{24^{2/3}J_0}{12d^2}.
$$
For $f(x)=1/2+x$ take $J_0=1$. At $\beta=7/5$ the three-point
clusters first contribute on this scale as $\beta$ decreases.
See [which clusters matter](fit-then-count.md#which-clusters-matter)
for all the transitions and [the local optimisation](fit-then-count.md#the-local-optimisation)
for the exceptional constants.

### Sufficiency even for a slowly growing number of bins

If $n^2w\to\infty$, every subsequence has a further subsequence
on which $\log^+(1/(nw))/\log n$ converges. When its limit is zero
apply section 7. Otherwise use
[the sparse sample theorem](fit-then-count.md#6-sparse-counts-and-exceptional-clusters),
passing to a further subsequence with the indicated cluster limits.
The two expected losses share a positive leading constant on each
such subsequence. That constant can vary, but it cancels in the
ratio. The rest of this argument treats the sparse case.

Use $m=nw$, $d=(nm)^{1/3}$, $\Lambda=1/m$, $T=d/m$.
Use total training cost relative to truth $S_k$ and total loss
$D_k=nL_k$. Denote
$$
 Q_k^0=d^3/k^2+\min(k,n),\qquad
 \rho_k=E D_k/T,\qquad e_k=(S_k-E S_k)/T.
$$
Perfect CIC minimises $\rho_k+e_k$ by (10). The sparse theorem
gives $\rho_k\asymp Q_k^0/d$ uniformly, and
$D_k/T\le C\rho_k$ simultaneously outside an event of probability
$O(n^{-B_0})$ for any fixed large $B_0$. We will use the additional
bound
$$
 E |e_k|^8 \le C (Q_k^0)^4/d^8 .
 \tag{14}
$$
The eighth moment lets us sum errors over the counts even when
$d$ is smaller than $\log n$.

To prove (14) repeat the sign exchange proof of (11), keeping
the dependence on $m$. In both samples the sparse counting bound
gives $N_I\le C|I|/w$ for every allowed bin on the good event.
For a fit $g$ to either sample, with $D_k$ its total loss, summing
over both samples gives
$$
 \sum_{\rm pooled}(g-f)^2
 \le (C/m)(D_k+nw^2)\le C Q_k^0/m^2 .
$$
Indeed subdivide each bin into pieces of length $[w,2w]$ as in
section 7, then use (15) of the linked proof. Thus at each fixed
$k$ the convex maximum of the affine training rewards on the
sign cube has Lipschitz constant at most $C\sqrt{Q_k^0}/m$.
Integrating the two median tails for opposite signs, and using
the one-unit tolerance on good samples, gives
$E|S_k-S'_k|^8\le C(Q_k^0)^4/m^8$ for independent copies.
On bad samples use the polynomial bound $O(n/w+n)=O(n^3)$ for
the costs, taking $B_0>30$. Conditional Jensen and $T=d/m$
give (14). There is no union bound cost in this step.

**Lean.** [Clusters.selective_bound](../lean/HistogramAIC/Clusters.lean)
is a pathwise comparison. Let $a$ minimise $\rho_i+e_i$, and
take a competitor $j$ with $0\le\rho_j\le L$. On $\rho_i\le 2L$
assume $D'_i\le\rho_i+U$ and $|e_i|\le Y$. Elsewhere assume
$D'_i\le C\rho_i+W$, with $C,U,Y,W$ nonnegative. Then
$$
 D'_a\le\rho_j+U+2Y+W+
 C4^8\sum_{\rho_i>2L}\frac{e_i^8+e_j^8}{\rho_i^7}.
 \tag{15}
$$
Indeed if $a$ has high mean risk, one of $|e_a|,|e_j|$ must
be at least $\rho_a/4$.

**Lean.** [Clusters.count_sum, eighth_tail and selected_mean](../lean/HistogramAIC/Clusters.lean)
also integrate this comparison. Assume the selected loss, errors
$U,Y,W$ and the indicated eighth powers are integrable, and the
pathwise hypotheses hold almost surely. Let $I$ be the high-risk
counts, contained in $\{1,\ldots,n^2\}$. If for $i\in I$
$$
 d\rho_i\ge c\min(i,n),\qquad
 4^8 E(e_i^8+e_j^8)\le K\rho_i^4/d^4,\qquad c,d>0,\quad K\ge0,
$$
then
$$
 E D'_a\le \rho_j+E U+2E Y+E W+3CK/(c^3d).
$$
Indeed $\sum_{i\in I}(d\rho_i/c)^{-3}\le3$, by telescoping up
to $n$ and using $n^{-3}$ beyond. This bound suffices for any
$d\to\infty$. For the natural-number indexing in Lean extend the
list outside its feasible counts by copies of the competitor.

**Paper.** Apply (15) with $D'_i=D_i/T$. Take $j/d$ approaching
a minimiser of the limiting loss curve $r$ and $L>\min r+1$.
All indices of mean risk at most $2L$ lie in a fixed compact
positive range of $i/d$. Use the suprema of $|D'_i-\rho_i|$ and
$|e_i|$ there for $U,Y$. Both vanish in mean by the compact count
curve in mean, also after centring. For $W$ use the crude polynomial
loss bound on the exceptional event, zero elsewhere. Since
$Q_j^0=O(d)$ and $Q_i^0\ge d$, (14) and $\rho_i\asymp Q_i^0/d$ supply the
moment and lower bounds just used. In fact the sharper sum is
$$
 E\sum_{\rho_i>2L}\frac{e_i^8+e_j^8}{\rho_i^7}
 \le\frac{C}{d}\sum_{i\le1/w}(Q_i^0)^{-3}
 \le C\left(d^{-3}+\frac{1}{dn}\right)\to0 .
$$
Up to $n$ use $Q_i^0\ge\max(d,i)$. Above $n$ use $Q_i^0\ge n$
and $1/w\le n^2$. This proves the desired upper bound in mean.
Hindsight gives the reverse inequality on every sample, so both
scaled losses converge in $L^1$ to the same strictly positive
minimum. The normalised selected counts approach the minimiser
set in probability by the two tail bounds and compact separation.
This proves sufficiency by subsequences. It applies equally when
the local limit contains a Poisson process of clusters.

### Necessity at and below the pair scale

Suppose $n^2w$ fails to diverge. On a subsequence let
$c_n=n^2 w\to c\in[0,\infty)$. Work per observation as in the
close-pair example of section 7. Put $F=\max f$,
$H=\int f^2-1$ (one-bin loss), $Q_k=\int\hat g_k^2$.
For every fixed competitor $k$, comparing corrected scores gives
$$
 L_{\hat k}-\min_i L_i\ \ge\
 Q_k-2E Q_k-4F-H .
 \tag{16}
$$
Indeed training cost is $-Q_i$, optimism lies between $-2F$ and
$2E Q_i$, and $L_i\ge Q_i-2F$. The regret is always nonnegative.

For any fixed positive integer $J$ we need an upper bound on the
**mean** score reward for $2J+1$ bins. For every fixed $K>1$,
$$
 \limsup c_n E Q_{2J+1}
 \le J+\frac{4(2J+1)}{K}+(8KF+2F^2)c .
 \tag{17}
$$
To see this, the contribution of a bin of length $l$ in these
units is $wN_I^2/l$.

1. For $l>w\log^4 n$ the interval Bernstein bound gives at most
   $2c_n F^2 l+O(nw\log n+\log^2 n\, w/l)$, the latter error
   uniformly $o(1)$. On the exceptional event use
   $c_n Q_i\le n^2$ and take its probability $O(n^{-5})$.
   This still works for arbitrarily small $w$ since the interval
   estimate has an additive $\log n$ term.
2. Among shorter bins the total contribution from counts of three
   or more is bounded by nine times the number of triples of span
   at most $w\log^4 n$. Its expectation is
   $O(n^3 w^2\log^8 n)=o(1)$. For $Kw<l\le w\log^4 n$ and count
   at most two, charge $4/K$ per bin.
3. For $l\le Kw$ and one or two observations, mark that bin.
   Their total contribution is at most the number marked plus
   three times the number of close pairs at distance at most
   $2Kw$. Excluding the two endpoint bins, there are at most $J$
   runs of marked bins among the $2J-1$ interior bins. Every
   additional mark in a run needs an adjacent marked pair of bins
   and hence a distinct close pair of observations. The expected
   number of close pairs is at most $2KFc_n$. Marked endpoint
   bins have expected number $O(nKw)=o(1)$. Summation proves (17).

First suppose $c>0$. Choose $K=32$ and then a sufficiently large
**fixed** $J$ such that four times $J$ exceeds twice the right side
of (17) plus $c(4F+H+1)$. This is possible because the coefficient
of $J$ in twice that bound is $2+16/K<4$.
Choose $J$ disjoint closed subintervals of positive length in
$(0,1)$ with positive gaps. With probability bounded away from zero
each contains two observations less than $w$ apart. Indeed the
pair counts converge jointly to independent Poisson variables of
means $c\int_I f^2$ on the chosen intervals. Order each pair by
position and integrate its left point and gap. Disjoint pairs give
the product factorial moments. A connected component with $l\ge3$
observations contributes $O(n^l w^{l-1})=o(1)$ at any fixed moment
order, giving the claimed limit.

On this event isolate one such pair in each interval with bins of
width $w$ and fill the gaps with $J+1$ ordinary bins. Then
$c_n Q_{2J+1}\ge4J-c_n/n$ by the fit tolerance. Hence (16) exceeds
one eventually on an event of positive limiting probability.
The expected regret stays bounded away from zero, however rare
that event may be for large $c$.

If $c=0$, take $J=1$ in (17) and then send $K\to\infty$, giving
$\limsup c_n E Q_3\le1$. The probability of a pair in $[2w,1-2w]$
at distance less than $w$ is asymptotic to $c_n\int f^2$. The
first moment has that equivalent by uniform continuity, and the
Bonferroni subtraction is $O(c_n^2+n^3w^2)=o(c_n)$. On this event
$c_n Q_3\ge4-c_n/n$, so (16) yields
$$
 \liminf E[L_{\hat k}-\min_i L_i]\ \ge\ 2\int f^2 .
$$
Here the select-and-fit loss need not stay large on typical samples.
The rare event matters to the **mean**. In both cases the hindsight
loss is bounded above by $H$, proving necessity in (13).

### Remaining questions

The threshold concerns the exact expected optimism for the whole
list of empirical least-squares fits. Below the cube-root width,
estimating the correction from one sample remains open. The
[one-split result](#estimating-growing-count-optimism-from-one-sample)
uses a positive finite scaled width limit. For smoothed likelihood the
[same equivalence fails](#9-likelihood-below-the-pair-scale).

## 9. Likelihood below the pair scale

**Paper.** The least-squares threshold does **not** carry over.
For iid data from $f(x)=1/2+x$ on $[0,1]$ take $w=\exp(-n^2)$.
At every feasible count use any measurable real-cut empirical-height
fit within one unit of the supremum of the total raw log likelihood.
Mix with uniform mass $1/n$ for scoring, both on training and test
data. Let $L_k$ be ordinary forward KL and add the exact expected
optimism in negative log likelihood to choose $\hat k$. Then
$$
 E L_{\hat k}\sim E\min_k L_k\sim\min_k E L_k
 \sim \frac12\left(\int_0^1\left(\frac{f'^2}{12 f}\right)^{1/3}\right)
       \left(\frac{2\log n}{3n}\right)^{2/3}.
$$
Thus perfect CIC matches hindsight even though $n^2w\to0$.
The [extension to polynomial widths](#polynomial-widths-and-smaller)
rules out any positive lower width scale as a necessary condition.
At $w=1/n^2$ itself we can [control the corrected scores](#the-corrected-scores-at-the-pair-scale)
without yet identifying the same-sample loss.
The proof below has had no AI referee. No human has read this.

The idea is to separate the gain from isolating observations
from the gain from choosing the gaps between them. Empty gaps
can have much larger forward loss than training gain. The
[replacement argument](#trading-a-high-gap-for-an-empty-one)
uses this to localise hindsight. For perfect CIC we also have
to [control empty gaps after selection](#empty-gaps-after-selection).

### Removing the singleton reward

**Paper.** A very narrow likelihood fit reduces to choosing a subset
of the observations as cuts. The leading reward for isolating them
is deterministic given the count, so it disappears from the
[centred criterion](#why-expected-optimism-is-enough). The remaining
fit still searches the spacings.

Use $f(x)=1/2+x$, $w=\exp(-n^2)$, all feasible counts and the real
cuts of section 1. Fit empirical heights within one unit of the
supremum of the **total raw log likelihood** at each count. As in
section 2, mix with uniform mass $1/n$ for scoring on both training
and test data. Put
$$
 L=\log n,\quad x=\tfrac23 L,\quad d=(n/x)^{1/3},\quad T=dx,
 \quad D_k=n\,\mathrm{KL}(f\Vert\tilde g_k),\quad
 V_k=\sum_i\log(\tilde g_k(X_i)/f(X_i)),
$$
where $\tilde g_k=(1-1/n)\hat g_k+1/n$. The perfect criterion to
minimise in total units, after centring at truth, is
$E D_k-(V_k-E V_k)$. Without mixing, every $k\ge2$ has infinite
mean forward KL. With positive probability all observations are
in $[0,w/2]$, forcing empty bins. The one-bin fit would win
automatically.

For $k\le2n+1$ put $j=\lfloor(k-1)/2\rfloor$. A path marks $j$
distinct observations. Between consecutive marks, also using 0 and 1
as endpoints, form a gap $I$ of length $l$, with $r$ observations
**strictly inside** it. Write $y=nP(I)$ and put
$$
 A(r,y)=r\log(r/y)-r+y,\qquad
 B_I=n\int_I f\log(f/f_I),\qquad f_I=P(I)/l .
$$
Use the continuous convention at zero counts. Write $B=\sum B_I$.
Let $F_j$ be the largest path reward
$$
 F=\sum_I r\log(r/(nl))-\sum_i\log f(X_i)
   =\sum_I A(r,y)-B-X-j-\sum_{\rm marks}\log f(X_i),
 \qquad X=\sum_I\int_{I^\circ}\log(f/f_I)\,d(N-nP).
 \tag{18}
$$
Here $N$ is counting measure. For the empty gaps define
$M=\sum_{r=0}y$. All constants below can depend on a fixed $c>0$.

Except on events of probability $O(n^{-10})$, simultaneously for
$c d\le j\le n$,
$$
 V_k=j\log(1/(nw))+F_j+O(L).
 \tag{19}
$$
For each fit we can use a path within $O(L)$ of $F_j$, with
$$
 D_k=B+j+\sum_I A(y,(1-1/n)r+l)+O(L^2).
 \tag{20}
$$
The $j$ in (20) counts spikes. In the sum the empty gaps contribute
$(L+O(1))M$. Nonempty gaps contribute at most $C L\log L$ each,
and at most $C A(r,y)+O((r+y)/n^2)$ when $y\ge L^4$.
For every $k\ge2n+1$ the loss is $nL+O(n)$ and
$V_k=n\log(1/(nw))+O(n)$. All exceptional probability exponents
in this reduction can be made arbitrarily large.

**Proof.** Use the uniform interval count event of
[section 7](#concentration-over-every-feasible-count), minimum sample
spacing including the ends above $n^{-b}$ for a sufficiently large
fixed $b$, and maximum spacing $O(L/n)$. The spacing bounds follow
by a union bound over pairs and a grid of intervals. For $y\gg L$
the count bound gives $A\le CL$ by Taylor expansion. Deficits for
$y=O(L)$ satisfy the same bound. For surpluses, given a left sample
endpoint in probability coordinates the expected number of further
observations in length $u/n$ is at most $u$. The probability of at least $r$
there is at most $\exp[-A(r,u)]$ for $u<r$ by Chernoff. Sum at the
lower root $A(r,u)=C L$ over $r$ and starting labels, including 0.
This also bounds surpluses for arbitrary intervals whose left
endpoint is a mark and whose right endpoint is free. The reverse
orientation works at a right mark. The reverse deviance bounds in
(20) follow by Taylor expansion near equality, and by
$A(y,r)\le C(1+\log^+(y/r))A(r,y)$ away from it. Mixing changes
the second argument by $O((r+y)/n)$.

Call an occupied bin of length below $n^{-2b}$ a spike. It can
contain just one observation, cannot touch another spike or an end
of the support, and hence there are at most $j$ of them. Every
other observation earns at most $2bL$. Any $j$ marked observations
can be isolated in width $w$, with at most one extra cut needed
in the gaps. The remaining observations earn at least $-L$ each.
Losing one spike would cost order $n^2$, so all $j$ are present.
Collapse them to marks. Changes of length at occupied neighbouring
gaps cost $o(1)$ in total, since each such gap extends at least
$n^{-b}-2n^{-2b}$ from a spike to another observation. Empty gaps
can be treated directly by integration. Conversely expanding marks
to width $w$ attains the path reward up to $o(1)$ in addition to the
spike reward. For fixed cuts the total change of training score on
mixing lies between $n\log(1-1/n)$ and zero by empirical optimality.

For odd $k$ this proves (19). For the loss, relative entropy splits
exactly into within-bin bias and the sum of $A(y,(1-1/n)r+l)$ for
the actual bins, since both mass vectors sum to $n$. At the spikes
this latter sum contributes $j+O(1)$, even allowing $|\log w|=n^2$.
The remaining replacement errors are $o(1)$.

For even $k$ one gap can have an extra free cut. If the gap contains
observations, move the cut to the nearest observation and mark it.
The change costs $O(L)$ in reward and $O(L^2)$ in loss. Indeed
the movement is $O(L/n)$, at most one count changes on either side,
and a piece of mass $y\gg L$ has $r\asymp y$. For smaller pieces
use the preceding deviance bounds and $y=O(L)$, including when the
piece becomes empty. If the gap was empty simply erase the cut.
To return from $j+1$ marks to $j$, unmark an observation between
two gaps of combined length at most $2/j$. On this union $B_I=O(n/j^3)$
and the centred log term is $O(L)$ by integration by parts and the
interval bound. Thus the same error allowances apply. In the reverse
direction a redundant cut in a sufficiently wide bin cannot decrease
the raw likelihood. This proves (19)–(20).

Up to $k=1/(2w)$ refine the $n$-spike trial to any larger feasible
count in this range, since some width is at least $2w$ before each
split. Above this range equal widths are at most $2w$. Hence at most
$O(n)$ total log reward is lost against the singleton upper bound
in either case. Even one observation in a nonspike would cost more.
Off the good event use $0\le D_k\le CnL$ and $|V_k|\le C n^3$ for
**all** counts without any union bound over the exponentially long list.

### The remaining training problem

**Paper.** Continue with (18). Use $h=1/d$ and put
$$
 a=f'^2/(24f),\quad b=(\int a^{1/3})^3,\quad
 u_0=(2b)^{1/3},\quad G(u)=b/u^2,\quad g_0=G(u_0)=u_0/2 .
$$
On compact positive ranges of $z=j/d$ the path reward in $T$ units
converges uniformly to
$$
 v(z)=\max_{0<u\le z}\{-G(u)+\min(z-u,z/2)\},
 \qquad u(z)=\min(z,\max(u_0,z/2)).
 \tag{21}
$$
The second expression is the unique maximiser. For paths within
$O(L)$ of optimality the number of long gaps divided by $d$ tends
uniformly to $u(z)$ and $B/T$ to $G(u(z))$. All three errors are
$O(L^{-1/10})$ except on events of probability $O(n^{-10})$. In
particular the best approximation term alone stops improving at
$u_0$ for a while. One cannot deduce the forward loss curve by
adding the training gain to this term. An empty gap gains $y$ and
costs about $Ly$.

#### Scan bounds

Here and in the proof below a bound with high probability can have
failure probability $O(n^{-A_0})$ for any fixed $A_0$, changing
constants. We give details of the precision used. Work in coordinates
$nP([0,t])$, on $[0,n]$, first with a rate-one Poisson process, then
condition on $n$ points at cost $O(\sqrt n)$ in failure probability.
Gap lengths in these coordinates are $y$. For long gaps use the
definition $y\ge n h/L^6$.

* Uniformly over paths, disjoint groups consisting of one gap or two
  consecutive gaps have total excess of their $A$ sums above
  $x+C\log L$ per group at most $d/L^{100}$. For long single gaps
  the same holds above $C\log L$. For groups of up to three touching
  gaps of lengths at most $L^4$ the first bound still holds.
* For lengths up to $n^{.025}$ the triple bound holds with threshold
  $1.05x$ and at most $O(d n^{-.005})$ exceptions. For the first
  pair bound at threshold $.995x$, on an interval of length
  $\asymp n^{.09} n h$, allow $O(n^{.09+.005})$ exceptions.
  Fixed artificial endpoints of such intervals can just be charged
  $O(L)$ each.
* $|X|\le C(n^{1/3}+\sqrt{B n^{1/3}})$ simultaneously. Apply
  [the cell proof of (8)](fit-then-count.md#uniform-control-of-the-cross-term)
  to $\log f$, whose squared deviations from $\log f_I$ are
  controlled by the KL bias. Omitting the marks at the ends in
  integration by parts is allowed by taking one-sided limits.
  The local oscillation sum there is bounded with high probability
  by truncating at $C L$ on the squared scale and applying Bernstein
  on independent Poisson cells. The same argument on one of the
  preceding large intervals gives the local bound with $n^{1/3}$
  replaced by $O(n^{.09} L^{1/3})$.

Here is a verification of the scans. For small gaps of length at most
$L^{12}$ anchor at a point and use successive exponential spacings in
either direction. For fixed $r$ the length has law $\Gamma(r+1,1)$.
On the event of the interval bounds only polynomially many choices
in $L$ of $r$ are needed. Its density is
$e^{-A(r,y)}r^r e^{-r}/r!\le e^{-A(r,y)}$, also for $r=0$.
For touching gaps multiply the densities. Charge the two end
groups separately at $O(L)$ each. For larger lengths group by
dyadic size $Y$, specifying endpoints on grids of step $Y/L^6$. A shared
endpoint uses the finer scale. Rounding changes $A$ by $O(1)$
on the interval event, by the centred count bound on the end cells
and Taylor expansion. At fixed endpoints the Poisson Chernoff bounds
give $2e^{-s}$ at level $s$, and independence gives the product for
the two rounded intervals. Sum over integer levels up to $C L$.
For a mixed pair anchor at the shared observation, use the exact
small gap on one side and a rounded length on the other. These sides
are independent under the Poisson law with that point inserted.

Thus on a region of length $R$ the expected number of witnesses at
level $s$, restricted to the indicated bounds, is at most
$C(R+1)L^C e^{-s}$. For a single long gap replace $R$ by
$R/(n h/L^6)$. For three gaps of length at most $n^{.025}$ insert
the two internal points and integrate their separation up to
$n^{.025}$. Pay this extra factor for their locations. Use a fixed
Poisson count inside and the two independent outside scans.

To upgrade the probability, disjoint groups can be
thinned to every other group to avoid shared outer points. For
rounded witnesses retain the full rounding cells at each end. Of
groups with the same dyadic sizes and type a bounded fraction have
disjoint enlarged supports, by taking every fourth one. Small gaps
with specified labels need only the actual interval, with endpoints
inserted. On disjoint supports the integral for $m$ unordered
witnesses is bounded by the $m$th power of the single integral
divided by $m!$. This follows by the Poisson insertion formula for
the specified points and independent increments on the remaining
intervals. For mixed groups fix the size classes including the
small widths (put widths below one in one class) and use the exact
support on the small side. The losses of polynomial factors in $L$
are absorbed by the thresholds. Taking $m$ larger than the mean
bound by a power of $L$ gives the asserted failure probabilities,
since $1.05x-x>.033 L$. The same counting with a deterministic
grid for one large interval at either side of a point uses only
$L^C$ choices per anchor.

#### Optimising the training reward

The bias on length $l$ in physical coordinates is
$a(t)n l^3(1+O(l))$ at either endpoint $t$. With $j\asymp d$, the
scan and cross bounds imply $B=O(T)$ by comparison with equal
lengths rounded to sample points. Thus $\max l=O((T/n)^{1/3})$.
Short gaps cover length $O(L^{-6})$. Jensen on the integrals of
$a^{1/3}$ over the long gaps gives $B/T\ge G(u)-O(L^{-5})$ for
$u$ their count divided by $d$ (first use the multiplicative form
to keep $u$ away from zero). Pair off consecutive short gaps in
each run. There are at most as many odd runs as long gaps plus one.
The scan gives the minimum in (21), with total error
$O(T\log L/L)$. The cross bound costs $O(T L^{-1/3})$.

Conversely use equal increments of $\int a^{1/3}$ for the long
gaps. At a prescribed boundary use either a nearby point or two
consecutive points enclosing a spacing of length $x-O(\log L)$.
Every window of length $n h/L^{10}$ has such a spacing with high
probability. Test disjoint intervals of length $x-C\log L+2$
with one point in each end unit and none inside, using a grid of
windows and $C$ sufficiently large. This attains the optimum with
the indicated rounding errors, since $u(z)\ge z/2$ and an extra
end cut costs $O(L)$. Strict convexity of $G$ on compact ranges
bounds the error in $u$ by $O(L^{-1/6})$ and then gives the
asserted bias bound.

#### An upper trial without expensive gaps

**Paper.** At $j/d\to z$ with $0<z<u_0$ the loss in (20) divided
by $T$ converges in mean to $G(z)$. We need a stronger bound on
empty gaps than the vanishing fraction given by (21).

On the good event the long gaps have asymptotically equal
$a^{1/3}$ integrals in mean square in units of $1/d$, by the
Jensen deficit just proved (use $t^3-3t+2=(t-1)^2(t+2)$).
Consequently for every fixed $m$ there are order $d$ disjoint
runs of $m$ consecutive such gaps with each integral arbitrarily
close to the target in these units. Replacing $m$ by $m+1$ equal
increments there earns at least $(1+\epsilon)x$ per extra mark
in all but $o(d)$ of these runs, for some $\epsilon>0$. Indeed
the limiting bias saving in units of $x$ is
$G(z)m[1-(m/(m+1))^2]/z$, tending to $2b/z^3>1$. Round to nearby
points. Old long noise totals $o(T)$, new noise is nonnegative,
and the cross terms summed in absolute value are $o(T)$ by the same cell bound.
The runs can be changed independently.

There are at most $O(d n^{-\eta})$ empty gaps for some $\eta>0$.
To check this, consider an empty gap away from the ends. If a
neighbour has $y>n^\alpha$ merge the empty gap into it, releasing
one mark and losing at most its own $A+o(L)$. Here $\alpha>0$ is
arbitrarily small and fixed. The neighbour has $r/y=1+o(1)$ and
$f$ varies by $o(1)$ on it. Otherwise merge the three gaps into
one, releasing two marks. All such triples have summed $A$ at
most $1.1x$ with the stated number of exceptions by the scan above,
taking $\alpha<.02$. The new noise is nonnegative and bias and
cross changes are $o(1)$. A single empty gap exceeds
$(1+\epsilon/2)x$ only $O(d n^{-\eta})$ times, by the single scan
at this higher threshold. Use a disjoint subcollection of at least
a fixed fraction of the remaining changes. There are $o(d)$ such
gaps by (21), so there are enough spare runs to spend the released
marks. The $O(L)$ tolerance allows only $O(1)$ profitable changes.

Finally the nonempty short gaps number $O(d L^{-1/10})$ and each
costs $O(L\log L)$, while the long gaps cost $o(T)$ by the scan
and (20). Thus (20) gives the claimed upper trial, also in mean
by the crude bound on bad samples.

### Comparing all counts with priced paths

**Paper.** We need concentration of the remaining training reward
and a way to compare short gaps in the fit with empty spacings.

#### Concentration of the reduced reward

With high probability, simultaneously for $cd\le j\le n$,
$$
 |V_k-E V_k|\le n^{.02}\sqrt j.
 \tag{22}
$$
Here is a moment proof for $F_j$. On the good events above
$B\le C j L$ for its optimiser. Indeed $\sum A\le C jL$.
For a trial put marks near equal divisions with $\lceil cd\rceil$
parts and add arbitrary marks up to $j$. Refining and removing
the newly marked observation costs at most $C L$ per mark by
the minimum spacing bound. Apply (18).

Replace observation $i$ by an independent point. If both samples
are good, the positive decrease of $F_j$ is at most $C L$.
Deleting an unmarked point removes it from its gap. If deleting
a mark, mark the next unmarked observation on one side, passing
over a run of marks if necessary. The intervening gaps are empty.
Only the ends of the run can change nonzero terms, with endpoint
moves of $O(L/n)$ there. If all observations were marked, mark
the replacement. Use the change bound in (19), including insertion
into any gap. For unmarked deletion the decrease is at most
$$
 C\{q(I_i)+q(I_{\rm new})\},\qquad
 q(I)=\begin{cases}
 L& y\le C_0 L,\\
 l+\sqrt{L/y}& y>C_0 L .
 \end{cases}
$$
Use the old path for both gaps. Differentiate $r\log(r/(nl))$
in the count and subtract $\log f$ at the observation. The constant
one cancels, and the count bound applies for $C_0$ large. Thus
the sum of conditional squared positive decreases on good pairs
is $O(jL^3)$ since $\sum(r+y)q(I)^2\le C(j L^3+B)$.

Clip $F_j$ at $\pm n^4$. Outside the good events use this bound
with failure exponent as large as needed. Clipping is harmless in
mean by the minimum spacing tail. Write $Z$ for the centred clipped
variable and $Z_i$ for its resampled version. Apply Efron–Stein to
$|Z|^p$, $p$ a power of two. By exchangeability take only $Z>Z_i$
in each pair. The squared difference of powers is at most
$C_p(Z-Z_i)^2(|Z|^{2p-2}+|Z-Z_i|^{2p-2})$. Consequently
$$
 E|Z|^{2p}\le(E|Z|^p)^2+
 C_p j L^3(E|Z|^{2p-2}+L^{2p-2})+o(1).
$$
Starting with Efron–Stein on $Z$, induction and Hölder give
$\|Z\|_{2p}\le C_p\sqrt j L^2$. Take $p$ large and apply (19)
and a union bound. This gives (22).

For $j<cd$ include the possible extra free cut. The optimal
deterministic bias $B^*$ with that many gap pieces is of order
$n/(j+1)^2$ by Jensen and equal lengths. Outside the deterministic
spike reward the training value is
$$
 -B^*+O((j+1)L+n^{1/3}+\sqrt{B^* n^{1/3}}).
$$
Use (18) with the extra piece if present and maximise the upper
bound over $B\ge B^*$. For a trial round the bias-minimising cuts
to observations, dropping repetitions. Moving a cut by $O(L/n)$
costs $O(L)$ in bias by testing the old population heights.
Refine to the required count, leaving one cut free when appropriate.
The estimate holds also in mean. The loss is at least a fixed
multiple of $n/(j+1)^2$ by projection. Thus for $c$ sufficiently
small both selectors exclude this range by the upper trial.
For $j>dL^2$ use $D_k\ge j-O(L^2)$, (22) and the bounds past
$2n+1$. Henceforth take $cd\le j\le d L^2$.

#### A deterministic price for each count

Use independent Poisson blocks in probability coordinates of
equal length $R\asymp n^{.09} n h$. Within each take paths as
in (18) with the block ends as fixed endpoints. **Use the
deviance expression on the right of (18)** for the block reward.
If the block contains $N$ points and $m$ marks, this means
$$
 F^{\rm block}=\sum_I r\log(r/(nl))-\sum_{i\text{ in block}}\log f(X_i)+R-N .
$$
Indeed $\sum_I(y-r)=R-N+m$. The offset has mean zero, cancels
in the sum upon conditioning on $n$ points, and is the same
for every choice of marks. It is essential in bounding fluctuations of the
unconditioned block values. It stays fixed when varying spacings
at fixed $N$. In the block calculations write $F$ for this reward
and $W(p)$ for the sum of the block maxima of $F-pm$.
Expectations of block quantities are **Poisson expectations**.
Put $t=n^{-.072}$. For each indicated $j$ there is a deterministic $p=p_j$ satisfying
$$
 .499x\le p\le C_c x,\qquad
 |F_j-E W(p)-pj|\le d n^{-.08}
 \tag{23}
$$
with high probability. Cutting a near-optimal path into blocks
gives a competing family with total priced shortfall at most
$O(d n^{-.08})$. When $j/d\to u_0$, $p_j/x\to1$.

All the local bounds below allow additional rewards bounded by
$2t$ per gap. At the lowest price pair successive gaps and use
the local $.995x$ scan. For a trial use $O(n^{.09})$ roughly equal
lengths. The cross bound absorbs half the bias and the coefficient
left against $m$ is at least $.001x$ for large $n$. Thus uniformly
at the stated prices the maximisers have
$$
 m\le C n^{.095},\qquad |\max(F-pm)|\le C_c n^{.095} L .
$$
Every optimal gap has physical length $O_c(h)$. Splitting a longer
one near its middle wins at least
$c_1 n l^3-C(\sqrt{n l^3 L}+L)$ by strict slope, integration by
parts and the count bound. These estimates have arbitrarily large
polynomial probability exponents. Block values and counts have
polynomial bounds in every fixed moment by Poisson tails and the
minimum spacing bound. Thus truncation costs negligible expectation.
Independence and Hoeffding give errors $o(d n^{-.08}/L^2)$ with
high probability for sums of block values or chosen counts.
Indeed there are $O(d n^{-.09})$ blocks. These bounds survive
conditioning on $n$ for any polynomial list of deterministic prices.

Minimise $E W(p)+pj$ over this price range. The minimiser is
interior. At the lower price a trial with $d L^4$ marks, alternating
long gaps with empty spacings as in (21), earns at least
$.0005x d L^4$ after pricing. The same boundary windows still fit.
At most $2dL^2$ marks could earn only $O(dL^3)$, so even the
smallest optimal count has larger mean than $j$. At the upper
price compare to $cd/2$ marks spread evenly. The single-gap
bound $A\le C L$, cross bound and trial bias $O_c(T)$ force even
the largest optimal count below $cd$ in mean for $C_c$ large.
Left and right derivatives of the expected maximum are negatives
of expected largest and smallest counts, by domination by the
point count. Randomise independently between these choices in
each block so the sum has mean $j$.

Inserting a fixed boundary only improves ordinary gap likelihood.
Conversely move each artificial boundary to an adjacent unmarked
observation and mark it, at cost $O(L)$ per boundary as in (19).
If the two adjacent pieces are empty erase the boundary. Adjust
the resulting count by adding marks or deleting cheap marks as
in (19) at $O_c(L)$ per change. This proves (23), since
$d n^{-.09}L=o(d n^{-.08})$, and the assertion about shortfall.
Apply (23) and $F_i\le W(p_j)+p_j i$ at neighbouring macroscopic
counts $i$. Two secants of (21) give the last assertion since
$v'(u_0)=1$.

#### Trading a high gap for an empty one

In a family of block paths let $H$ count gaps with $y\le L^4$
and $A\ge .994x$. Let $H_1$ count those containing an elementary
spacing (between successive observations) of length at least
$.995x$. Let $Q$ count empty gaps with $y\ge .994x$.
For **optimal priced** paths at any price in (23), including
deterministic extra gap rewards bounded by $2t$, we claim
$$
 E H\le C L^{.9} E Q+O(d n^{-.001}),\qquad
 E H_1\le C E Q+O(d n^{-.001}).
 \tag{24}
$$
These estimates use the expectation over unconditioned blocks.
The distinction between $L^{.9}$ and $L$ matters for the first one.

Use three grids of cells of length $U=L^{24}$ with shifts
$0,U/3,2U/3$. The midpoint of each counted gap lies within $U/6$
of some cell centre. Since $U/6+L^4/2<U/4$ eventually, the entire
gap lies in that cell's middle half. Ignore cells within $3n^{.025}$
of block ends, including incomplete cells. Even counting all
points there costs $O(d n^{-.09}(n^{.025}+U))$ in expectation,
including a constant per block for gaps at the fixed endpoints.
Condition on the exterior and the
cell count, which may be restricted to $U\pm\sqrt U L$ by
Poisson tails. On a subwindow of length $O(L^6)$, for counts
$O(L^6)$, the conditional law has density ratio $1+o(1)$ against
the rate-one Poisson law, uniformly. Divide the probabilities
for the remaining count outside the subwindow and for the full
cell count, using Stirling. Larger counts are negligible. The
same comparison holds after prescribing up to two internal points
by the factorial density formula.

For integer $s$ from $\lfloor .994x\rfloor$ to $\lceil1.01x\rceil$,
the conditional probability of a gap in the middle half with
$y\le L^4$ and $s\le A<s+1$ is at most
$$
 C U e^{-s} L^{.9},
 \quad\text{or}\quad C U e^{-s}
 \text{ if the large elementary spacing is required}.       \tag{25}
$$
Cover the middle by overlapping windows of length $4L^4$ and
use the preceding Poisson comparison there. For $r\le L^{1.35}$
integrate the gamma density from the scan proof, now keeping
the factor $C/\sqrt{r+1}$. In the indicated band
$|dy/dA|\le C(1+\sqrt{r/L})$ on either branch, by the formula
$1/|1-r/y|$. Summation costs $O(L^{.85})$. For larger $r$,
$y\asymp r$. For dyadic $Y\le y<2Y$ use endpoint cells of length
$Y/L$. There are $O(U L^2/Y)$ boxes. The probability per box
is at most $C e^{-s}$. Indeed for either tail take the exponential
tilt $\lambda=\log(r_0/y_0)$ at level $A(r_0,y_0)=s$ for the
representative length. Then $|\lambda|=O(\sqrt{L/Y})$ and
$\lambda r-y(e^\lambda-1)\ge s-O(1)$ on that tail anywhere in
the box. The loss in the exponent is $O(Y(\sqrt{L/Y}/L)^2)$
by Taylor expansion of the optimal tilt. The exponential likelihood
ratio on the fixed core has expectation one. On each end strip
its running supremum has bounded expectation by the $L^2$ martingale
inequality since $(Y/L)(e^\lambda-1)^2=O(1)$. Multiply by independence.
This costs $O(L^{.65})$ after dyadic summation. For the second
bound in (25) use the gamma calculation for *all* $r\le C L^4$.
Conditional on $y$, the $r+1$ spacings are uniform on the simplex.
The additional factor is at most $(r+1)\exp(-.995x r/y)$,
summable with the preceding bounds since $y\le C(r+L)$.

We give the local replacement details to justify using (25) after
optimisation. Discard high gaps above $1.01x$, or with another
disjoint gap of $A>.15x$ within distance $2n^{.025}$ and length
at most $n^{.025}$. For this exclusion allow the cell edges as
additional fixed endpoints. The discarded expectation is
$O(d n^{-.001})$. Indeed use the insertion estimate for the high
gap and the independent scans on either side. The latter cost
at most $n^{.025} L^C e^{-.15x}$ per side, including scans anchored
at the high gap. Fixed cell edges within a gap are not used in
this exclusion. The same estimates allow us to suppose there is
only one high gap **of the winning path** in the cell. Throughout
we can discard failures of the global interval and spacing bounds with arbitrarily large
polynomial exponents. When conditioning on the exterior we need
only those bounds on exterior intervals, allowing the cell edges.
They extend across the cell on the good interior events below by
splitting at its ends.

In an optimiser using a retained high gap both neighbouring gaps
have lengths at least $n^{.01}$. For a shorter neighbour look
one gap further out. If this next gap has length at most
$n^{.025}$, merge the two. They lose at most $.30x+O(1)$ while
saving $p$. If longer, absorb the shorter neighbour into it,
losing at most $.15x+O(1)$. Indeed moving a long end over mass
$u\le n^{.01}$ changes its deviance by
$O((u+L)\sqrt{L/n^{.025}}+(u+L)^2/n^{.025})=o(1)$.
The change in $B+X$ is $o(1)$. Indeed this sum on
a gap is $\sum_{i\text{ inside}}\log(f(X_i)/f_I)$. At physical
length $l$, the $O(u+L)$ points entering or leaving cost
$O((u+L)(l+u/n))$ and the change of $\log f_I$ on the retained
points costs $O((nl+L)u/n)$. Both vanish even for $l$ as large
as the physical block length. The same estimates apply to
moving an end by $O(U)$ if the neighbouring mass is at least
$n^{.005}/2$, with that lower bound replacing $n^{.025}$ in
the deviance estimate. These comparisons concern the residual score,
including a bounded change in the mark term. A move need not
include any new marks inside the absorbed interval.

Now keep the exterior and count fixed. With conditional probability
at least $c U e^{-s}$ we can plant an empty spacing in the middle
half with length $e\in[s+10,s+11]$ and the following properties.

1. Gaps of length at most $n^{.025}$ near the cell disjoint from
   this spacing have $A\le .20x$.
2. Every other gap containing the planted spacing with both ends
   within $2n^{.005}$ of the cell has $A\le e-2$.

To verify this, integrate over the two end points with no point
between. Their mean number is comparable to $U e^{-s}$ and
the second factorial moment is $O((U^2+U)e^{-2s})$ by insertion,
including a shared endpoint. Given these endpoints and the void,
the remaining points are uniform off the void in the cell.
For this argument restrict the cell count further to
$U\pm .14\sqrt{U L}$. The previous uniform conditional bound (25)
and the Poisson tail $2\exp[-(.0098+o(1))L]$ discard only
$O(d n^{-.001})$ expected high cells (even multiplying by a
polynomial in $L$ for multiplicity). For internal disjoint scans
up to length $L^5$ use the small-window comparison, giving
$A\le C\log L$ simultaneously with probability tending to one.
For longer intervals the conditional mean shift is at most
$(.14+o(1))y\sqrt{L/U}$. Conditional binomial Bernstein on a
unit grid in the cell gives a further $O(\sqrt{y\log L})$
uniformly, including rounding. Thus $A\le .03x$ for all
internal disjoint intervals. Joining to the retained exterior
at a cell edge costs at most $.15x$ more by subadditivity.
Only intervals with sample endpoints excluded, or fixed cell
edges, are needed.

For the second property, an enlargement by $r\ge1$ observations
has extra length $u$ distributed locally as a sum of $r$ exponential
spacings, with $r+1$ choices of the two sides. Use
$$
 A(r,e+u)=e+A(r,u)-r\log(1+e/u).
$$
For $r\le L^5$, the same conditional comparison and gamma tails
give $A(r,u)\le C\log L$ simultaneously, and at most $.1\log L$
for any fixed finite range of $r$, with probability tending to one.
Since $u\le2r+C'\log L$, first take the finite range sufficiently
large and then $n$ large. The subtraction exceeds the error by
at least 2. For larger $r$ the planted spacing changes the deviance
by $o(1)$, and the two disjoint sides cost at most $.40x+O(1)$
by subadditivity of $A$ (the log-sum inequality). This proves
the two properties.

Under this replacement the priced optimum must use the planted
spacing. In fact a path with at most one mark within $n^{.005}$
of the cell can be copied back to the old sample for $o(1)$
change in reward, moving a mark inside the cell to the same rank
if necessary. If the single mark is close to a margin of that
neighbourhood, only the gap crossing the cell changes. More
explicitly, use the same rank for an internal mark and unchanged
exterior marks. The affected gaps have length at least
$n^{.005}-O(U)$, and their counts are unchanged. In (18) their
deviance changes by $o(1)$ by the end estimate, and moving the
$O(U)$ points within the cell costs $O(U^2/n)$ in the log-density
terms. On the other hand the original winner can replace its high
gap by the planted one, gaining at least $8$ up to $o(1)$, since
its neighbours were long. Thus a new winner must have two nearby
marks. A gap between consecutive such marks disjoint from the
plant loses by the preceding merge test if it has a second disjoint
neighbour on the side away from the plant (merge two at cost at
most $.40x$, or absorb into a long one). This test works also
if all nearby marks are on one side. The only possibility is a
gap containing the plant. Its neighbours again have lengths at
least $n^{.01}$ by the same test. The second property then forces
the planted gap itself by moving its ends. All the extra rewards
on the affected gaps are $o(1)$.

For a fixed exterior and count for which a retained winner in the
band is possible, this proves a lower bound $c U e^{-s}$ for an
optimal empty gap in the indicated shifted band. Compare with
(25) and sum. Each planted spacing is counted in at most two
shifted bands and at most one cell per grid. This proves (24).

#### What small forward loss forces

Let a path from (19) have $D_k\le C T$. Then with high probability,
simultaneously for all such paths,
$$
 H=O(d L^{-.05}) .                                           \tag{26}
$$
Here count the gaps before splitting at block boundaries, changing
either statistic by at most twice the number of blocks. To see
this, give the priced optimisation the additional reward
$t(L^{-.95}H-Q)$. Its expected optimum is at most $E W(p)+
O(t d n^{-.001})$ by (24) on its own winner. Both optimal values
concentrate as in (23). Apply the upper test to the split path,
using (23) and $Q\le C D_k/L^2+O(1)$ before splitting, by (20).
Since $n^{-.08}/t=n^{-.008}$ this proves (26).

This localises the count. First suppose $j/d$ is unbounded.
A trial alternating empty and long gaps as in (21) gives
$F_j\ge (1/2-o(1))x j$ for $j/d\to\infty$, $j\le dL^2$.
On the proposed path the gaps with $y>L^4$ have total
$A=O(T)$, by the reverse Taylor comparison with (20).
Among the others, group each run into triples followed by at
most one pair or single. Charge also one following large gap as
a slot, with one end exception. A run of length one costs at most
$.994x$ in noise except for (26). A run of length $m\ge2$ costs
at most $\lceil m/3\rceil(x+C\log L)$ apart from the scan excess,
and $\lceil m/3\rceil/(m+1)\le2/5$ for $m\ge2$.
Thus $F_j\le(.497+o(1))x j+O(T)$ by (18), a contradiction.
So $j/d$ is bounded on this loss range.

For compact $z=j/d$, $u(z)\ge z/2$ implies that the short gaps
in (21) must saturate the **single** scan in aggregate. The deficit
from $x$ per short gap is $O(T L^{-1/10})$ by (18), (21) and
the long scan. Hence the number with $A<.994x$ is $O(d L^{-1/10})$.
By (26) only $O(d L^{-.05})$ short gaps can have $y\le L^4$.
The other short gaps contribute $(1+o(1))A$ to (20) up to a
negligible additive error by the count bound and Taylor expansion.
Consequently
$$
 D_k/T\ge G(u(z))+z-u(z)-o(1).                               \tag{27}
$$
The right side without the error has unique minimum $g_0$ at
$z=u_0$. Below $u_0$ use $G(z)$, from there to $2u_0$ it rises
linearly, and beyond that $z/2\ge u_0$. Together with the upper
trial this gives the hindsight limit in mean and in probability,
and the minimum mean loss, in $T$ units.

### Empty gaps after selection

**Paper.** A small mean loss at a deterministic count need not
bound realised loss at a data-chosen count. Here one can transfer
the bound by slightly stretching the large elementary spacings.
The blocks in (23) are long enough to pay for their artificial
ends and short enough that stretching hardly changes each block law.

By (22), the upper trial and (27), there is a deterministic
$\epsilon_n\downarrow0$ such that with high probability perfect
CIC chooses from
$$
 \mathcal J_n=\{k:cd\le j\le d L^2,\quad E D_k/T\le g_0+\epsilon_n\}.
$$
Indeed the uniform score errors are $o(T)$ there and the outer
ranges were excluded above. Uniformly on this deterministic list
$j/d\to u_0$ and the expected number of empty gaps in the path
of (20) with $y\ge .994x$ is $o(d/L)$. To see this, on a set
of probability tending to one (27) bounds all losses from below
by $(g_0-o(1))T$, and outside any neighbourhood of $u_0$ by
$(g_0+\delta)T$ for some $\delta>0$. Use this first for count
localisation, then subtract $B$ from (20) using (21) in mean.
Each indicated gap costs at least a constant times $L^2$.

For each such $k$ take $p=p_j$ in (23), so $p\ge .999x$
eventually. Let $W^-$ be the sum of the block maxima at this
price with the extra charge $tQ$ for large empty gaps.
Then
$$
 0\le E W(p)-E W^- = o(t d/L),\qquad E Q^- = o(d/L),          \tag{28}
$$
where $Q^-$ counts them on these charged winners. Indeed test
with the split path from (20) in the conditioned experiment.
Use (23), the concentration around the Poisson means for both
values, the negligible boundary count and the preceding mean
bound. Taking expectations on the good event suffices because
the difference of the means is deterministic. Now
$W(p)\ge W^-+tQ^-$ on the Poisson blocks. By the second bound
in (24), $E H_1^-=o(d/L)$ too.

#### A derivative detecting large empty gaps

Given the Poisson count $N$ in one block, generate ordered points
by independent mean-one exponentials $E_i$, $1\le i\le N+1$,
normalising the spacings by $R/\sum E_i$. Denote this factor by
$\alpha$. It is $1+O(L/\sqrt R)$ with high probability in every
block. Include the end spacings. Choose a smooth increasing
function $b_L$ which is zero below $.9955x$, one above $.9965x$,
with first two derivatives bounded by a constant. Put
$J=\sum_i b_L(E_i)$ in this block. With high probability even
the number above $.9955x-1$ is at most $n^{.094}$ per block by
binomial tails. The sum of these bounds over blocks is
$O(d n^{.004})$.

Change the exponentials, before normalisation, to
$E_i+s b_L(E_i)$, $|s|\le t$. Keep a given list of marked
**ranks**. Its derivative at zero is, up to an error specified
below,
$$
 Y=\sum_{I}\sum_{i\text{ in }I} b_L(E_i)(1-r_I/y_I).
 \tag{29}
$$
Indeed in probability coordinates the exact expression from
the first term of (18) with $l=y/n$ is
$J(N-m)/\sum E_i-\alpha\sum b_L(E_i)r_I/y_I$.
Returning to physical lengths changes the derivative by
$O(JR/n)$, as does the reference in (18). Each point moves at
speed $O(J/n)$ in physical coordinates and the divided difference
of the inverse CDF is positive with bounded logarithmic derivatives.
Where a spacing is moved $y_I\ge .995x$ and $r_I/y_I=O(1)$.
Thus for the charged winners or the competing paths of (23) the
total derivative error over blocks is $o(d/L)$, using
$O(J(L/\sqrt R+m/R+R/n))$ per block. The same linearisation
over $|s|\le t$ costs an additional $O(t\sum J)$ in the
difference quotient. Indeed each affected length changes by a
relative $O(t)$, including the common normalisation. All sums of
$Y$ below are over the blocks.

Two bounds for (29) suffice:
$$
 E |Y^-|=o(d/L),\qquad
 Y\ge \#\{\text{empty gaps}\}-o(d/L)
 \quad\text{on the competing split paths}.                    \tag{30}
$$
Here $Y^-$ uses the charged winners. The second bound holds with
high probability simultaneously for the indicated counts. We supply the details, since an elementary
spacing can lie inside a nonempty gap.

* In either family, at most $O(d n^{-.005}+d n^{-.08})$ gaps with
  $y\le n^{.01}$ have $A<.997x$, up to $O(1)$ end gaps per block.
  If one neighbour has length above $n^{.025}$ absorb into it as
  in (24). The reward loss is at most $.997x+O(1)$ and one
  saves $p$. Physical lengths are at most $R/(n\min f)$ here,
  enough for the moving-end estimate. Otherwise merge three,
  using the $1.05x$ triple bound and saving $2p$. Take disjoint
  changes by keeping a fixed fraction. The shortfall in (23)
  bounds their number on the competing paths and optimality
  excludes them on the charged paths. The scan estimates apply
  separately to the two families with high probability also in
  the Poisson experiment. Each such small gap carries at most
  one active spacing apart from negligible exceptions, as below.
* Two spacings above $.995x$ within distance $2n^{.01}$ occur
  only $O(d n^{-.01})$ times with high probability. Also discard
  the same order of active spacings with a disjoint adjacent-side
  interval of length at most $n^{.01}$ and $A>.20x$ within that
  distance. Use insertion as in (24), costing at most
  $C n L^C e^{-.995x} n^{.01}e^{-.20x}$ in expectation.
  For high probability group the line into cells of length
  $4n^{.01}$ and use independent triples of cells by residue
  class. Each bad cell carries at most $O(n^{.01})$ points on
  the count event, and a binomial tail for the number of bad
  cells suffices. Fixed ends cost at most $O(n^{.01})$ spacings
  per block. For every remaining active spacing, a gap containing
  it with $L^4<y\le n^{.01}$ has $A<.997x$: the spacing itself
  has length $O(L)$, so removing it and its endpoints changes
  deviance by $o(1)$, and the two sides together cost at most
  $.40x$. At $y\le L^4$ a surplus $r>y$ with $A\ge.997x$ is
  equally impossible. Removing the spacing and up to two points
  increases a surplus deviance apart from $O(\log L)$ for the
  points (apply the count change first at the original length).
* At $y>n^{.01}$ the absolute contribution per active spacing
  is $O(\sqrt L n^{-.005})$, summing to $o(d/L)$. The remaining
  contributions are nonnegative, at most one per gap counted
  by $H_1$, and exactly one for empty gaps of length at least
  $.997x$. End effects satisfy the same negligible bounds.
  This proves (30) by (28) and (24). For integrability on exceptional
  events one may use the exact derivative instead of (29):
  $b_L(E_i)>0$ requires $E_i\ge1$, and the exact derivative is
  bounded by a polynomial in the Poisson count. Equivalently
  truncate (29) off the good normalisation event.

#### Why the two secants agree

Write $W_s$ for the uncharged priced block sum on the changed
exponentials. Uniformly in the prices being used,
$$
 E(W_t+W_{-t}-2W_0)=o(t d/L).                                \tag{31}
$$
Here is the smoothing argument. For one exponential the squared
Hellinger distance to its changed law is
$O(t^2 e^{-.9955x})$, by changing variables in the exponential
density. The Jacobian is $1+s b_L'$ and the density ratio differs
from one by $O(t)$ only in the upper tail. Tensorisation and
Cauchy–Schwarz bound total variation per block by
$O(t\sqrt{R e^{-.9955x}})=O(n^{-.025})$, also after averaging
over the count.

Along this change the maximum of the finitely many path rewards
is absolutely continuous. Almost everywhere use the derivative
of any active path. At the changed argument its velocity uses
$b_L(E_i)$ instead of $b_L(E_i+s b_L(E_i))$, an $O(t)$ difference
only on the upper tail. The resulting derivative error per block
is $O(t n^{.094})$ on the good event by the same calculation
as (29). At the argument itself take a fixed measurable maximiser
and its derivative in the direction $b_L$. This function is
bounded by $C n^{.094}$ there, regardless of ties. The exact
polynomial derivative bound handles exceptional events under
either law (the density change also preserves polynomially small
tails by the same product second-moment estimate). Its expectation
therefore differs from that at zero by $O(n^{.094-.025})$.
Summing over $O(d n^{-.09})$ blocks gives $o(d/L)$. Integrating
over either sign of $s$ proves (31). The block sums $W_{\pm t}$
concentrate about their means to $o(t d/L)$ by the same bounded
block argument as in (23), including after conditioning on $n$.

Test $W_{-t}$ with the charged winners at zero. By (28) and (30),
$E W_{-t}\ge E W_0-o(t d/L)$. Hence (31) gives
$E W_t\le E W_0+o(t d/L)$. In the conditioned experiment test
$W_t$ with the competing split paths from (23). The derivative
lower bound in (30) and simultaneous concentration now give
$o(d/L)$ empty gaps on **all** these paths with high probability.
The conclusion depends only on the observations. The auxiliary
exponentials can be integrated out since the bound holds
for every near-optimal path on the good event.

Finally the number of short gaps with $y\le L^4$ is
$O(d L^{-.05})$ on this list even without assuming small realised
loss. For (26) first bound $Q$ by the empty-gap result just proved,
then use the same reward test. The high-price merge bound in (30)
handles the ones below $.994x$. Their nonempty forward cost totals
$o(T)$, and so does the empty cost by the maximum spacing bound.
Larger short gaps have total $A=o(T)$ by (21) and $j/d\to u_0$,
and the long scan costs $o(T)$. Thus (20) gives $D_k/T=g_0+o(1)$
simultaneously on the list. The $O(nL)$ bound off the good event
completes the proof in mean.

### Polynomial widths and smaller

**Paper.** The same conclusion holds for **every sequence**
$0<w\le n^{-K}$ with a sufficiently large fixed $K$, with the
density, fits, mixing and scoring of section 9. The exponent here
is a sufficient bound. This argument does not locate the transition
to other spacing regimes.

Only the reduction to paths and the estimates at the two ends of
the count list need changing. Fix the interval and spacing events
in that reduction with failure probability $O(n^{-20})$ and
minimum spacing $n^{-b_1}$, taking $b_1$ large and fixed. Use
$\delta=n^{-2b_1}$ as the spike cutoff and $a_n=\log(1/(nw))$.
All constants in what follows, except $K$, can be chosen independently
of $w$. Take $K>4b_1$ and increase it at the end. We justify the
bounds on the means for arbitrarily small $w$ below.

**Small counts.** For $k\le 2cd+2$ the number $q$ of spikes
may be less than $j$. Let $B_s^*$ be the minimum population bias
in total units over $s$ intervals. On the good event,
$$
 V_k=\max_{0\le q\le j}\{q a_n-B^*_{k-q}\}
       +O(k L+n^{1/3}+\sqrt{(n/k^2)n^{1/3}}).
 \tag{32}
$$
For the upper estimate use (18) on the remaining intervals with
ordinary, possibly free endpoints. An occupied nonspike has
$A\le C L$. Indeed for $y\ge C_0 L$ use the interval bound and
for $y<C_0 L$ use the same lower-tail spacing test as in the
proof of (19) with one point fewer, starting at the first
observation. Changing the count by one costs $O(L)$ since the
width is at least $\delta$. Empty bins have $y=O(L)$. Extend
the nonspikes to cover the spikes at bias cost $O(n k\delta)$
by testing the old heights. The cross bound applies also with
free endpoints by the same cell proof. The omitted spike terms
after subtracting $q a_n$ are bounded above by $O(k)$, using
the reference and the linear terms in $A$. This gives the upper
estimate as for the small counts following (22).

For a lower trial take the bias minimiser for $s=k-q$ and use
$q$ of its $s-1$ internal boundaries to isolate single observations.
Its smallest length is at least $c_1/s$. Indeed splitting the
widest interval at the middle saves at least a constant times
$n l_{\max}^3$ by strict slope. Merging the shortest into a
neighbour costs at most $C n l_{\min}l_{\max}^2$ by testing
the neighbour's height. If necessary split first and merge into
the adjacent half. Thus an arbitrarily small ratio is impossible,
and zero widths are excluded by strict improvement. Move the
chosen boundaries to observations within $O(L/n)$ and expand to
width $w$, with cost $O(kL)$ in bias. Formula (18) with the new
gaps and the nonnegative noise gives the lower bound. This proves
(32). Since $B_s^*\asymp n/s^2$ and the loss always dominates the
projection bias at $k$, the centred error in (32) still excludes
$j<cd$ for sufficiently small fixed $c$. Fix such a $c$ now.

**The relevant counts.** Suppose $cd\le j\le n$ and a fit has
$q=j-u$ spikes, $u\ge1$. There are at most $2u+1$ extra free cuts
in the gaps between spikes. We claim
$$
 V_k\le q a_n+F_j+C_c(u+1)L.                                \tag{33}
$$
Collapse the spikes to marks, extending their neighbours as before.
Within each gap erase empty pieces by merging into occupied ones,
if present. Each added empty piece has length $O(L/n)$, so the
cost is $O(L)$ per piece. Indeed for an occupied interval with
count $r$ extending mass by $v$, the loss is at most
$r\log(1+C v/y)$. Use $r\le C(y+L)$, $y\ge n\delta/2$ up to a
fixed lower density factor, and the same spacing bound for
$r-1$ when $y$ is small. More explicitly, if $y<L$ and
$v=O(L)$, $r\log(1+C L/y)\le A(r,y)+r\log(C' L/r)+r=O(L)$.
A completely empty gap is left as one piece.

Replace each remaining free cut by the last observation on its
left in that piece, marking it. These marks are distinct. Movements
are at most $O(L/n)$ and changes of count at most one per piece.
Expansions have the bound just given, contractions cannot hurt at
fixed count, and deleting one point costs at most $O(L)$ by the
polynomial bound on the original height. Thus the reward apart
from $q a_n$ is bounded by that of a path with between $q$ and
$q+2u+1$ marks plus $O((u+1)L)$. Bring the number to $j$ as in
(23). Each addition costs $O(L)$, each deletion at count above
$j$ costs $O_c(L)$ by the cheap adjacent pair. This proves (33).
But a $j$-mark trial earns at least $j a_n+F_j-O(1)$, including
when a redundant cut is needed. Since $a_n\ge(K-1)L$, choosing
$K$ sufficiently large excludes every $u\ge1$. With all $j$
spikes present (19) and (20) follow as before. For the spike
contribution in (20) use $n\delta\log(1/\delta)$ to bound the
error per spike uniformly, by monotonicity of $v\log(1/v)$ at
zero.

**Large counts and centring.** For $k\ge2n+1$ the earlier trials
still give $V_k=n a_n+O(n)$. Every point outside a spike costs
at least $a_n-2b_1 L$ against the upper reward $a_n$ per point.
Hence at most $C n/((K-1-2b_1)L)$ such points remain. The count
bound $y\le C(r+L)$ on their occupied bins shows that the total
true probability of all occupied bins is less than $1/2$ for
$K$ large, including the spikes. Thus $D_k\ge n L/2-O(n)$ by
the empty terms of the divergence decomposition, enough to exclude
all these counts simultaneously.

For clarity, no upper bound on $a_n$ was used implicitly in
taking expectations. Let $s$ be the smallest sample spacing,
including endpoints. On $s>10\sqrt w$ the centred remainder
$V_k-\min(j,n)a_n$ is bounded in absolute value by
$C n(1+L+|\log s|)$ for every count. Use the singleton trials
for the lower bound, and for the upper bound at most $\min(j,n)$
occupied intervals shorter than $s/3$, each containing one point.
Here define $j=\lfloor(k-1)/2\rfloor$ also beyond $2n+1$.
Since $\Pr(s<v)\le C n^2v$, the remainder on discarded events
has negligible mean by Cauchy–Schwarz. On $s\le10\sqrt w$ use
$C n(1+L+a_n)$ times the probability $O(n^2\sqrt w)$, uniformly
negligible for our $K$. The loss bound $D_k\le C nL$ is unchanged.
This proves the extension.

In particular, for this density there is no positive deterministic
lower scale $b_n$ giving a necessary condition $w/b_n\to\infty$
for perfect likelihood CIC to match hindsight over all small
width sequences. Take $w=\min(n^{-K},b_n/n)$. This leaves open
whether equivalence to hindsight can fail at intermediate widths.

### The corrected scores at the pair scale

**Paper.** At $w=1/n^2$ the corrected scores still track the mean loss curve.
For any fixed $K>0$ it holds throughout $n^{-K}\le w\le1$, with
any positive nonconstant continuous density that is $C^1$ up to
the ends of finitely many pieces. Keep the fits and scoring
convention of section 9. With $D_k,V_k$ as there, define the
deterministic curve $\rho_k=E D_k$. Then
$$
 E\max_{k\le 1/w}
 \left|\frac{\rho_k-(V_k-E V_k)}{\rho_k}-1\right|\to0,
 \qquad \frac{E\rho_{\hat k}}{\min_k\rho_k}\to1 .
 \tag{34}
$$
Here $E\rho_{\hat k}$ is the total risk of repeating the fit on
**fresh data** at the selected count. The first formula uses
the common random centring at $f$. At the pair scale the
same-sample loss $E D_{\hat k}$ and the hindsight denominator
$E\min_k D_k$ are still to be compared. In particular (34)
cannot rule out fluctuations of the empty-gap loss.

**Proof.** Write $R_k^0=n/k^2+\min(k,n)$ and let
$A_\pi=\sum_I A(r_I,y_I)$ for an ordinary partition with all
observations assigned. On the uniform interval event of section 7,
$$
 A_\pi\le C k L^2,\qquad
 V_k=A_\pi-B-X+O(1),\qquad
 |X|\le C(n^{1/3}Z+\sqrt{B n^{1/3} Z}).
$$
Use $X$ with the assigned endpoints. The first bound uses Taylor
expansion for $y\ge C L$ and $r\le C'L$, $y\ge (\min f)n^{1-K}$
otherwise. The second uses (18) without marked points and the
bounded training change on mixing. In the third, $Z$ is the
cell average of squared oscillations plus one as in
[the cross bound](fit-then-count.md#uniform-control-of-the-cross-term),
with $E Z=O(1)$ and $Z=O(L)$ on the interval event. The proof
there uses only Lipschitz continuity and comparison of within-bin
squared deviations with bias, both available for $\log f$ here.
An equal-bin trial thus gives $B\le C R_k^0 L^2$ for the fit when
$k\le n$. For $k>n$ use $B=O(n)$.

We first show $R_k^0\le C L\rho_k$. On a sloping interval the
projection bound gives $D_k\ge c n/k^2$. Also for every partition
$$
 A_\pi\le C L\left(1+\sum_I A(y_I,(1-1/n)r_I+l_I)\right).
$$
Indeed for $r/y$ bounded above, reverse the deviance by Taylor
expansion near one and comparison away from one, using the mixed
mass. The error near one is $O(y/n^2)$ per bin since $l=O(y/n)$.
For a large ratio the reverse cost is at least $c r$ and
$\log(r/y)=O_K(L)$. Thus $E V_k\le C L(1+\rho_k)+C n^{1/3}$
by absorbing the cross term into $B$. Conversely the raw equal-bin
trial gives $E V_k\ge c\min(k,n)-C n/k^2-C$ for $k\ge2$.
Indeed $E X=0$ there. For $y\le1$ the zero count earns $y$
with probability bounded below. For $y>1$ the variance is
comparable to $y$ since every cell misses probability at least
$\min f/2$. The fourth centred moment is $O(y^2)$, so with
probability bounded below the absolute deviation is between
two positive constants times $\sqrt y$, yielding $A\ge c$.
Use this trial for $k$ above a sufficiently large multiple of
$n^{1/3}$ and the projection bound below it.

Finally for two samples satisfying the interval bounds and a
mixed fit $g$ from either, we have
$$
 \sum_{\rm pooled}\log^2(g/f)\le C R_k^0 L^3 .
$$
For $k>n$ use the uniform log bound. Otherwise separate
$\log(g/f_I)$, costing $O(L^3)$ per bin for $y\le C L$ and
$O(L)$ per bin for larger $y$ by the count bound. For
$\log(f_I/f)$ subdivide bins longer than $n^{-1/3}$ into lengths
between $n^{-1/3}$ and $2n^{-1/3}$. On each piece and remaining
bin the squared supremum is bounded by twice the spatial mean
square plus $O(n^{-2/3})$. Multiply by the pooled count, at most
$C(n l_{\rm piece}+L)$, using boundedness of $\log(f_I/f)$ on
the additive $L$ term. The sum is $O(B+n^{1/3}+k L)$.

Apply the [sign exchange proof](#concentration-over-every-feasible-count)
to the affine reward $\sum_i\log(g(X_i)/f(X_i))$. On a good
sign vector the maximum of the retained rewards exceeds the chosen
one by at most a constant, since refitting raw empirical heights
beats every such fit and mixing costs at most two. The pooled bound
gives the Lipschitz constant. Hence with arbitrarily high polynomial
probability, simultaneously,
$$
 |V_k-E V_k|\le C L^2\sqrt{R_k^0}.
$$
There are at most $n^K$ counts, and $|V_k|\le C_K n L$ everywhere.
Since $R_k^0\ge n^{1/3}$, division by $\rho_k$ gives the first
limit, with polynomial control on the exceptional event. Comparing
the selected criterion to that at a minimum of $\rho$ gives
the second, using $D_k\le C nL$ on the exceptional event.

## Where to resume

* **Lean.** [Two bins](#two-bins-under-iid-sampling)
  covers iid data from $f(x)=1/2+x$ with minimum width $1/10$, including
  the factor four. Build from the root with `lake build HistogramAIC`.
* **Paper.** [The threshold](#8-the-threshold-for-perfect-cic)
  and [exceptional clusters](fit-then-count.md#6-sparse-counts-and-exceptional-clusters)
  received two independent AI reviews. No human has read them.
  For least squares at small widths $w$, the key scale is $n^2w$.
  The expected risk ratio can tend to one even when the leading
  constants vary across subsequences.
* **Paper.** [One split](#estimating-growing-count-optimism-from-one-sample)
  suffices for selection at critical width. The proof has had no AI
  referee. A next question is how to estimate the correction below
  that width.
* **Paper.** [Likelihood below the pair scale](#9-likelihood-below-the-pair-scale)
  has had no AI referee. Check the replacement and stretching
  arguments in particular. The behaviour near $w=n^{-2}$ and
  $w=1/n$ for the mixed likelihood criterion remains open.
* **Next Lean step.** Prove the joint factorial moment limit for
  [two sample blocks](fit-then-count.md#the-sample-on-a-fixed-block).
  Count raw tuples there and keep one reward per location in the
  optimisation. Then connect the conditional bias derivative to the
  random stretches and the full count comparison. See the
  [simulation code and saved outputs](../sim/cic/).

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
