# Does an adaptive split dictionary have one AMISE constant?

[Lean model](../lean/HaarRisk/RecursiveModel.lean) ·
[Delay theorem](../lean/HaarRisk/Phase.lean) ·
[Rational splits](../lean/HaarRisk/RationalPhase.lean) ·
[Finite dictionary gap](dictionary-gap.md)

**Status.** Lean proves the **Gaussian mean** version of (1) for every
fixed $H^1$ density and every nonempty finite dictionary in $(0,1)$.
See [gaussian_profile and gaussian_rational_limit](../lean/HaarRisk/GaussianLimit.lean).
[white_macro_regret](../lean/HaarRisk/WhiteLocalization.lean) also proves
that prescribing an adaptive coarse tree costs $o(1)$ on this scale.
Lean also proves the empirical mean formula, without further hypotheses.
See [EmpiricalUnconditional.lean](../lean/HaarRisk/EmpiricalUnconditional.lean).
The KMT coupling it needs is [vendored](../../vendor/kmt/README.md). Almost
sure tracking remains outside the formalization. The empirical target uses exact fractions and empirical heights.
Rounding and fitted pilots require separate arguments.

## Statement

Fix a nonempty finite $S\subset(0,1)$. Start at $[0,1]$, choose a fraction
from S at each split and allow stopping anywhere. Write $L_n^*$ for the
samplewise infimum over finite trees, with no depth cap. Put $m=n^{1/3}$,
$w=(f|f'|)^{2/3}$, $J=\int_0^1w$, and
$$
 A=\{-\log p,-\log(1-p):p\in S\},\qquad
 H=\operatorname{span}_{\mathbb Z} A .
$$
For each fixed density $f\in H^1[0,1]$ the mean formula is
$$
 m^2 E L_n^*
 =\int_0^1 w(x)\,
 P_S\!\left(\log m+\tfrac13\log\frac{|f'(x)|^2}{f(x)}\right)dx+o(1).
 \tag{1}
$$
The same expansion holds with $m^2 L_n^*$ on the left and a remainder
converging to zero almost surely and in $L^1$ (Section 5). The left side
before taking expectations is [dictLoss](../lean/HaarRisk/DictOracle.lean)
with [fractionCuts S](../lean/HaarRisk/Fractions.lean) and balance
parameter zero. Each labelled shape gives such a tree by drawing the
cut at $l+p(r-l)$, and conversely each allowed split supplies such a p.
The scale factor $m^2$ is already included in dictLoss.

Define the integrand as zero where $w=0$. If H is dense, $P_S$ is constant,
giving $C_S J$. Otherwise $H=h\mathbb Z$ with $h>0$ and $P_S$ is continuous
and h-periodic. A constant function qualifies. Neither nonconstancy of
the Haar profile nor strict improvement on adding a cut follows from this
argument.

One asymmetric rational fraction suffices for the dense case. Thus 40%
alone, 40–60, and 30–50–70 all have the single-limit mechanism. With
midpoints alone $h=\log 2$. In (1) a lattice phase is averaged with a
density-dependent shift. To test for a surviving phase, take
$f(x)=c(a+bx)^2$ with $a,b>0$ and c normalizing the integral. Then
$|f'|^2/f=4cb^2$ everywhere. No averaging over different phases occurs.
This reduces the question of universal convergence for Haar to whether
its Gaussian phase profile is constant.

## 1. One inequality gives the limit

For standard Brownian motion B on $[0,1]$, let
$$
 g(x)=E\inf_T\sum_{I\in T}\left[
 \frac{e^{2x}|I|^3}{12}
 + e^{-x}\frac{B(I)^2}{|I|}
 \right],
 \qquad B([u,v])=B(v)-B(u).
$$
T denotes the terminal intervals of a legal tree. This uses one process
for all choices. Take Wiener measure on continuous paths
starting at zero, with the Borel sigma algebra of the uniform norm.
Evaluation and both child maps below are continuous. The relative child fields are $B(pt)/\sqrt p$ and
$(B(p+(1-p)t)-B(p))/\sqrt{1-p}$, each with the original law by Brownian
scaling. With $Z=B(1)$ these are precisely the inputs to the Lean
**SplitField** recursion. Multiplying a child's cost at $x+\log p$ by p
gives its contribution in parent coordinates. This identifies the two
definitions by induction on finite trees. The infimum is countable and
bounded by the one-bin cost.

By committing to a given first cut and optimizing inside both children,
for **every** $p\in S$ we have
$$
 g(x)\le p g(x+\log p)+(1-p)g(x+\log(1-p)).
 \tag{2}
$$
The inequality avoids exchanging the expectation and the minimum over
orientations. Every fixed tree cost changes by a factor at most
$e^{2|x-y|}$ between x and y. This passes to the infimum and expectation,
giving continuity. By (2) an upper bound on a window of length W equal
to the sum of the two positive delays of any one split persists forever.
In particular g is bounded and uniformly continuous on the positive tail.

[Delay.lean](../lean/HaarRisk/Delay.lean) proves the key propagation step.
Let $L=\limsup_{x\to\infty}g(x)$. A drop to $g(x)\le c<L$ sufficiently
far out implies $g(x+a)\le c_a<L$ for each fixed $a\in A$. Indeed one
child has value at most c, with positive weight, and the other has value
at most $L+\epsilon$. Iterate for any finite sum of delays. If a low
half-open interval of width $s>0$ recurs arbitrarily late, with $s\in H$, write
$s=a-b$ with a and b nonnegative sums of delays. Choose N with $Ns>W$.
The $N+1$ delays
$$
 i a+(N-i)b=Nb+i s,\qquad 0\le i\le N,
$$
move the low interval to consecutive intervals covering a full window.
There are only finitely many drops to consider, so the new bounds still
have maximum strictly below L. Persistence contradicts the limsup.

For dense H any recurrent dip would supply such an interval by uniform
continuity. For $H=h\mathbb Z$ apply the same argument to the staircase
$x\mapsto g(r+h\lfloor x/h\rfloor)$, which satisfies (2) exactly.
Lean proves convergence for each r. The factor bound above gives
equicontinuity of $r\mapsto g(r+kh)$ on $[0,h]$ as $k\to\infty$, hence
uniform convergence. Lean uses a subsequence of phases in the compact interval in **lattice_profile**. The two endpoint limits coincide
by shifting k. Thus in both cases $g(x)-P_S(x)\to0$.

**Rational test.** In a cyclic group the two delays of a rational split
$i/(i+j)$ in lowest terms are commensurate. Hence some positive powers
of $i/(i+j)$ and $j/(i+j)$ coincide. Clearing denominators forces i to
divide a product of powers of j and $i+j$, both coprime to i, hence
$i=1$. Likewise $j=1$. This is **rational_dense** in Lean.

## 2. Empirical counts to Gaussian noise

Use the continuous representative of f.
For a signal u and noise coefficient v define the Gaussian objective
$$
 R_m(T;u,v)=m^2\|u-\Pi_T u\|_2^2+
 \frac1m\sum_{I\in T}\frac{W(v1_I)^2}{|I|},
$$
where W is isonormal white noise and $\Pi_T$ averages on each leaf.
Write $V_m(u,v)=\inf_T R_m(T;u,v)$. Throughout u is absolutely continuous
with square integrable derivative and $v\in L^2[0,1]$.
We use a common probability-one event for additivity on the countably
many legal intervals and coefficient pairs used in the comparisons. The empirical
scaled loss has exactly this form with $u=f$ and $W(v1_I)$ replaced by
$\sqrt n(P_n-P)(I)$, by orthogonality.

Let $\eta=\min_{p\in S}\min(p,1-p)>0$. Truncate a tree at the first nodes
of length at most $\rho/m$ on each branch. For fixed $\rho>0$ and large m
the resulting leaves have length at least $\eta\rho/m$. The noise term
only decreases by Cauchy–Schwarz for additive increments. The extra bias
is at most $\rho^2\|u'\|_2^2$ by the interval Poincaré bound. This works
simultaneously for every tree, in either model. Imposing this minimum
therefore increases the infimum by at most that amount.

Use the standard Komlós–Major–Tusnády coupling for the uniform empirical
CDF and a Brownian bridge. The fixed-n exponential tail version gives
an $L^2$ bound $O(\log n/\sqrt n)$ on the supremum error for the
$\sqrt n$-scaled empirical process (Komlós, Major and Tusnády, 1975,
*An approximation of partial sums of independent RV's, and the sample DF. I*).
Take $X_i=F^{-1}(U_i)$ using the generalized inverse. For $0<U_i<1$,
$X_i\le x$ iff $U_i\le F(x)$. Take left limits in x to obtain the
half-open convention of [sampleMass](../lean/Count/Sample.lean).
Continuity of F and the bridge suffices even on flat pieces.
For a fixed minimum $\delta/m$, the difference between the two square
roots of the restricted infima is bounded by
$$
 \frac{2\sqrt m}{\delta}\sup|\text{coupling error}|,
$$
by the reverse triangle inequality, since there are at most $m/\delta$
cells. This tends to zero in $L^2$. Add an independent normal times the
CDF to the bridge to obtain Brownian motion on probability time. The
square of this additional norm is at most
$Z^2\sum_I P(I)^2/(m|I|)\le Z^2\|f\|_2^2/m$. The increments now have
the joint law of $W(\sqrt f\,1_I)$ on all candidate intervals.

The expected infima are bounded uniformly in m by splitting deterministically
to first width at most $1/m$, giving bias at most $\|f'\|_2^2$ and at
most $m/\eta$ noise terms of bounded mean before division by m. The same
comparison applies to the restricted infima for small $\rho$. Thus the
square-root comparisons also compare means by Cauchy–Schwarz. Send m to
infinity and then $\rho$ to zero. It suffices to evaluate $EV_m(f,\sqrt f)$.

### Deterministic results verified in Lean

[treeCost](../lean/HaarRisk/TreeBias.lean) absorbs the noise scaling
into a single primitive B, so the noise cost is $(B(r)-B(l))^2/(r-l)$.
[empirical_fold](../lean/HaarRisk/EmpiricalFold.lean) takes
$B=m(F_n-F)$ with left limits and proves the exact loss identity for
every sample. The Gaussian choice would be $B(t)=W(v1_{[0,t)})/\sqrt m$.

* [truncate_tree](../lean/HaarRisk/Truncate.lean) and **treeCost_short**
  give one pruning that works for all noise primitives simultaneously.
  [floorTrees_finite](../lean/HaarRisk/FiniteTrees.lean) proves finiteness
  for any positive minimum width and locally finite cut menus.
* [band_competes](../lean/HaarRisk/WidthBand.lean) first takes a minimum
  over the finite class and then uses [refine_band](../lean/HaarRisk/Refine.lean).
  For each primitive it gives one band-limited competitor against every
  unrestricted tree. The entire extra charge beyond the derivative energy
  is noise on a single family of disjoint leaves of widths in
  $[\eta L/m,L/m]$. [band_recovery](../lean/HaarRisk/BandRecovery.lean)
  applies (3) to this random family.
* [empirical_transport](../lean/HaarRisk/OraclePerturb.lean) uses
  [tree_perturb](../lean/HaarRisk/TreePerturb.lean) to compare the **unrestricted**
  optima. For any B within $\epsilon$ of $m(F_n-F)$ uniformly on the unit
  interval, and $\rho>0$ with $\eta\rho\le m$, Lean proves
  $$
  \left|\sqrt{m^2L_n^*}-\sqrt{\inf_T R_m(T;f,B)}\right|
  \le \frac{2m\epsilon}{\eta\rho}+\rho\|f'\|_2 ,
  $$
  where here $R_m(T;f,B)$ uses the already scaled primitive. Thus a
  supremum error e on the $\sqrt n$ scale enters as $\epsilon=e/\sqrt m$.
* [oracle_bridge_shift](../lean/HaarRisk/BridgeShift.lean) bounds the
  change in the unrestricted root optimum from adding $z F$ by
  $|z|\|f\|_2$, with no width condition. Take $z=Z/\sqrt m$ for the
  bridge correction. The construction and law of the coupling are separate.

### Lean transfer to the actual sample

[UniformKMT](../lean/HaarRisk/KmtCoupling.lean) is the only
probability input of [empirical_profile](../lean/HaarRisk/EmpiricalLimit.lean).
For each positive n it asks for iid uniforms U, a standard Gaussian
bridge B, and a measurable upper bound $D_n$ on
$$
 \sup_{0\le t\le1}
 \left|\sum_i 1_{U_i<t}-nt-\sqrt n B(t)\right|,
 \qquad
 \Pr(D_n>C\log n+x)\le C e^{-cx}\quad(x\ge0).
$$
Here $C\ge0$, $c>0$ are independent of n. The strict inequality follows
on paper by taking left limits in the usual continuous-bridge version.
There is no assumption about a histogram, the density, or any dependence
across sample sizes. The theorems in EmpiricalLimit.lean take this statement
as an argument.

[ClassicalKMT.uniform](../lean/HaarRisk/KmtAdapter.lean) derives it from the
theorem in its usual form: iid uniforms, a Brownian motion $W$ with almost
surely continuous paths, right-continuous counts, and the supremum over
rational times against $W(t)-tW(1)$. With constants $A,K,c$ there, one can take
$C=\max(A,K)$ and the same $c$. The proof handles the passage to strict-left
counts at every time, ties included, and gives measurable versions with one
exceptional null set. [exists_uniformKMT](../lean/HaarRisk/PaperKmt.lean)
gets the 1975 theorem from a proof in PaperLib, of which this repository has
[an excerpt](../../vendor/kmt/README.md). So no hypothesis remains.

[UniformQuantile](../lean/HaarRisk/UniformQuantile.lean) chooses the rightmost
inverse $Q(u)=\max\{x\in[0,1]:F(x)\le u\}$. It gives the sample law and
$Q(u)<x\iff u<F(x)$ even at the level of a flat segment.
[BridgeLaw](../lean/HaarRisk/BridgeLaw.lean) proves that completing the
time-changed bridge with a fresh normal endpoint yields exactly the Gaussian
law used in Section 4. [KmtRate](../lean/HaarRisk/KmtRate.lean) integrates
the tail to bound $E(D_n/m)^2$ by $r_n=O((1+\log^2 n)/m^2)$.

Write $A_n=m^2 E L_n^*$ and $G_m=EV_m(f,\sqrt f)$.
[comparison_bound](../lean/HaarRisk/EmpiricalMean.lean) gives a dictionary
constant $\eta>0$ such that for $0<\eta\rho\le m$,
$$
 |\sqrt{A_n}-\sqrt{G_m}|^2
 \le \frac{16r_n}{\eta^2\rho^2}
       +4\rho^2\|f'\|_2^2+\frac{2\|f\|_2^2}{m}.
$$
The comparison only needs $r_n\to0$. Hold $\rho$ fixed, then send it
to zero. The deterministic competitor bounding $G_m$ lets us remove
the square roots. This proves $A_n-G_m\to0$ even when the leading
term oscillates.

**A consequence for the constant.** With the same coupling,
[shared_gap](../lean/HaarRisk/EmpiricalGap.lean) combines this transfer
with the [finite dictionary obstruction](dictionary-gap.md). For one
universal $\kappa>0$, every dictionary with dense log-step group satisfies
$$
 C_S\ge C_{\rm free}+\frac{\kappa}{(|S|+1)^{10}}.
$$
Indeed, apply the obstruction to just the linear density $1/2+x$, pass
to the limit and divide by its positive J. The resulting constant applies
to every fixed density because the Gaussian profile is universal.
A sharper argument gives $\kappa/|S|^2$ in place of
$\kappa/(|S|+1)^{10}$, for all dictionaries of fractions
([note](split-rate.md), [Lean](../lean/CountGap.lean)).
For example, $S=\{2/5,3/5\}$ has a unique leading constant and a strict
gap above the unrestricted oracle. The gap in leading *risk* vanishes
for the uniform density since $J=0$.

## 3. Uniform approximation by simple coefficients

For any $s\in(0,1]$ the following bound is simultaneous over disjoint
intervals chosen using W:
$$
 E\sup_{\mathcal I}\sum_{I\in\mathcal I}
   \frac{W(v1_I)^2}{|I|}\le 48\|v\|_2^2/s,
 \qquad s\le |I|\le 2s.
 \tag{3}
$$
Group left endpoints by grid cells of width s. At most one starts in
each half-open cell. Each increment is bounded by twice the largest
absolute increment from the grid cell's left end over the next $3s$,
clipped at 1. On the window $D_j=[js,\min(1,(j+3)s)]$ Doob's
inequality bounds the expected squared maximum from the left end by
$4\int_{D_j}v^2$. The windows overlap at most three times a.e. Hence
the bound is $4\cdot4\cdot3\|v\|_2^2/s$. It suffices to use finite
families with legal endpoints and then monotone convergence over
countably many families. The window bound also works for arbitrary
endpoints using the continuous Brownian primitive on clock $\int_0^t v^2$.

Impose the upper width $L/m$ by further splitting any larger leaf with
a fixed fraction until the first width at most $L/m$. Bias decreases.
New intervals have lengths in $[\eta L/m,L/m]$. By (3) summed over
dyadic scales their entire expected noise contribution is at most
$C_\eta\|v\|_2^2/L$, uniformly even for the optimizing tree. Combined
with truncation, imposing the band $[\eta\rho/m,L/m]$ increases the mean by
at most $\rho^2\|u'\|_2^2+C_\eta\|v\|_2^2/L$ for $L\ge1\ge\rho$.

On that band, compare two coefficient pairs using the same W. The
$L^2$ distance between the square roots of the two restricted infima is
at most
$$
 L\|u'-\tilde u'\|_2+
 C_\eta\rho^{-1/2}\|v-\tilde v\|_2 .
$$
For bias use Poincaré on every leaf and for noise sum (3) on dyadic scales
starting at $\eta\rho/m$. This proves a uniform approximation principle.
In particular, writing $U_m=\sqrt{V_m}$ and using
$(\sqrt y-\sqrt x)^2\le y-x$ for $y\ge x\ge0$ to remove both bands,
$$
 \|U_m(u,v)-U_m(\tilde u,\tilde v)\|_{L^2(\Omega)}
 \le C_\eta\big[
 \rho(\|u'\|_2+\|\tilde u'\|_2)+L^{-1/2}(\|v\|_2+\|\tilde v\|_2)
 +L\|u'-\tilde u'\|_2+\rho^{-1/2}\|v-\tilde v\|_2\big].
 \tag{4}
$$
This holds for $m\ge L\ge1\ge\rho>0$. The unrestricted root norms
are bounded by $\|u'\|_2+\eta^{-1/2}\|v\|_2$ using the deterministic
$1/m$ tree. Thus (4) controls differences of expected costs too.
Approximate both $u'$ and v in $L^2$ by steps on a common finite
interval partition. Integrate the first
step function to get a continuous piecewise affine signal. The coefficient
pairs need not themselves be densities.

### Lean results for the Gaussian approximation

[GaussianClock](../lean/HaarRisk/GaussianClock.lean) assumes a centered
Gaussian process X with measurable evaluations and covariance $A(\min(s,t))$.
Lean derives orthogonality of the future increment to functions of any
finite past from Gaussian independence. [window_max](../lean/HaarRisk/WindowMax.lean)
then proves the local $L^2$ maximal inequality with constant 4.
[window_charge and window_energy](../lean/HaarRisk/WindowGrid.lean)
account for the other factors 4 and 3.

[gaussian_maximal](../lean/HaarRisk/GaussianMax.lean) constructs a
single integrable random upper bound for every disjoint subfamily of
any finite pool, with mean at most $48(A(1)-A(0))/s$. The same bound
holds for [countably many families](../lean/HaarRisk/CountableNoise.lean).
With a.s. continuous paths, [gaussian_maximal_continuous](../lean/HaarRisk/ContinuousMax.lean)
covers **all real endpoints simultaneously** on one full-measure event
for fixed s. Its proof takes a countable dense subset of the admissible
configurations for each cardinality. Doubling the scales yields 96
in place of 48 for all lengths at least s. The tree application only
needs the finite version.

[sobolev_transfer](../lean/HaarRisk/SobolevTransfer.lean) proves a
squared version of (4) for signals satisfying the integral FTC with
locally square-integrable derivatives. Positivity and unit mass are
unnecessary for the comparison. For primitives X, Y and X−Y assume
Gaussian clocks with total increments $a,c,h$ respectively. With
$d=\rho/m$, $b=L/m$ and derivatives $g,\tilde g$, the bound on the
mean squared difference of the two unrestricted root costs is
$$
 3\left[m^2 b^2\|g-\tilde g\|_2^2+\frac{96h}{\eta d}
 +m^2 d^2(\|g\|_2^2+\|\tilde g\|_2^2)+\frac{96(a+c)}{\eta b}\right].
$$
[transfer_rate](../lean/HaarRisk/TransferRate.lean) takes $\rho=t$ and
$L=t^{-2}$ for $0<t\le1$. When $ma\le1$, $mh\le t^3$ and
$\|g-\tilde g\|_2^2\le t^6$, this is bounded by
$3(3+3\|g\|_2^2+576/\eta)t^2$, uniformly for $m\ge1$.

For a fixed $H^1$ density take $u_J$ to interpolate f on J equal cells
and $v_J$ to be the derivative of the interpolant of the primitive of
$\sqrt f$, hence the cell averages of $\sqrt f$ a.e.
[NodalSignal](../lean/HaarRisk/NodalSignal.lean) proves the two
$L^2$ approximations. Under the clock hypotheses with $ma\le1$ and
$mh\le\|\sqrt f-v_J\|_2^2$, [nodal_transfer](../lean/HaarRisk/NodalTransfer.lean)
controls the random root costs in $L^2$ and the square roots of their
means. [nodal_mean_transfer](../lean/HaarRisk/MeanBound.lean) gives
the direct consequence for the Gaussian objectives
$$
 \sup_{m\ge1}|EV_m(f,\sqrt f)-EV_m(u_J,v_J)|\longrightarrow0 .
$$
Precisely, the Lean bound holds for all processes obeying the stated
conditions on a given probability space. [white_approx](../lean/HaarRisk/WhiteLocalization.lean)
instantiates it using a common Gaussian process indexed by $L^2[0,1]$.
The grid depends on f and the desired tolerance. It places no constraint
on the oracle's own splits.

## 4. Localizing without assuming deterministic macro splits

For fixed step coefficients require every branch to continue until its
first node of width at most $\gamma$, with $0<\gamma<1$ fixed. By the same
refinement estimate (3) this costs $O_\eta(\|v\|_\infty^2/(m\gamma))$ in
mean. There are only finitely many possible first-crossing layouts for
fixed $\gamma$, since widths decay at least geometrically. Each of their
blocks has length in $[\eta\gamma,\gamma]$. Below that frontier allow
arbitrary legal subtrees.

Write $V_F$ for the optimum with a fixed frontier F. Pathwise the
forced optimum is $\min_F V_F$ and $V_F$ is the sum of the separate
block infima. To see the latter, distribute an arbitrary positive
error budget equally among the finitely many blocks and graft their
near-minimizers. This requires neither attainment nor independence.

One proof on paper uses Gaussian concentration. For a fixed layout
the square root of its optimum is $\|v\|_\infty/\sqrt m$-Lipschitz
under Cameron–Martin shifts by Bessel's inequality for the normalized
leaf indicators, applied after multiplying the shift by v.
Apply Gaussian Poincaré first
to minima over finitely many trees in their finite Gaussian span, then
pass to the countable infimum by domination by one fixed admissible tree.
The root variance is at most $\|v\|_\infty^2/m$. The expected layout
cost is bounded for large m by continuing each block to size $1/m$.
With $U_F=\sqrt{V_F}$, Cauchy–Schwarz gives
$$
 0\le\min_F EV_F-E\min_F V_F
 \le\sum_F E|V_F-EV_F|
 \le\sum_F \left(2\sqrt{EV_F\,\operatorname{Var} U_F}
                  +\operatorname{Var} U_F\right)=o(1).
$$
Here we insert $(EU_F)^2$ inside each absolute difference.
The number of layouts can be enormous but is fixed as m grows.
No independence of competing layouts is needed.

On a block of length b with constant slope a and constant noise amplitude
v, Brownian scaling gives the exact mean optimum
$$
 b(|a|v^2)^{2/3} g\!\left(\log\big(mb(a^2/v^2)^{1/3}\big)\right).
$$
For $a=0$ use the one-bin cost $v^2/m$, and for $v=0$ the infimum is
zero by repeated refinement. Every legal b is a product of child
fractions, so $\log b\in H$. Replacing g by its limit profile removes
$\log b$ exactly in the leading term, in both the dense and lattice
cases. The result is additive regardless of which layout was chosen.

Only blocks containing a step discontinuity in their interior are
unaccounted for. Their total length is at most the number of breakpoints
times $\gamma$. The target integral there is bounded by a constant times
that length. For $m\ge1/(\eta\gamma)$, refining to width at most $1/m$
bounds it above by the local derivative energy plus a constant times
length, and zero bounds it below. Step slopes are bounded for this fixed
approximation. Send m to infinity first, then $\gamma$ to zero.

Finally choose step approximations converging almost everywhere as well
as in the norms of Section 3. The limiting integrand with parameters
$(a,v)$ is continuous uniformly in the log phase away from the axes
by uniform continuity of the periodic profile. At either axis use the
bound $C |a|^{2/3}|v|^{4/3}$. By weighted AM–GM the bound is at most
$C(a^2+2v^2)/3$. Both sequences of squares converge in $L^1$ by strong
$L^2$ convergence, hence are uniformly integrable. The supremum of the
absolute integrand difference over phase is measurable by restricting
to rational phases. Vitali gives convergence in $L^1$ of this supremum.

Explicitly, hold $\rho,L$ and the step approximation fixed. Take the
limsup in m, then send $\gamma$ to zero for that approximation. The
step formula now has zero limiting error. Send the approximation index
to infinity in (4) and the integral estimate, then let $\rho\downarrow0$
and $L\uparrow\infty$. This proves (1), including densities with zeros.
No uniform choice of frontier over all approximations is needed.

### What the Lean localization theorem says

Fix a legal tree T. In every terminal block, allow a fresh optimization
over **all** finite legal continuations. Write $V_{m,T}$ for the sum
of these block optima and $V_m$ for the optimum with no prescribed
splits. [blockValue_extensions](../lean/HaarRisk/BlockOracle.lean)
proves that the sum is exactly the infimum over trees extending T.

For any fixed $a>0$, [white_macro_regret](../lean/HaarRisk/WhiteLocalization.lean)
gives a single integrable envelope $E_m$ with $EE_m\to0$ such that
$$
 0\le V_{m,T}-V_m\le E_m
 \qquad\text{for every legal T with minimum terminal width at least }a .
$$
The inequality holds pointwise. It covers a sample-dependent initial
tree, including a choice that maximizes the regret in this class.
For example, in a dictionary with cuts at 40% and 60%, one can fix
the first three generations before observing the sample, or let the
sample select their orientations. Every such tree has minimum width
at least $0.4^3$. The result compares these choices **within the same
dictionary**, with full optimization below the prescribed cuts. It
gives no analogous guarantee for greedy continuation, a width floor
shrinking with m, or a starting partition at arbitrary locations.

**Why this works.** For the homogeneous model, a fixed initial shape
costs $o(1)$ extra in mean by [commit_regret](../lean/HaarRisk/ProfileL1.lean).
Each legal child shift preserves the limiting profile, so forcing one
split loses $o(1)$ in expectation. Induction extends this to a fixed
shape using just the child marginal laws. This also works for Haar
even if the leading term oscillates.

For varying coefficients we need a bound on the cost of selecting
among different layouts. Lean proves this via a variance argument.
Let $Y_x$ be the random homogeneous optimum, $g(x)=EY_x$, $q=1-p$,
and $U_x$ the cost when the split at p is forced. Since
$0\le Y_x\le U_x$, uncorrelated child optima at one legal split give
$$
 \operatorname{Var}Y_x\le
 p^2\operatorname{Var}Y_{x+\log p}
 +q^2\operatorname{Var}Y_{x+\log q}
 +(EU_x)^2-g(x)^2 .
$$
The final difference tends to zero by profile invariance. A fourth
moment for the unit noise gives a [bounded second moment](../lean/HaarRisk/SplitMoment.lean)
for $Y_x$ on the positive tail. Since $p^2+q^2<1$, the variance tends
to zero by [self_average](../lean/HaarRisk/SelfAverage.lean). Thus the
homogeneous optimum tracks its profile in mean absolute error. No
independence of competing layouts is needed.

[HomogeneousBlock](../lean/HaarRisk/HomogeneousBlock.lean) matches
the shape recursion to the exact interval-tree objective.
[LocalProfile](../lean/HaarRisk/LocalProfile.lean) transfers the limit
on each homogeneous block, including separate proofs for flat signals
and silent noise. For a fixed coarse width, [adaptive_lower](../lean/HaarRisk/LayoutLower.lean)
sums the good-block errors over a finite family of possible frontiers.
[layout_upper](../lean/HaarRisk/LayoutUpper.lean) refines a prescribed
layout until each block straddling a coefficient change is short.
Together they prove [piecewise_localization](../lean/HaarRisk/PiecewiseLimit.lean),
including the mean expansion with the additive target specified by
the piecewise coefficients.

For general $H^1$, [prefix_menu](../lean/HaarRisk/PrefixMenu.lean)
restricts each prescribed internal node to its required cut, leaving
all choices below the terminal blocks free. This still permits early
stopping. [prefix_recovery](../lean/HaarRisk/PrefixRecovery.lean)
bounds its benefit by refining long leaves. Apply the nodal approximation
to both the restricted and unrestricted menus. For a fixed mesh their
limiting means agree by the piecewise argument. The two approximation
errors tend to zero as the mesh is refined. This proves vanishing regret
without needing to identify the final integral for general f.

### From Gaussian clocks to the risk integral in Lean

[GaussianKernel](../lean/HaarRisk/GaussianKernel.lean) constructs a centered
Gaussian law from a positive semidefinite kernel by consistent finite
marginals. We use it twice.

* [WhiteField](../lean/HaarRisk/WhiteField.lean) uses the Brownian covariance
  on clamped times. [WhiteZoom](../lean/HaarRisk/WhiteZoom.lean) normalizes
  increments on subintervals. The child maps preserve the law and disjoint
  increments give independent sibling processes. The argument uses coordinate
  laws and requires no sample path continuity.
* [WhiteProcess](../lean/HaarRisk/WhiteProcess.lean) uses the inner product
  kernel. Evaluating the same process at $v1_{(0,t]}$ and $u1_{(0,t]}$
  and scaling by $1/\sqrt m$ gives the difference clock
  $m^{-1}\int_0^t(v-u)^2$. This is where the choice of coupling matters.

[NodalPieces](../lean/HaarRisk/NodalPieces.lean) identifies the integrated
target for the interpolants. [white_coupling](../lean/HaarRisk/WhiteLocalization.lean)
then supplies all hypotheses of [h1_macro_regret](../lean/HaarRisk/MacroRisk.lean).
The clock on each positive variance block is linear, so its normalized
restriction has the same law as the homogeneous field.

One more limit is needed for (1). The local price
$$
 (|a|v^2)^{2/3} P_S(\theta+\tfrac13\log(a^2/v^2))
$$
extends by zero across both axes. [price_continuity](../lean/HaarRisk/PriceContinuity.lean)
gives $L^1$ convergence when the slopes and noise coefficients converge
in $L^2$, even along an arbitrary sequence of phases. Thus one mesh
controls the price error for every m. The same mesh can control the
mean risk error by white_approx. Holding that mesh fixed and applying
piecewise localization proves [gaussian_profile](../lean/HaarRisk/GaussianLimit.lean)
for $E V_m(f,\sqrt f)$. In particular, if S contains $i/(i+j)$ for
unequal positive coprime integers i and j, there exists **one** $C_S\ge0$
such that $E V_m(f,\sqrt f)\to C_S J(f)$ for every fixed $H^1$ density.
This does not give uniform convergence over a Sobolev ball.

## 5. Tracking the profile on a single sample sequence

Let $A_m$ denote the integral in (1), uniformly bounded since the
profile is bounded. Fix $0<\rho\le1$, set $\delta=\eta\rho$, and let
$D_n,G_n$ be the square roots of the empirical and Gaussian scaled
optima restricted to minimum width $\delta/m$. These minima are over
a finite class since each child shrinks by a factor at most $1-\eta$.

The fixed-n KMT tail used in Section 2 bounds the probability that the
supremum error exceeds $(C\log n+t)/\sqrt n$ by $K e^{-ct}$ for
$t\ge0$. Taking $t$ a sufficiently large multiple of $\log n$ makes
the probabilities summable, and $\sqrt{m/n}\log n\to0$. The normal
bridge correction has summable tails at each fixed positive tolerance
as well. Thus for every $\epsilon>0$ the couplings satisfy
$\sum_n\Pr(|D_n-G_n|>\epsilon)<\infty$.

The finite Gaussian minimum has the same root Lipschitz bound as in
Section 4, with $v=\sqrt f$. Gaussian concentration gives
$$
 \Pr(|G_n-EG_n|>\epsilon)
 \le 2\exp\{-m\epsilon^2/(2\|f\|_\infty)\}.
$$
Consequently the probabilities for $|D_n-EG_n|>2\epsilon$ are summable
under the original sample law. Only the marginal probability for each
n enters this argument. Borel–Cantelli along the original iid sequence
gives $D_n-EG_n\to0$ a.s. Section 2 and the variance bound give the same
convergence in $L^2$. Since $EG_n$ is bounded and
$\operatorname{Var} G_n=O(1/m)$, we get $D_n^2-E[G_n^2]\to0$ a.s.
and in $L^1$.

Both squared restricted optima exceed their unrestricted counterparts
by amounts in $[0,\rho^2\|f'\|_2^2]$. Therefore the limsup of
$|m^2 L_n^*-A_m|$, and also the limsup of its expectation, are bounded
by $\rho^2\|f'\|_2^2$ using Sections 3–4. Intersect the full-measure
events for $\rho=1/k$ and send k to infinity.

**Every phase pays a price.** Fix once and for all the normalized
$f_0(x)=c(1+x)^2$ and put $d=\frac13\log(4c)$. For any phase r in the
lattice case take $n_k$ to be the nearest integer to
$\exp(3(kh+r-d))$. Then $\log m_k+d=kh+r+o(1)$ and the scaled sample
loss converges a.s. to $J(f_0)P_S(r)$. In the dense case use the full
sequence. Applying the almost sure part of
[finite_dictionary_gap](dictionary-gap.md) at this one density gives
$$
 \inf_r P_S(r)\ \ge\ C+\frac{c_{f_0}}{J(f_0)(|S|+1)^{10}},
$$
where C is the unrestricted oracle constant. The same two full-measure
events work for every subsequence at fixed S. If two Haar phases differ, the same density thus gives two distinct
subsequential limits for both the mean and realized scaled losses.

## 6. Stress test with a moving density

The mean remainder in (1) is uniform on every strongly compact set of
$H^1$ densities. To see this, let $f_j\to f$ strongly and $n_j\to\infty$.
The empirical comparison in Section 2 is uniform along this sequence
by the common bounds on $\|f_j'\|_2$ and $\|f_j\|_\infty$ and the
distribution-free uniform coupling. Also
$\|\sqrt{f_j}-\sqrt f\|_2^2\le\|f_j-f\|_1$. Apply (4) at fixed
$\rho,L$ and then remove the band to compare the Gaussian means to
those at f. The phase-uniform integral comparison of Section 4 works
along every a.e. converging subsequence of the coefficient pairs,
and every subsequence has a further one of this kind. Thus the moving
remainder tends to zero by the fixed-f result. Compactness now gives
the claim by contradiction.

A bounded $H^1$ ball alone fails even for densities bounded away from
zero. Fix $0<d<1/2$ and take $f_n(x)=1+(d/n)\sin(2\pi n x)$. The
one-bin empirical height is one almost surely, so
$$
 0\le m^2 L_n^*(f_n)\le d^2 n^{-4/3}/2 .
$$
Yet $\|f_n'\|_2^2=2\pi^2d^2$ and
$J(f_n)\ge(\pi d)^{2/3}\int_0^1|\cos(2\pi x)|^{2/3}\,dx>0$.
Section 5 bounds the predicted integral away from zero for every n.
The oscillations carry derivative energy at a scale where simply
ignoring them already costs less than the proposed leading term.

## Alternative to KMT for the mean transfer

For a future Lean proof the mean comparison needs only a scalar CLT
and moment bounds. Here is a second derivation that also checks how
much freedom the data-dependent endpoints can exploit. Fix the minimum
width $\delta/m$. For additive increment errors e the squared root-cost
difference is bounded by
$$
 Q(e)=\sup_T\frac1m\sum_{I\in T}e(I)^2/|I|.
$$
The square root of Q is subadditive. All endpoint sets needed at
fixed n are finite.

**Poissonization.** Take $N\sim\operatorname{Pois}(n)$ independently
of the iid sequence. Compare the first n and first N counts, both
centered at $nP$ and divided by $\sqrt n$. Conditional on N the
difference, up to sign, counts $k=|N-n|$ iid points divided by
$\sqrt n$. Expand the square. The diagonal costs at most $k/(\delta n)$.
For each ordered pair in a common leaf, its reciprocal length is at
most $\min(m/\delta,1/|X_i-X_j|)$. The expectation of this bound is
$O_{f,\delta}(1+\log m)$ by integrating against a bounded density.
Since $Ek\le\sqrt n$ and $Ek^2=n$, we have
$EQ(e)=O_{f,\delta}(n^{-1/2}+(1+\log m)/m)$.

**Whole grid cells.** Fix $K>2/\delta$ and use $G=\lceil Km\rceil$
equal spatial cells with probabilities $p_j$. Couple each independent
Poisson cell total to a normal via common quantiles, independently
across cells. Conditional on each total draw the point locations from
the conditional density and fill the Gaussian primitive with a bridge
on probability time. Zero-mass cells give zero increments. This
constructs the two required marginal laws. The scaled centered increment
difference $d_j$ has second moment $p_j r(np_j)$ where r is the mean
squared quantile difference between standardized Poisson and standard
normal. We have $r\le4$ and $r(\lambda)\to0$ by the scalar CLT,
a.e. quantile convergence and the standardized fourth moment
$3+1/\lambda$. For each leaf sum errors from cells contained in it.
Cauchy–Schwarz and disjointness bound their contribution to Q by
$(G/m)\sum_j d_j^2$. Its expectation tends to zero at fixed K since
cells with $np_j<M$ have combined probability at most $GM/n$, and
$\sup_{\lambda\ge M}r(\lambda)\to0$.

**Partial grid cells.** Let $H_j$ be the sum of the two within-cell
maxima of absolute centered increments from the left endpoint, in
the same scaling. Doob's fourth-moment inequality for each marginal
and the Poisson and Gaussian fourth moments give
$$
 \sum_j EH_j^4\le C\sum_j(p_j/n+p_j^2)
 \le C(1/n+\|f\|_\infty/G).
$$
A partial increment costs at most $2H_j$ in absolute value. Each leaf
has at most two partial cells, and each grid cell is used at most twice
since its width is below the minimum leaf width. Thus the partial-cell
contribution to Q is bounded simultaneously by
$$
 \frac{C}{\delta}\sqrt{(m/\delta)\sum_j H_j^4}.
$$
Its expected limsup is $O_{f,\delta}(K^{-1/2})$. Send K to infinity.
The two comparisons can be made separately on different probability
spaces, using the common Poisson marginal. This recovers the mean
transfer of Section 2 without any strong approximation. The almost
sure argument of Section 5 still uses the exponential coupling bound.

## What remains

The single-sequence (almost sure) result is on paper only. The rest is now in Lean: the profile for midpoints is
not constant ([Halving](../lean/Halving.lean)), a larger menu of fractions has a strictly smaller profile
([MenuStrict](../lean/MenuStrict.lean)), and there are bounds on both sides for the rate of $C_S\to C$
([CountGap](../lean/CountGap.lean)). The exact rate is open, see the [entry](../entries/freedom.md#open).
Numerical values of $C_S$ are in [split-constants.md](split-constants.md).
