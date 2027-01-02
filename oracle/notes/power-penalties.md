# Density power histograms, critical prices and leave-one-out

See [How much to charge](width-optimal-price.md) for an explicit near-critical rule and a general-width proof draft.

This extends [the joint fit and loss draft](unified-fit-loss.md).
Sections 1 and 6 are algebra and a Taylor estimate. Sections 2–5 are
proposed asymptotic results conditional on the uniform partition estimates
in [Fit then count, §3](fit-then-count.md). They have not been independently
verified. In particular the RMG penalty with an imposed 1/n floor is open.

## 1. One score, two independent powers

For a fixed fitting power $\alpha\ge0$ use the convex generator
$$
\phi_\alpha(t)=\frac{2(t^{1+\alpha}-t)}{\alpha(1+\alpha)},\qquad
\phi_0(t)=2t\log t,\qquad \phi_\alpha''(t)=2t^{\alpha-1}.
$$
Write $D_\alpha(f,g)=\int[\phi_\alpha(f)-\phi_\alpha(g)
-\phi_\alpha'(g)(f-g)]$. For positive power this is $2/(1+\alpha)$
times the Basu density power divergence
$\int[g^{1+\alpha}-(1+1/\alpha)fg^\alpha+f^{1+\alpha}/\alpha]$.
Thus $D_0=2\mathrm{KL}(f\Vert g)$ and $D_1=\int(f-g)^2$.
Evaluate by $D_\gamma$ for any independently chosen fixed $\gamma\ge0$.
Multiply both score and penalty by $(1+\alpha)/2$ to use the Basu
normalisation, and loss by $(1+\gamma)/2$.

[Sharp expected power risk](../lean/Penalised/FastPowerMean.lean) covers every fixed positive evaluation power on raw fast-width fits and every fixed nonnegative power after uniform smoothing with weight $1/n$.

On a partition $\pi$, let $g_I=N_I/(n|I|)$. The empirical objective
is the sum over observations of the proper loss
$$
S_\alpha(g,x)=\int[g\phi_\alpha'(g)-\phi_\alpha(g)]-\phi_\alpha'(g(x)).
$$
For any other histogram $b$ on the same partition the excess empirical
objective is exactly $nD_\alpha(g,b)$, by replacing empirical integrals
of step functions by integrals against $g$. The minimising heights are
therefore the same for every power. The minimised objective is $-Q_\alpha$,
where
$$
Q_\alpha(\pi)=n\int\phi_\alpha(g).
$$
At power one this differs from the previous LS score by $-n$.
Refinement increases $Q_\alpha$ by Jensen. For a prescribed count, pure
empirical minimisation is a hard count constraint. With free count it
is zero penalty and an optimum, if attained, can be refined until all
widths are strictly below twice the minimum. A truth-aware count oracle is a
different outer operation. In general a finite-sample linear price
can select only counts on the upper hull of the profiled scores.

## 2. Proposed joint law

Use iid data on $[0,1]$ from a positive continuous density bounded away
from zero, constant or $C^1$ with $0<c\le |f'|\le C$ on each of finitely
many pieces, at least one sloping. Allow all real cuts with widths
$\ge w=n^{-\beta}$, fixed $1/3<\beta<1$. Use measurable fits within 1
of the optimum in total score. Limits are in probability for realised
loss, with no claim about means. Define
$$
\Lambda=2\log(n^{-1/3}/w),\quad h=(\Lambda/n)^{1/3},\quad
d=h^{-1},\quad T=d\Lambda=nh^2,\quad z=m/d,
$$
$$
a=f'^2/12,\quad A=a f^{\alpha-1},\quad v=f^\alpha,\quad
V=\max v,\quad s=(f'^2/f)^{1/3},\quad
k=6^{-1/3},\quad \kappa=k/2,\quad M_\gamma=\int f^\gamma s .
$$
At a scalar price $p\Lambda$ per bin, $p>V/2$, maximise
$Q_\alpha-p\Lambda m$. Put
$$
t=p-(v-p)_+,\qquad u=(2A/t)^{1/3},\qquad
y=\begin{cases}0&v<p,\\ [0,u]&v=p,\\ u&v>p.\end{cases}
$$
On flats use zero for $u$ and bias. Then the limiting graph is
$$
\boxed{\quad z=\int(u+y),\qquad
D_\gamma(f,g)/h^2\ \leadsto\ G_\gamma(p,y)
=\int f^{\gamma-1}(a/u^2+f y).\quad}
$$
Here the arrow denotes distance to the indicated graph tending to zero,
with the same measurable tie allocation $y$ for all coordinates.
This holds jointly for any finite list of evaluation powers. It also
holds for reversed divergences to first order. For $\alpha>0$ the
tie set on slopes is null. The price then determines a unique limit.

**Fixed counts and count oracle.** For $m/d\to z>0$ solve the count
equation, or maximise $B(p)-pz$ over $p\ge V/2$, where
$B(p)=\int(A/u^2+t u)$, extended continuously. For matched loss
$\gamma=\alpha$ the curve is $pz-B(p)/3$, since $tu=2A/u^2$.
For $\alpha>0$ put $F=\max f$, $z_0=z(V/2+)$. At $z\ge z_0$ extend
the curve for any evaluation power by
$$
G_\gamma(V/2+)+\tfrac12 F^\gamma(z-z_0).
$$
The integrable singularity on slopes is of order $(F-f)^{-1/3}$.
At $\alpha=0$ every finite count is already covered, using $p=1$
to fill $[kM_0,2kM_0]$. The count-oracle limit is
$\inf_{p>V/2,y}G_\gamma(p,y)$, with $y=0$ available at the smallest
critical likelihood count. As in the companion proof this uses
simultaneous bounds over compact count ranges and exclusion of both tails.

**Reason for the weights.** Subtract $Q_\alpha$ from the common baseline
$\sum_i\phi_\alpha'(f(X_i))-n\int(f\phi_\alpha'(f)-\phi_\alpha(f))$.
The result is exactly
$$
nD_\alpha(f,\bar f)+\int(\phi_\alpha'(f)-\phi_\alpha'(\bar f))\,d(N-nP)
-nD_\alpha(g,\bar f),
$$
where $\bar f_I=P(I)/|I|$ and $N$ is the counting measure.
On the uniform interval event all empirical heights are bounded away
from zero and infinity. The derivative in the centred term is a
Lipschitz monotone transform on this range, so the companion cross-term
argument applies. For bounded scaled loss the maximum oscillation within
a bin tends to zero. Taylor expansion therefore multiplies the local
squared bias by $f^{\alpha-1}$ and the squared standardised count
fluctuation by $f^\alpha$. The same calculation for evaluation adds
the two terms with power $\gamma$ instead. All such losses are uniformly
comparable there, also on the tails by bounded curvature. This last
comparison uses the high-probability height bounds, not an expectation.

The pair estimate and the construction beside cuts give the cell cost
$$
A/u^2+p(u+y)-v\min(y,(u+y)/2).
$$
Minimisation gives the displayed graph. Near the largest density the
boundary construction buys two more bins per extreme interval, giving
evaluation cost $F^\gamma/2$ per unit of extra count. The remaining
arguments in the companion proof apply since $f\mapsto f^\alpha$ for
fixed positive power has bounded positive derivative on the density
range. At zero power the likelihood tie argument applies directly.

## 3. Two thresholds and the mass at the transition

For a scalar price the local ratio is $\rho(x)=p/f(x)^\alpha$.
A noise interval beside an existing cut needs one extra bin. A separate
noise interval in the interior needs two. Their gain is about
$f(x)^\alpha\Lambda$. Hence there are two thresholds.

| Local price ratio | Long count density $u$ | Additional short count $y$ | Loss multiplier relative to $\kappa f^\gamma s$ on slopes |
|---|---|---|---|
| $\rho>1$ | $ks\rho^{-1/3}$ | 0 | $\rho^{2/3}$ |
| $\rho=1$ | $ks$ | $[0,u]$ | $1+2y/u$ |
| $1/2<\rho<1$, $b=2\rho-1$ | $ks b^{-1/3}$ | $u$ | $b^{2/3}+2b^{-1/3}$ |
| $\rho<1/2$ on an open set | — | — | global scaled count and loss diverge |

At $p=V/2$ likelihood has divergent scaled count and loss. For positive
power any bounded limiting count must lie on the boundary ray above.
The leading law does not select a point on it, nor exclude escape.
For $p<V/2$ use the negative slope of the penalised boundary ray
(or arbitrarily large fixed counts for likelihood). For $p\to\infty$
the count divided by $d$ tends to zero by comparison to arbitrarily
small fixed $z$ and the uniform noise bound. Scaled bias then diverges.

The mass that matters at price $p$ is measured by $f^\gamma s\,dx$,
not by length. As $p$ decreases past a top critical level with no
simultaneous half-price singularity, the jump in the leading loss is
$$
2\kappa\int_{\{v=p\}} f^\gamma s.
$$
The count jump is $k\int_{\{v=p\}}s$. This follows by dominated
convergence on either side. For positive powers under these assumptions
every such level carries zero slope mass, even on a flat maximum.
The scalar-price curve therefore crosses the upper threshold continuously.
For likelihood the whole slope mass switches at once. Its one-sided
loss ratio is three. The same holds after local price normalisation.

## 4. A common price after local normalisation

A data-based weighted dimension and a proposed selection rule are
$$
W_\alpha(\pi)=\sum_I g_I^\alpha(1-N_I/n),\qquad
\max_\pi\{Q_\alpha-\rho\Lambda W_\alpha\}.
$$
Use $g_I^0=1$. Then $W_0=m-1$. This rule changes the cut search for
positive powers. It need not belong to the family of unpenalised
fixed-count fits. For $\rho>1/2$ substitute $p(x)=\rho v(x)$ in
the cell objective. The table now has **one ratio everywhere**.
For either strict finite regime the selected count is the table's
integral and the loss is its multiplier times $\kappa M_\gamma$.
At 1 use the tie graph. At and below half both scaled count and
loss diverge, since the penalised limiting cost on the branch
$u=y=C s$ tends to zero or minus infinity as $C\to\infty$, while
at half every bounded count retains positive bias.

To justify substitution, $\sum g_I^\alpha N_I/n=O_P(1)$ uniformly.
For bins shrinking uniformly in width, $g_I^\alpha=v(x)+o_P(1)$
uniformly on the bin. There are at most $1/\sqrt h=o(d)$ bins wider
than $\sqrt h$, and all weights stay bounded. Thus the total replacement
error is $o_P(d+m)$. Localise the pair bound on a fixed fine mesh.
Across mesh boundaries only finitely many bins or pairs are lost.
For $\rho>1/2$ the cellwise slack $(\rho-1/2)\min v$ controls large
counts after the mesh is sufficiently fine. For smaller prices the
same bounded-count comparison and uniform score bound force diverging
noise when the count escapes at half price. Below half the maximised
gain itself diverges in units of $T$.

This gives a common lower edge $\kappa M_\gamma$ as $\rho\downarrow1$
from above. The table also bounds every scalar count oracle below by
this value. Likelihood attains it for all evaluation powers. For
positive fitting powers a single scalar price cannot equal $f^\alpha$
on every slope, so the scalar count oracle has a strict gap.

## 5. Where the named rules sit

On the likelihood scale $Q_0=2\ell$, the following comparisons use
$m$ heights with one normalisation constraint. Pricing cut locations
as separate regular parameters would be a different convention.
Write $c_\beta=2(\beta-1/3)$, so $\Lambda=c_\beta\log n$.

| Rule | Penalty subtracted from $Q_0$ | Limiting price ratio |
|---|---|---|
| Pure empirical fit, free count | 0 | 0 |
| AIC for fixed cuts | $2(m-1)$ | 0 |
| Fixed-cut leave-one-out | §6 | 0 |
| BIC for fixed cuts | $(m-1)\log n$ | $1/c_\beta$ |
| Irregular RMG, all partitions with the wider width bound | $2[\log\binom{n-1}{m-1}+m-1+(\log m)^{5/2}]$ | $4/(3c_\beta)$ |

For likelihood BIC is above the transition for $\beta<5/6$, at it
for $\beta=5/6$, and on the one-extra-bin branch for $5/6<\beta<1$.
RMG is above it for every fixed interior $\beta$. This last comparison
uses Stirling for $m\asymp d$ **and** the large-count localisation
argument of the companion note. A marginal price near $d$ alone cannot
rule out an unrelated optimum at much larger counts. The imposed
$w=1/n$ is outside this theorem. Formal substitution gives BIC ratio
$3/4$ and RMG ratio 1 but gives no endpoint risk theorem. The greedy
shortlist and the combined regular/irregular package are separate rules.

For positive powers these names require a convention. A literal charge
$c\log n$ per bin gives $p=c/c_\beta$ and local ratio $p/f^\alpha$.
A weighted analogue $c\log n\, W_\alpha$ has constant ratio
$c/c_\beta$. In particular $c=1$ and $c=4/3$ reproduce the BIC and
interior RMG leading prices in the weighted family. The latter is a
linear surrogate on the weighted dimension, not the nonlinear RMG
criterion. Either $O(m)$ charge, including $2W_\alpha$, is negligible
on every compact count range. A nonnegative such penalty cannot prevent
divergence: compare the penalised optimum with arbitrarily large fixed
$z$ where the unpenalised cost tends to minus infinity. The same
argument works for a uniformly signed error of size $o(\Lambda m)$
added to $2W_\alpha$ when the resulting penalty stays nonnegative.

**Prior height-dependent penalty.** The [2009 RMG report](fixed-relative-width.md#what-is-attributable-to-rozenholc-mildenberger-and-gather)
also studies R, equation (11) on p. 6. On the log-likelihood scale it
adds $a\sum_I g_I$ to $c\log\binom{n-1}{D-1}+(\log D)^{5/2}$.
They test $c=1,a=0.5$ and relate a different calibration to Massart
(2007), (7.33), on p. 9. Their coefficient is unrelated to the power
index. Our $W_1=\sum_I g_I-\int g^2$ shares the sum of heights.
The subtraction, the growing multiplier and the score being optimised
matter. Height-dependent penalties already occur in this literature.

## 6. Which leave-one-out?

**Keep the partition, refit heights.** For a deletion in bin $j$ put
$e_j=1_{I_j}/|I_j|$, $g^{(-j)}=g+(g-e_j)/(n-1)$. Every observation
there has the same deleted fit. The exact total LOO score is
$$
-Q_\alpha+P_{\rm loo},\qquad
P_{\rm loo}=\sum_{j:N_j>0} N_j
[S_\alpha(g^{(-j)},x_j)-S_\alpha(g,x_j)],\quad x_j\in I_j .
$$
A singleton gives infinite log loss. On the uniform interval event
of §2, for every fixed $\alpha\ge0$, simultaneously over all partitions,
$$
\boxed{P_{\rm loo}=\frac{2n}{n-1}W_\alpha+
O_\alpha\!\left(\frac{m}{nw}\right).}
$$
Constants may depend on the density bounds. Indeed the derivative in
direction $b$ is $\int g\phi''(g)b-\phi''(g(x))b(x)$.
The integrated part cancels on summing since
$\sum N_j(g-e_j)=0$. The evaluation part gives the displayed leading
term. Deleted and full heights stay in a fixed positive compact interval.
The sum of integrated squared increments is $O(m/n)$ since
$\sum N_j\|e_j-g\|^2= n(\sum g_j-\int g^2)$.
The sum of squared increments at deleted points is
$O(\sum_j 1/(n|I_j|))$. Taylor's remainder gives the claim.
For $m\ge2$ the leading term dominates the remainder as $W_\alpha$
is comparable to $m-1$. For one bin the penalty is zero.
Thus this LOO criterion is AIC-like on the fixed-partition scale.
Equal first-order penalties do not imply identical selected counts.

Two useful checks, with all occupied counts at least two for log loss:
$$
P_{\rm loo,0}=2\sum_{j:N_j>0} N_j
\log\frac{1-1/n}{1-1/N_j},\qquad
P_{\rm loo,1}=\left(\frac{2n}{n-1}+\frac{n}{(n-1)^2}\right)W_1 .
$$
For the quadratic identity the extra positive term is exactly
$\sum_j N_j\|g^{(-j)}-g\|^2=nW_1/(n-1)^2$. The linear terms
in the expansion of the integrated squared norm cancel.
The usual quadratic criterion keeping $\int g^2$ at its full-sample
value and deleting only in the evaluation term gives exactly
$2nW_1/(n-1)$ instead. See [the block calculation](block-price.md).
An unbiased fixed-partition correction does not account for searching
over the positions of all cuts.

**Refit the partition too.** For the full-sample best partition $\pi_m$
and the training-fold best $\pi_m^{(-i)}$ at the same count, denote
deleted heights on a specified partition by $g_{-i,\pi}$. Add to the
fixed-cut LOO score at $\pi_m$ the exact term
$$
\sum_i [S_\alpha(g_{-i,\pi_m^{(-i)}},X_i)
       -S_\alpha(g_{-i,\pi_m},X_i)] .
$$
It vanishes for stable cuts. The fixed-cut expansion supplies no
bound on this term. For genuine refitting, exchangeability gives
$E[\mathrm{LOO}_{\rm refit}(m)]/n
= E D_\alpha(f,g_{n-1,m})-\int\phi_\alpha(f)$ for a symmetric
training rule, allowing infinite expectation. The training rule here
uses the same width convention as the folds. Even for a fixed count
a rare empty bin can make the expected unsmoothed log loss infinite.
An oracle theorem for minimising refitted LOO over counts would need
uniform fluctuation control or stability and a treatment of empty
bins. It remains open here.

## 7. What the conclusions cover

The divergence in the weak-price regime means loss divided by $h^2$
tends to infinity. It does not by itself imply inconsistency. These
asymptotics concern an unrestricted search with a shrinking minimum
width. A fixed menu, a regular grid of equal bins or a hard cap on
the count changes the number of noise opportunities. The transition
at exact critical price also needs finer analysis to select a unique
allocation. The [numerical checks](../sim/power_penalties/check.py)
test finite algebra and constants, not the stochastic limit.
