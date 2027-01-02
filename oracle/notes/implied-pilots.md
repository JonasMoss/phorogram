# Implied pilots, and how good a pilot has to be

*By an AI agent. An AI referee read sections 1 to 4 of the first version and found no false statement, but gaps, which are repaired here. The shorter proof of Theorem 1, the general form of Theorem 2, and Theorem 3 with its proof
come from a second agent and were checked by the author of this note only. None is in Lean, except the example in section 1 ([`distance_difference`](../lean/AttainmentExample.lean), for ten observations). Section 5 is a heuristic, checked by [simulation](../sim/pilot_quality/README.md) and by a referee. Section 6 is a
[simulation study](../sim/pilot_tuning/README.md).*

**Status: parked.** No main theorem and no choice of pilot depends on this note. Two remarks from it are in the [risk paper](../note/histograms.tex): a constant added to the pilot does not matter, and with bounded bins a consistent slope is enough.
Theorem 3 is the only proof here that is not routine. It assumes an error that does not depend on the sample, so it does not cover the pilots in use. A reason to return would be a version for such pilots, with a bound per unit of length.

**In short.**

1. The rules here that reach the oracle's constant choose cuts with a pilot, given or implied. A pilot is good if its error is nearly constant over the length of a bin.
2. The loss from a pilot error is exactly what the error leaves behind in the histogram (Theorem 2). It is at most quadratic in the error, in the Brownian model on a window (Theorem 3).
3. One curve $q$ describes this loss for all smooth densities, and it predicts the loss at real sample sizes.
4. **It does not change the choice of pilot.** Pooled leave-one-out CV was better than every rule that the theory suggested.

Notation: $f\in H^1[0,1]$ is a density, $\varepsilon=n^{-1/3}$, $\Gamma=F_n-F$, $\|\cdot\|$ is the norm of $L^2[0,1]$. Histograms $H$ have heights
$N_I/(n|I|)$. $L(H)=\|H-f\|^2$, $L_*=\inf L$ and $G_H=F_n-\int_0^\cdot H$, which is zero at the edges of the bins.

## 1. What a pilot does

A sample has 20%, 30% and 50% of its points in the three thirds of $[0,1]$. One cut is allowed, at $\frac13$ or $\frac23$.

| Cut | Heights | $\int H^2$ | $\int xH$ |
|---|---|---|---|
| $\frac13$ | 0.60, 1.20 | 1.080 | 0.567 |
| $\frac23$ | 0.75, 1.50 | 1.125 | 0.583 |

The data give the heights. A pilot $g$ only decides which cut has the smaller $\int H^2-2\int Hg$. For $g(x)=c+sx$ the difference between
the scores of $\frac23$ and $\frac13$ is $0.045-\frac s{30}$. The level $c$ drops out, since both histograms have mass one. All slopes above
$1.35$ give the same cut, and a pilot that is too flat gives the other one.

## 2. Implied pilots

**A slope is a pilot.** For $g\in H^1[0,1]$ integration by parts gives $\int Hg=\int g\,dF_n+\int G_Hg'$, so
$$
\|H-g\|^2=\Big\{\int H^2-2\int G_Hg'\Big\}+\text{terms without }H .
$$
In braces is the criterion $K_{g'}$ of [the slope rule](knot-density-slope.md). So a slope $\hat s$ is the pilot $\int_0^\cdot\hat s$ with any constant added.

**Rules that score a histogram by its own smooth part.** Let $P$ be an orthogonal projection, and let $\widehat H$ minimize
$J(H)=-\|H\|^2+\Lambda\|H-PH\|^2$ over some set of histograms, $\Lambda>1$. Put $Q(H)=-\|H\|^2+\Lambda\|H-P\widehat H\|^2$. Then $Q\ge J$ with equality at $\widehat H$, so
$\widehat H$ minimizes $Q$ too. Completing the square, $\widehat H$ is a best histogram of the set for the pilot
$$
g=\frac{\Lambda}{\Lambda-1}P\widehat H .
$$

| Rule | Implied pilot |
|---|---|
| [Own lines](intrinsic-histogram.md), penalty alone ($\Lambda=\infty$) | the histogram's own blockwise lines $P_k\widehat H$ |
| [High frequencies](penalized-sharp.md) | its own first $m$ cosines, $\frac\Lambda{\Lambda-1}P_m\widehat H$ |

This pilot depends on $\widehat H$. So it does not contradict the remark in [intrinsic-histogram.md](intrinsic-histogram.md) that the score is not a distance to a fixed target. The converse fails:
a histogram can be the best one for its own implied pilot without minimizing $J$. In fact every histogram is the best one for $g=H$. The question is whether the pilot is good.

## 3. Good pilots

Let $\mathcal H$ be the histograms with bins of length at most $w=\beta_n\varepsilon\le1$, $\beta_n\ge1$ deterministic. A pilot is any $g\in L^2[0,1]$ computed from the sample. Let
$$
D_g(H)=\|H-g\|^2-\inf_{\mathcal H}\|\cdot-g\|^2,\qquad R(H)=L(H)-L_w,\quad L_w=\inf_{\mathcal H}L,\qquad
\kappa_w(g)=\inf_{u\in H^1}\big\{w\|u'\|+\|g-f-u\|\big\}.
$$
A rule $\widehat H$ is *sharp* if $n^{2/3}\,\mathbb E[L(\widehat H)-L_*]\to0$.

> **Theorem 1.** Let $\beta_n\to\infty$ and $\widehat H\in\mathcal H$. For every pilot with $n^{2/3}\,\mathbb E\kappa_w(g)^2\to0$,
> $$\widehat H\text{ is sharp}\iff n^{2/3}\,\mathbb ED_g(\widehat H)\to0 .$$

So a histogram that is nearly the best one for one good pilot is sharp, and a sharp one is nearly the best one for all good pilots. $\kappa_w$ is the K-functional
between $L^2$ and $H^1$, which is equivalent to the $L^2$ modulus of continuity of $g-f$ at distance $w$. Two choices of $u$:

| | Sufficient condition | Bound on the bins |
|---|---|---|
| $u=g-f$ (slope) | $\beta_n^2\,\mathbb E\|g'-f'\|^2\to0$ | needed |
| $u=0$ (level) | $n^{2/3}\,\mathbb E\|g-f\|^2\to0$ | not needed |

The first row is the slope rule as a corollary. It weakens the condition $\beta_n^4\,\mathbb E\|\hat s-f'\|^2\to0$ in the growing cap corollary of
[knot-density-slope.md](knot-density-slope.md). The second is the condition of [general-pilots.md](general-pilots.md).

*Proof.* The two criteria differ by $-2\int H(g-f)$ plus terms without $H$. For $u\in H^1$ we have $\int(H-h)u=\int(G_H-G_h)u'$. So for $H,h\in\mathcal H$
$$
\Big|\big[\|H-g\|^2-\|h-g\|^2\big]-\big[L(H)-L(h)\big]\Big|=2\Big|\int(H-h)(g-f)\Big|\le2\kappa_w(g)\max\Big\{\|H-h\|,\frac{\|G_H-G_h\|}w\Big\}.
$$
*$G_H$ is small if the loss is.* On a bin $I$, $G_H$ is $\Gamma$ minus its linear interpolation plus $\int_l^x(f-\bar f)$. The first part is at most $2D_w(x)$, with
$D_w(x)$ the largest $|\Gamma(J)|$ over intervals $J\subset[x-w,x+w]$. The second is zero at both ends of $I$, so its norm is at most
$\frac{|I|}\pi\|f-\bar f\|_I$. As $\|f-\bar f\|^2\le L(H)$,
$$
\|G_H\|\le N+w\sqrt{L(H)},\qquad N=2\Big(\int D_w^2\Big)^{1/2},\qquad\mathbb EN^2\le\frac{Cw}n .
$$
The last bound holds since $\mathbb ED_w(x)^2\le\frac CnF([x-w,x+w])$. So the maximum is at most $\sqrt{L(H)}+\sqrt{L(h)}+2N/w$.

*Comparison.* With $\kappa=\kappa_w(g)$, taking the infimum over $h$ and using $2ab\le\frac12a^2+2b^2$,
$$
\tfrac12R(H)-\delta\le D_g(H)\le\tfrac32R(H)+\delta,\qquad\delta=3\kappa^2+4\kappa\sqrt{L_w}+4\kappa N/w .\tag{1}
$$
*Expectations.* Let $r_n^2=\mathbb E\kappa^2=o(\varepsilon^2)$. Bins of length about $\varepsilon$ give $\mathbb EL_w\le C\varepsilon^2$. By Cauchy and Schwarz
$\mathbb E\delta\le3r_n^2+C\varepsilon r_n+C\beta_n^{-1/2}\varepsilon r_n=o(\varepsilon^2)$.

*The bound on the bins.* Cut bins longer than $w$ into equal pieces longer than $w/2$. The squared bias does not grow. Split $[0,1]$ into cells of length $w$ and let $S$ be the sum over the cells of the largest
$\Gamma(J)^2$ in three neighbouring cells. The count errors cost at most $4S/w$, and $\mathbb ES\le C/n$. So $0\le n^{2/3}\mathbb E[L_w-L_*]\le C/\beta_n\to0$. $\square$

**Rate.** If $r_n\le\varepsilon$, then $\mathbb E[L(\widehat H)-L_*]\le2\,\mathbb ED_g(\widehat H)+C_f(\varepsilon r_n+\varepsilon^2/\beta_n)$.

**Remarks.**

* *Other sets.* The proof works for each $\mathcal H'\subset\mathcal H$ with $n^{2/3}\mathbb E[\inf_{\mathcal H'}L-L_*]\to0$, with $D_g$ relative to $\mathcal H'$. This covers grids of knots and the forced cuts of the own lines.
* *All histograms.* With $u$ constant, $G_H$ is not used. So without any bound on the bins $n^{2/3}\,\mathbb E\inf_c\|g-f-c\|^2\to0$ is enough.
* *Rough densities.* Of $f$ only $\mathbb EL_w=O(\varepsilon^2)$ was used, so densities with jumps are allowed. But kernel pilots do not meet the condition there, see [pilot-jumps.md](pilot-jumps.md).
* *Other extensions*, not written out: a cap chosen from the data, the whole line with the bounds of the Lean proof of the slope rule, and regressograms. For projections on piecewise polynomials of degree $k$ one integrates by parts
  $k+1$ times. In two dimensions the level row works, but the slope row needs a new idea for the noise.

**How sharp is the slope condition?** It is not enough that $\beta_n\|\hat s-f'\|$ is bounded. Let $f(x)=2x$, $\hat s=0$ on a stretch of length $S=\beta_n^{-2}$ at zero and $\hat s=2$ elsewhere, $\beta_n\to\infty$,
$\beta_n^3\le\frac14n^{1/3}$. Then $\beta_n\|\hat s-f'\|=2$. On the stretch the criterion is $\int H^2$, so merging neighbours never hurts, and strictly helps if the heights differ. So we may assume that each minimizer has no two
neighbours in the stretch with union of length at most $w$. That leaves at most $\frac94S/w$ bins, over a length of at least $\frac34S$, with squared bias at least $0.02\,Sw^2=0.02\,\varepsilon^2$. Bins of length about $\varepsilon$ in
their place would pay $C\varepsilon^2S=o(\varepsilon^2)$ in mean. So no minimizer is sharp.

## 4. What a pilot error costs

The bound in (1) is linear in the pilot error. The truth should be quadratic, since the oracle is a minimum.

**An exact formula.** Let $S$ be any set, $\ell:S\to\mathbb R$, and let $\varphi:S\to L^2$. For $e\in L^2$ let $s_a$ minimize $\ell(s)-2a\int\varphi(s)e$, $a\in\mathbb R$, and write $\mu(a)=\int\varphi(s_a)e$.

> **Theorem 2.** $\mu$ is nondecreasing, and
> $$\ell(s_a)-\ell(s_0)=2\int_0^a\big(\mu(a)-\mu(t)\big)\,dt .$$

*Proof.* $V(a)=\min_s\{\ell(s)-2a\int\varphi(s)e\}$ is a minimum of affine functions, so it is concave. $-2\mu(a)$ is a supergradient at $a$. So $\mu$ is nondecreasing and $V(a)-V(0)=-2\int_0^a\mu$. By definition
$\ell(s_a)-\ell(s_0)=V(a)-V(0)+2a\mu(a)$. $\square$

This is an envelope theorem and has nothing to do with histograms. For us $s=H$, $\ell=L$, $\varphi(H)=H$, and $H_a$ is the best histogram for the pilot $f+ae$. In words: **a pilot error costs as much as it leaves traces in the histogram.**

* It holds **on every sample**, also when $e$ is computed from the same sample.
* $L(H_a)$ grows with $|a|$ on both sides of zero, on every sample. For $e\propto f'$ this is Proposition 3 of [knot-density-slope.md](knot-density-slope.md).
* It holds for every set of partitions with minimizers, and for Bregman losses, with $\varphi(H)=\log H$ for Kullback and Leibler.
* In mean, $X(a)=\mathbb E[L(H_a)-L(H_0)]=2\int_0^a(m(a)-m(t))dt$ with $m(a)=\mathbb E\int H_ae$. If $e$ is fixed, $m$ is the trace in the *mean* histogram.

**The quadratic law.** If $m(t)-m(0)\approx\chi t$, then $X(a)\approx\chi a^2$. For fixed $n$ and finitely many partitions this cannot hold down to zero: $m$ is then a step function, since the counts take finitely many values. So the
law belongs to the limit, where the noise is Gaussian. There half of it can be proved.

Let $Y=G_0+W$ on $[0,T]$ with $W$ a Brownian motion and $G_0$ any fixed function in $H^1$, and let $\mathcal K$ be the partitions with knots in a finite grid that contains $0$ and $T$. $H_a$ has the heights $\Delta Y/|I|$ of the best partition for
the target $g_a=G_0'+ae$, with $e\in H^1$ fixed. The loss is $\|H-G_0'\|^2$.

> **Theorem 3.** Let $\sigma^2=\sup_a\mathbb E\min_K\|H_K-g_a\|^2$ over the $a$ in question. Then
> $$|m(a)-m(b)|\le\Lambda|a-b|,\qquad X(a)\le\Lambda a^2,\qquad\Lambda=\tfrac89\,\|e'\|^2\,T^2(1+\sigma).$$

The constant does not depend on the grid. It is far from sharp: in an example it is $177$ and the steepest slope of $m$ seen is $1.7$.

*Lemma.* Let $G$ be a primitive of the target and $Z=Y-G$. For a partition $K$ let $C_K$ be the polygon of $Z$ on $K$, let $p_K$ be the polygon of $G$ on $K$ minus $G$, and $U_K=C_K+p_K$, so that $U_K'=H_K-G'$. If $K$ and $K'$ are both minimizers, then
$\|U_K-U_{K'}\|^2\le\frac{16}3\|C_K-C_{K'}\|^2$.

*Proof.* Up to a constant the criterion is $\sum\{(\Delta Z)^2-(\Delta G)^2\}/|I|$. Splitting a bin at $x$ into lengths $\alpha,\beta$ adds $\frac{\alpha+\beta}{\alpha\beta}\{(Z-C_K)^2-p_K^2\}(x)$. This is not negative at a minimizer. At a knot $x$
of $K'$ we have $Z=C_{K'}$ and $p_{K'}=0$. So $|C_K-C_{K'}|\ge|p_K-p_{K'}|$ there, and by symmetry on $K\cup K'$. Between neighbours in $K\cup K'$ both differences are linear. Let the first one have end values $c_0,c_1$. The end values
of $U_K-U_{K'}$ lie between $0$ and $2c_0$, and $0$ and $2c_1$. The integral of the square of a linear function is $\frac{|I|}3(x_0^2+x_0x_1+x_1^2)$, which is convex, so its maximum is at a corner. The ratio is at most
$4\max\{1,\;c_0^2/(c_0^2+c_0c_1+c_1^2)\}\le\frac{16}3$, up to exchange of the ends. $\square$

*Proof of Theorem 3.* Let $V(a,W)=\min_K\{\|H_K\|^2-2\int H_Kg_a\}$, a minimum of finitely many smooth functions of $a$ and the values of $W$ on the grid. Its second derivative has a regular part and a negative part on the surfaces where two
partitions tie. There a derivative of $V$ in a direction $v$ jumps by some $n_v$, and the mass in this direction is $n_v^2$ times a measure that is the same for all directions.

* *Direction $a$.* No regular part. $\partial_aV=-2\int H_ae$, so $n_a^2=4\big(\int(U_K-U_{K'})e'\big)^2\le4\|e'\|^2\|U_K-U_{K'}\|^2$.
* *Noise in the direction $\psi_k$:* replace $dW$ by $dW+s\psi_kdt$, with $\psi_k=\frac T{k\pi}\phi_k^c$ and $\phi_k^c=\sqrt{2/T}\cos\frac{k\pi t}T$. Then $\partial_sV=2\int C_K'\psi_k$. $C_K=Z$ at $0$ and $T$ for all $K$, so $n_k^2=4\big(\int(C_K-C_{K'})\phi_k^s\big)^2$ with
  the sines $\phi_k^s$, which are an orthonormal basis. By Parseval and the lemma $n_a^2\le\frac{16}3\|e'\|^2\sum_kn_k^2$.
* *The noise directions have bounded mass.* The regular part is $2\|P_K\psi_k\|^2\le2\|\psi_k\|^2$. Gaussian integration by parts gives $|\mathbb E\partial_s^2V|=|\mathbb E[\partial_sV\,W(\psi_k)]|\le2\sigma\|\psi_k\|^2$. So the mass on the ties is at most
  $2(1+\sigma)\|\psi_k\|^2$ in mean, and $\sum_k\|\psi_k\|^2=\sum_kT^2/(k\pi)^2=T^2/6$.

Together $-\frac{d^2}{da^2}\mathbb EV\le\frac{16}3\|e'\|^2\cdot2(1+\sigma)\cdot\frac{T^2}6=2\Lambda$. As $\frac d{da}\mathbb EV=-2m$, $m$ has Lipschitz constant $\Lambda$, and $X(a)=2\int_0^a(m(a)-m(t))dt\le\Lambda a^2$. $\square$

The idea: moving the noise moves the ties. Gaussian noise cannot have too many ties, and a pilot error cannot do more at a tie than the noise can.

## 5. A second order theory (heuristic)

**The local model.** Near $x$ take $\ell(x)=(f/(nf'^2))^{1/3}$ as the unit of length and $|f'|\ell$ as the unit of height. The data become $t\,dt+dB$ for all smooth $f$. There the
problem is stationary, up to a constant in the pilot that does not matter. So an error $A\sin(\omega t+\varphi)$ costs $q(\omega)A^2/2$ per unit of length, with one universal function $q$. On $[0,1]$ this gives
$$
\mathbb E[L(\widehat H)-L_*]\approx\int_0^1\sum_kq\big(\omega_k\ell(x)\big)\tfrac12A_k^2\,dx\qquad\text{for }g-f=\sum_kA_k\sin(\omega_kx+\varphi_k),\tag{2}
$$
in mean over independent uniform phases. For fixed phases waves of nearby frequencies interact, since $\ell$ varies.

**The response.** Trace in the mean histogram, on a mesh of $\frac1{128}$, or $\frac1{512}$ for the last three. Simulation error at most $0.02$.

| $\omega$ | 0.2 | 0.4 | 0.8 | 1.6 | 2.4 | 5 | 12 | 20 | 40 |
|---|---|---|---|---|---|---|---|---|---|
| $q$ | 0.10 | 0.33 | 0.71 | 0.96 | 0.92 | 0.64 | 0.35 | 0.21 | 0.10 |

* *Slow errors:* $q(\omega)\approx c\,\omega^2$, only the slope counts. $c$ grows from $2.7$ to $3.0$ on meshes from $\frac1{32}$ to $\frac1{512}$, and extrapolates to about $3.1$.
* *Errors as long as a few bins:* nearly the full squared error is paid.
* *Fast errors* average out within the bins, about like $1/\omega$ for $5\le\omega\le40$. For $\omega\ge20$ the mesh still matters. White noise as error is outside this theory.
* *Quadratic:* for $\omega\le5$ amplitudes $0.1$ and $0.2$ give the same $q$. For $\omega=8$ and $12$ the larger one gives about 10% less.
* *Third order:* a slope that is 10% too flat costs $0.035$, one that is 10% too steep $0.022$, where the oracle has $0.236$.

**Formulas for constant slope errors.** Let $j(\epsilon)$ be the oracle's cost density when the data have slope $1+\epsilon$ and the target has slope $1$, as in [strict-excess.md](strict-excess.md), and $C=j(0)$. Scaling and the symmetry
$j(\epsilon)=j(-\epsilon)$ give, if $j$ is smooth,
$$
c=\frac C9-\frac{j''(0)}2,\qquad X(a)=c\,a^2-\Big(\frac{8c}3-\frac{16C}{81}\Big)a^3+O(a^4)\qquad\text{per unit of length.}
$$
With the $c$ of the simulation the cubic term is about $7$ to $8$, as observed. So the cost of too flat against too steep follows from $c$.

**Does it predict real samples?** 600 samples of $n=10^4$ and 500 of $n=10^5$, $g-f$ a wave of amplitude $0.15\,n^{-1/3}$. Entries are $10^3n^{2/3}$ times the excess. Nothing is fitted.

| Waves on $[0,1]$ | 1 | 3 | 8 | 20 | 50 | 120 |
|---|---|---|---|---|---|---|
| $\frac12+x$, $n=10^4$, predicted | 2.24 | 8.4 | 10.4 | 6.5 | 3.1 | 1.3 |
| observed | 1.92 | 7.8 | 10.5 | 6.4 | 2.9 | 1.1 |
| $\frac12+x$, $n=10^5$, predicted | 0.49 | 3.8 | 9.7 | 10.0 | 5.9 | 2.8 |
| observed | 0.52 | 3.5 | 9.4 | 10.1 | 5.8 | 2.4 |
| $1+0.8\cos2\pi x$, $n=10^5$, predicted | 0.38 | 1.6 | 5.2 | 9.3 | 8.9 | 5.3 |
| the same, $\ell$ capped at the modes | 0.18 | 1.4 | 5.2 | 9.5 | 9.1 | 5.4 |
| observed | 0.15 | 1.2 | 4.8 | 9.1 | 9.1 | 5.2 |

A truncated exponential behaves like the first density. For the cosine the slow waves cost less than (2) says. The reason is the points with $f'=0$, where $\ell$ is infinite. The cap is
$\ell\le(f/(nf''^2))^{1/5}$ at such a point, the scale at which the slope is no longer nearly constant.

**Slow errors.** For these (2) becomes
$$
\mathbb E[L(\widehat H)-L_*]\approx c\,n^{-2/3}\int f^{2/3}|f'|^{-4/3}\,\mathbb E(g'-f')^2\,dx .\tag{3}
$$
For a kernel pilot of order two and smooth $f$ the best bandwidth is then of order $n^{-1/7}$ in place of $n^{-1/5}$, and the relative excess of order $n^{-4/7}$ in place of $n^{-2/5}$, away from the modes. The weight is not integrable at
a mode. With the cap it gives a factor of order $n^{1/15}$.

## 6. Does it matter for the choice of pilot?

No. [18 densities](../sim/pilot_tuning/README.md), $n=10^2$ to $10^5$, with the test on fresh samples and a rule fixed beforehand: a change must lower the loss by 2% at every $n\ge10^3$ and cost no density more than 10%.

1. **Keep the pool** of splines, cosines, Legendre polynomials and a Gaussian kernel with one leave-one-out CV ([sim/pools](../sim/pools/README.md)). No rule passed the test. Change in the loss in per cent:

   | Rule, against CV in the same family or pool | $10^3$ | $10^4$ | $10^5$ | worst density |
   |---|---|---|---|---|
   | Kernel, bandwidth $\times1.19$ | $+7$ | $-2$ | $-2$ | $+88$ |
   | Kernel, bandwidth $\times n^{2/35}$ | $+23$ | $+16$ | $+12$ | $+264$ |
   | Kernel, CV for the slope | $+20$ | $+14$ | $+8$ | $+121$ |
   | Kernel, CV for (3) | $+47$ | $+68$ | $+72$ | $+1456$ |
   | Kernel, CV for (2) | $+1$ | $0$ | $+1$ | $+59$ |
   | Kernel and cosines, CV for (2) | $+1$ | $+1$ | $+6$ | $+40$ |

2. *Why CV is good enough.* For splines and cosines the best levels for the pilot's own error and for its slope nearly agree. For kernels the effect is there: the best bandwidth is 1.00, 1.10, 1.25 and 1.45 times the best one for the
   pilot, for $n=10^2$ to $10^5$. But knowing this is worth 1% to 6%, and the noise of CV costs 8% to 22%.
3. *(2) is a good description.* At CV levels its median ratio to the observed excess is 0.90 to 0.98, though the pilot uses the same sample. It orders the families almost perfectly, but so does the pilot's own error.
4. *(3) is not usable.* It is 4 to 12 times too high, since the errors of real pilots are not slow, and the weight explodes where $f$ is flat.
5. **One kernel is nearly as good as the pool, if it is corrected at the boundary.** A Gaussian kernel with linear boundary correction, alone, against the pool:

   | | $10^3$ | $10^4$ | $10^5$ |
   |---|---|---|---|
   | Corrected kernel | $+0.6\ (0.5)$ | $-0.4\ (0.6)$ | $+4.2\ (0.4)$ |
   | worst density | $+25$ | $+20$ | $+20$ |
   | Reflected kernel | $+11.0\ (0.6)$ | $+9.2\ (0.7)$ | $+12.5\ (0.5)$ |

   This is the simplest pilot that does well. At $n=100$ it lost up to 52% to the reflected kernel. The theorem for [the pool](pooled-pilot-sharp.md) covers the reflected kernel, not this one.

Not tested: the whole line, budgets of bins, bandwidths that vary with $x$.

## 7. Open

1. The other half of the quadratic law, a lower bound, and both per unit of length on the line. For that the arguments of [mean-constant.md](mean-constant.md) have to be uniform over small fields.
2. Existence of $q(\omega)$. Theorem 3 gives a derivative of $m$ for almost every $a$, not at zero.
3. (2) for densities with $f'\ne0$, and the contribution of the modes.
4. Is the boundary-corrected kernel with CV sharp? With a smooth compactly supported weight it is the local polynomial smoother of degree one in [general-pilots.md, section 5](general-pilots.md#local-polynomial-density-fitting), and the answer
   there is yes, in a draft that awaits review. The simulations used the Gaussian weight. For that the bounds on the tails of the kernel have to be checked.
