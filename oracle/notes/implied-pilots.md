# Implied pilots, and how good a pilot has to be

*By an AI agent. Sections 2, 3 and 4 have paper proofs that nobody has refereed and that are not in Lean. Section 5 is a heuristic,
checked by [simulation](../sim/pilot_quality/README.md).*

**In short.** The rules here that reach the oracle's constant choose cuts with the help of a pilot, given or implied. A pilot is good if its error is
nearly constant over the length of a bin. To second order a pilot error costs a quadratic form, the same for all smooth densities up to scaling.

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

**Rules that score a histogram by its own smooth part.** Let $P$ be an orthogonal projection onto a space of smooth functions, and let $\widehat H$ minimize
$-\|H\|^2+\Lambda\|H-PH\|^2$ over some set of histograms, $\Lambda>1$. Since $\|H-PH\|=\min_{p\in\operatorname{ran}P}\|H-p\|$, $\widehat H$ is also the
minimizer for the fixed target $p=P\widehat H$. Completing the square, $\widehat H$ minimizes $\|H-g\|$ over the same set, with
$$
g=\frac{\Lambda}{\Lambda-1}P\widehat H .
$$

| Rule | Implied pilot |
|---|---|
| [Own lines](intrinsic-histogram.md), penalty alone ($\Lambda=\infty$) | the histogram's own blockwise lines $P_k\widehat H$ |
| [High frequencies](penalized-sharp.md) | its own first $m$ cosines, $\frac\Lambda{\Lambda-1}P_m\widehat H$ |

The factor makes the second pilot too steep. Without it (penalty alone) the rule should be close to the one with pilot $P_mdF_n$.

An implied pilot says nothing by itself, since every histogram is the best one for $g=H$. The question is whether the pilot is good.

## 3. Good pilots

Let $\mathcal H$ be the histograms with bins of length at most $w=\beta_n\varepsilon\le1$, $\beta_n\ge1$ deterministic. A pilot is any $g\in L^2[0,1]$ computed from the sample. Let
$$
D_g(H)=\|H-g\|^2-\inf_{\mathcal H}\|\cdot-g\|^2,\qquad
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
[knot-density-slope.md](knot-density-slope.md). The second is the condition of [general-pilots.md](general-pilots.md). Pilots with jumps, or with
small fast wiggles, are covered by the second only.

*Proof.* Let $g-f=u+v$ with $u\in H^1$. For $H,h\in\mathcal H$
$$
\big[\|H-g\|^2-\|h-g\|^2\big]-\big[L(H)-L(h)\big]=-2\int(H-h)v-2\int(G_H-G_h)u' .
$$
*$G_H$ is small if the loss is.* On a bin $I$, $G_H$ is $\Gamma$ minus its linear interpolation plus $\int_l^x(f-\bar f)$. The first part is at most $2D_w(x)$, with
$D_w(x)$ the largest $|\Gamma(J)|$ over intervals $J\subset[x-w,x+w]$. The second is zero at both ends of $I$, so its norm is at most
$\frac{|I|}\pi\|f-\bar f\|_I$. As $\|f-\bar f\|^2\le L(H)$,
$$
\|G_H\|\le N+\frac w\pi\sqrt{L(H)},\qquad N=2\Big(\int D_w^2\Big)^{1/2},\qquad\mathbb EN^2\le\frac{Cw}n .
$$
*Comparison.* So the difference above is at most $a+b\sqrt{L(H)}+b\sqrt{L(h)}$ with $a=4\|u'\|N$ and $b=\frac{2w}\pi\|u'\|+2\|v\|$. Let
$L_w=\inf_{\mathcal H}L$ and $R=L-L_w$. With $-x+b\sqrt x\le\frac{b^2}4$ and $b\sqrt R\le\frac12R+\frac12b^2$
$$
D_g(H)\le R(H)+a+2b\sqrt{L(H)}+\tfrac14b^2,\qquad R(H)\le2D_g(H)+2a+4b\sqrt{L_w}+b^2 .\tag{1}
$$
*Expectations.* Choose $u$ within a factor 2 of the infimum and let $r_n^2=\mathbb E\kappa_w(g)^2=o(\varepsilon^2)$. Then $\mathbb Eb^2\le16r_n^2$ and
$\mathbb Ea\le Cr_n(nw)^{-1/2}=C\beta_n^{-1/2}\varepsilon r_n$. Bins of length about $\varepsilon$ give $\mathbb EL_w\le C\varepsilon^2$, and a sharp rule has
$\mathbb EL(\widehat H)\le C\varepsilon^2$. So all error terms in (1) are $o(\varepsilon^2)$ in mean.

*The bound on the bins.* Cut bins longer than $w$ into equal pieces longer than $w/2$. The squared bias does not grow and the count errors cost at most $4S/w$ with
$\mathbb ES\le C/n$. So $0\le\mathbb E[L_w-L_*]\le C\varepsilon^2/\beta_n\to0$. For $u=0$ we have $a=0$ and $G_H$ is not used, so $\mathcal H$ can be all histograms. $\square$

**Rate.** If $D_g(\widehat H)=0$ and $r_n\le\varepsilon$, then $\mathbb E[L(\widehat H)-L_*]\le C_f(\varepsilon r_n+\varepsilon^2/\beta_n)$.

**The slope condition cannot be weakened in general.** Let $f(x)=2x$, $\hat s=0$ on $[0,\beta_n^{-2}]$ and $\hat s=2$ elsewhere, $\beta_n\to\infty$, $\beta_n^3\le\frac14n^{1/3}$. Then
$\|\hat s-f'\|=2/\beta_n\to0$. On the stretch the criterion is $\int H^2$, so merging bins never hurts, and there is a minimizer with $O(\beta_n^{-2}/w)$ bins there. Its
squared bias is at least $c\beta_n^{-2}w^2=c\varepsilon^2$, while the oracle pays $o(\varepsilon^2)$ there.

## 4. An exact formula for the excess

The bound in (1) is linear in the pilot error. The truth is quadratic, for a simple reason.

Fix a finite set of partitions and an error $e\in L^2$ that does **not** depend on the sample. Let $H_a$ be the best histogram for the pilot $f+ae$, let
$X(a)=\mathbb E[L(H_a)-L(H_0)]$ be the excess and $m(a)=\mathbb E\int H_ae$.

> **Proposition 2.** $m$ is nondecreasing, and for $a\ge0$
> $$X(a)=2\int_0^a\big(m(a)-m(t)\big)\,dt .$$
> So $X$ is nondecreasing on $[0,\infty)$. If $m$ has a derivative $\chi$ at zero, then $X(a)=\chi a^2+o(a^2)$.

*Proof.* On each sample $V(a)=\min_H\{L(H)-2a\int He\}$ is a minimum of finitely many affine functions of $a$. So it is concave, and its slope is $-2\int H_ae$ except at
finitely many $a$. Hence $\int H_ae$ is nondecreasing and $V(a)-V(0)=-2\int_0^a\int H_te\,dt$. By definition $L(H_a)-L(H_0)=V(a)-V(0)+2a\int H_ae$. Take means.
Also $X(a)-X(b)\ge2b\,(m(a)-m(b))\ge0$ for $a\ge b\ge0$. If $m(t)=m(0)+\chi t+o(t)$, the integral is $\frac12\chi a^2+o(a^2)$. $\square$

In words: **a pilot error costs as much as it leaves traces in the average histogram.** The first order term vanishes since the oracle is a minimum. That $X$ grows with the
size of the error extends Proposition 3 of [knot-density-slope.md](knot-density-slope.md) from slopes to all errors. The formula needs no asymptotics. What is not proved is that $m$ is
differentiable in the limit, though the average over samples should smooth out the jumps of $H_a$.

## 5. A second order theory (heuristic)

**The local model.** Near $x$ take $\ell(x)=(f/(nf'^2))^{1/3}$ as the unit of length and $|f'|\ell$ as the unit of height. The data become $t\,dt+dB$ for all smooth $f$. There the
problem is stationary, up to a constant in the pilot that does not matter. So the linear response in Proposition 2 is a convolution, waves of different frequency do not interact, and an
error $A\sin(\omega t+\varphi)$ costs $q(\omega)A^2/2$ per unit of length, with one universal function $q$. On $[0,1]$ this gives
$$
\mathbb E[L(\widehat H)-L_*]\approx\int_0^1\sum_kq\big(\omega_k\ell(x)\big)\tfrac12A_k^2\,dx\qquad\text{for }g-f=\sum_kA_k\sin(\omega_kx+\varphi_k) .\tag{2}
$$

**The response.** 1000 paths, error in the last digits about $0.01$. The second row is the excess, the third the trace in the mean histogram, which should be the same.

| $\omega$ | 0.2 | 0.4 | 0.8 | 1.6 | 2.4 | 5 | 12 |
|---|---|---|---|---|---|---|---|
| Excess, $q$ | 0.10 | 0.31 | 0.70 | 0.96 | 0.94 | 0.63 | 0.25 |
| Trace | 0.10 | 0.31 | 0.70 | 0.97 | 0.94 | 0.63 | 0.27 |

* *Slow errors:* $q(\omega)\approx c\,\omega^2$ with $c\approx2.5$. Only the slope counts.
* *Errors as long as a few bins:* nearly the full squared error is paid.
* *Fast errors* average out within the bins, about like $1/\omega$. This is for errors that do not depend on the sample. The sample itself as a pilot is useless.
* *Quadratic:* amplitudes $0.1$ and $0.2$ give the same $q$ within the error. Two waves together cost $0.0270$, and $0.0276$ if added up.

The condition of Theorem 1 is a coarse version of (2), since $\kappa_w(g)^2$ is of the order of $\sum_k\min(1,w^2\omega_k^2)A_k^2$.

**Does it predict real samples?** $n=10^5$, 300 samples, $g-f$ a wave of amplitude $0.0032$. Entries are $n^{2/3}$ times the excess. $q$ is taken from the local model, nothing is fitted.

| Waves on $[0,1]$ | 1 | 3 | 8 | 20 | 50 | 120 |
|---|---|---|---|---|---|---|
| $\frac12+x$, predicted | 0.00049 | 0.0035 | 0.0094 | 0.0101 | 0.0054 | 0.0021 |
| observed | 0.00049 | 0.0035 | 0.0095 | 0.0100 | 0.0056 | 0.0024 |
| $1+0.8\cos2\pi x$, predicted | 0.00036 | 0.0016 | 0.0050 | 0.0091 | 0.0089 | 0.0049 |
| observed | 0.00015 | 0.0012 | 0.0048 | 0.0092 | 0.0091 | 0.0052 |

A truncated exponential agrees as well as the first density. In the last two rows slow waves cost less than predicted. That density has a mode and an antimode, where $f'=0$ and the local model fails.

**What this says about choosing a pilot.** For smooth pilots only the slow part matters, and (2) becomes
$$
\mathbb E[L(\widehat H)-L_*]\approx c\,n^{-2/3}\int f^{2/3}|f'|^{-4/3}\,\mathbb E(g'-f')^2\,dx .\tag{3}
$$
1. *A pilot should be tuned for its slope, with this weight,* not for its own squared error. For a kernel pilot of order two and smooth $f$ the best bandwidth is then of order $n^{-1/7}$ in place of
   $n^{-1/5}$. The relative excess is of order $n^{-4/7}$ in place of $n^{-2/5}$, away from the modes. Compare [pilot-ranking.md](pilot-ranking.md).
2. *The modes.* The weight is not integrable at a simple zero of $f'$. The local model breaks down within $n^{-1/5}$ of it, where $\ell(x)$ reaches the distance to the zero. Cutting (3) off there gives a factor of order
   $n^{1/15}$. The table suggests that this overstates the cost.
3. *Reuse of the sample.* For a kernel pilot with bandwidth $b$ in local units, only the noise and no bias:

   | $b$ | 2 | 3 | 4 |
   |---|---|---|---|
   | From $q$ | 0.0284 | 0.0105 | 0.0049 |
   | Noise from a fresh sample | 0.0312 | 0.0107 | 0.0050 |
   | Noise from the same sample | 0.0260 | 0.0098 | 0.0049 |

   So for wide kernels the reuse does not matter here. Proposition 2 itself needs independence.
4. *The sign matters at third order.* A slope that is 20% too flat costs $0.175$ and one that is 20% too steep $0.060$, where the oracle has $0.255$. For 5% it is $0.0079$ and $0.0058$.

## 6. Open

1. Prove that the mean histogram of the local model is differentiable in the pilot, and that $q(\omega)/\omega^2$ has a positive finite limit at zero. With Proposition 2 this gives the quadratic law there.
2. Prove (2) for densities with $f'\ne0$, first for errors that do not depend on the sample, then for kernel pilots.
3. The contribution of the modes.
4. Can (3) be estimated from the sample well enough to choose a pilot by it? The slope needs its own pilot, and the weight is large near the modes.
5. The constants: is $q\le1$, and is there a formula for $c$?
