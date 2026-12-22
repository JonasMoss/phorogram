# Asymmetric kernels on the unit interval and the half-line

**Status.** Written proof, **not refereed**. The formula has one small simulation behind it (section 6).
LL = [limit-law.md](limit-law.md), OR = [one-rule.md](one-rule.md), A = [attainment.md](attainment.md), PT = [pilot-tail-upper.md](pilot-tail-upper.md).

Reflection is not the best pilot at a boundary. This note treats the beta kernel on $[0,1]$ and the gamma kernel on $[0,\infty)$. **At interior points they are Gaussian kernels whose bandwidth depends on the place, so $\Phi$ is the same function as in LL. Only the weights change.**

$h$ is the smoothing parameter ($h^2$ is Chen's $b$). $K_y(z)$ is a density in $z$ for each $y$, and $g(y)=\frac1n\sum_iK_y(X_i)$.

| | $I$ | $K_y$ | $\sigma(y)$ |
|---|---|---|---|
| Beta | $[0,1]$ | Beta$\,(y/h^2+1,\ (1-y)/h^2+1)$ | $\sqrt{y(1-y)}$ |
| Gamma | $[0,\infty)$ | Gamma$\,$(shape $y/h^2+1$, scale $h^2$) | $\sqrt y$ |

The local standard deviation is $h\sigma(y)(1+o(1))$. Fits, $\tau_n$, $m$, $\kappa$, $\Phi$ are those of LL, with $\Phi$ the function of the **Gaussian** kernel.

## 1. Statements

**Theorem 1 (beta kernel).** For every density $f\in H^1[0,1]$ and deterministic $h\to0$, $h\ge n^{-1+\delta}$ for some $\delta>0$ (and $h\le n^{-\delta}$ if $f$ is uniform), with the tolerance of LL, Theorem 1,
$$
m\sim\sqrt{\frac nh}\int_0^1\sqrt{\frac f\sigma}\;\Phi\Bigl(\frac{nh^3\sigma^3f'^2}f\Bigr)dx \tag{1.1}
$$
in probability, uniformly over the fits, with Borel contents. Almost surely if $nh^3$ is bounded, if $nh^3\to\infty$, or if $f$ is uniform. In particular $m\sim\kappa n^{2/3}\int(f|f'|)^{1/3}$, the oracle's count, for every $h\to0$ with $nh^3\to\infty$ if $f$ is not uniform.

**Theorem 2 (gamma kernel).** Let $f\in H^1[0,\infty)$ be a density with $\int xf'^2<\infty$, $h\to0$, $h\ge n^{-1+\delta}$, $\tau_n=o(n^{-7/3})$.

* (a) If the tail is eventually monotone and
$$
\int_0^\infty\sqrt{f(x)}\,x^{-1/4}dx<\infty, \tag{1.2}
$$
then (1.1) holds with $\int_0^\infty$, in the same sense, with Borel contents.
* (b) If the integral in (1.2) is infinite and $nh^3$ is bounded, then $m\sqrt{h/n}\to\infty$ almost surely. No condition on the tail.

**Tails.** For $f\asymp x^{-1-\alpha}$ (1.2) says $\alpha>\frac12$. With the ordinary or reflected Gaussian kernel the condition is $\int\sqrt f<\infty$, which is $\alpha>1$. The gamma kernel is wider in the tail, so it leaves less noise there.

**Theorem 3 (risk at the usual bandwidth).** Let $f'$ be Lipschitz on $[0,1]$, $f$ not uniform. With the beta kernel and $nh^3\to\infty$, $h=o(n^{-1/6})$, the fit has the oracle's risk, $n^{2/3}\mathbb E\|H-f\|_2^2\to C\int(f|f'|)^{2/3}$, its count and its contents. **This includes $h=cn^{-1/5}$, the order that is best for the pilot itself.**

With reflection and $f'(0)\ne0$ or $f'(1)\ne0$ the risk fails at $b=cn^{-1/5}$: it needs $b=o(n^{-2/9})$ (A, Theorem 3). So here a pilot that is good at the boundary makes a difference of leading order.

*Domination.* $\sqrt{f/\sigma}\,(nh^3\sigma^3f'^2/f)^{1/6}=(nh^3)^{1/6}(f|f'|)^{1/3}$: **$\sigma$ cancels**. So the integrand is at most $C\{\sqrt{f/\sigma}+(nh^3)^{1/6}(f|f'|)^{1/3}\}$. $\int_0^1\sqrt{f/\sigma}<\infty$ as $f$ is bounded and $\int_0^1(x(1-x))^{-1/4}dx=1.694\ldots$

## 2. Facts about the kernels

$F_y$ is the distribution function of $K_y$, $Z_y\sim K_y$, $s(y)=h\sigma(y)+h^2$. $C$ is absolute. For the gamma kernel $h\le1$.

* (K1) $|\mathbb EZ_y-y|\le Ch^2$ and $\|Z_y-y\|_{L^p}\le C_ps(y)$.
* (K2) $\int K_y(z)^2dz\le C/s(y)$, since $K_y$ is log-concave with standard deviation at least $cs(y)$.
* (K3) $\int K_y(z)dy\le C$ and $\int K_y(z)^2dy\le C/s(z)$ for all $z$. Also $\bigl|\int_IK_y(z)dy-1\bigr|\le Ch^2/(h^2+\sigma(z)^2)$.
* (K4) **$F_y(z)$ is decreasing in $y$**, because the family has a monotone likelihood ratio in $y$.
* (K5) *Locally Gaussian.* Let $V_0$ be a compact interval in the interior and $b=h\sigma(y)$. For $j=0,1,2$ and $y\in V_0$
$$
b^j\partial_y^jK_y(z)=b^j\partial_y^j\varphi_{b_0}(z-y)\big|_{b_0=b}+O\bigl(h^{1/2}b^{-1}e^{-c|z-y|/b}\bigr),
$$
$\varphi_{b_0}$ the $N(0,b_0^2)$ density.

*Proofs.* (K1), (K2), (K4) are standard. (K5) is Stirling's formula for $\log K_y(z)$, which is explicit, on $|z-y|\le h^{3/4}$, and log-concavity beyond. The derivative of $b$ itself in $y$ gives a term of relative size $O(h)$. (K3): with $N=h^{-2}$ the beta kernel is $(N+1)\binom N{Ny}z^{Ny}(1-z)^{N(1-y)}$, the binomial weight at a real argument. Its integral over $y$ differs from the sum over integers, which is $\frac{N+1}N$ after normalization, by the error of the Euler and Maclaurin formula. The gamma kernel is $N$ times the Poisson weight in the same way. The second bound uses $\sup_yK_y(z)\le C/s(z)$ up to tails.

**Consequences.** Let $f\in H^1(I)$, for the gamma kernel with $\int xf'^2<\infty$.

* (E1) $\mathbb Eg(y)-f(y)=\int f'(z)\{\mathbf 1_{z>y}-F_y(z)\}dz$ up to sign. The weight has integral at most $Cs(y)$ in $z$ and $Cs(z)$ in $y$. By Schur's test
$$
\|\mathbb Eg-f\|_2^2\le C\int f'^2s^2\le Ch^2\int f'^2(1+\sigma^2).
$$
* (E2) $(\mathbb Eg)'(y)=\int f'(z)\{-\partial_yF_y(z)\}dz$, and by (K4) the weight is nonnegative, with integral at most one in $y$ and at most one in $z$. So **the pilot's mean varies no more than $f$**, $\mathrm{TV}(\mathbb Eg)\le\mathrm{TV}(f)$. On a set $S$ the variation is at most $\int|f'|w_S$, $0\le w_S\le1$, $w_S\to0$ outside $\bar S$. Moreover $\|(\mathbb Eg)'\|_2\le\|f'\|_2$ and $(\mathbb Eg)'\to f'$ in $L^2$.
* (E3) $\mathbb E\|g-\mathbb Eg\|_{2,S}^2\le\frac Cn\int_S\int K_y^2f\le\frac C{nh}\Bigl\{\int_S\frac f\sigma+o(1)\Bigr\}$. On $I$ it is at most $C_f/(nh)$.
* (E4) *Bousquet.* The envelope is at most $C/h$ by (K3), and the variance at most $C\sup f$ by Schur's test. For deviations of order $(nh)^{-1/2}$ the exponent is at least $c\min(1/h,\sqrt{nh})\ge n^{c\delta}$.

So $\|g-f\|_2^2\le C(h^2+\frac1{nh})$ almost surely for large $n$.

## 3. Proof of Theorem 1, $nh^3$ bounded or $f$ uniform

Go through LL with $M=1/h$, $\varepsilon=(nh)^{-1/2}$, $t=F(x)/h$, $K_n=nh^3\to K$.

*Section 2 of LL* does not change: the local problem has the Gaussian kernel. *Theorem 15 is not needed.*

*Lemma 5 (energy).* $n\|g-f\|^2\le CM$ by (E1), (E3), (E4). The comparison histogram is the same.

*(3.4) on $V_0$.* By (K1), (K5) and (3.2) of LL, uniformly near $x\in G$: $|\mathbb Eg-f|\le h\,\tilde e(h)$, and $|(\mathbb Eg)'-f'(x)|+h|(\mathbb Eg)''|\le\tilde e(h)$. To see it write $f(z)=f(x)+f'(x)(z-x)+o(h)$ on windows. $\int\partial_yK_y=0$ and $\partial_y\mathbb EZ_y=1+O(h^2)$.

*Proposition 7 (local limit).* In the time $t$ the kernel at $x$ has standard deviation $f(x)\sigma(x)=:\beta$, which is continuous on $G$. The curvature is still $\gamma=\sqrt Kf'/f^2$. By (K5) $(Z^\circ,\pi^\circ)\Rightarrow(W,(\varphi_\beta*W)')$ in $C_{loc}$. Scaling by $\beta$,
$$
\mu=\gamma\beta^{3/2}=\sqrt K\,\frac{f'\sigma^{3/2}}{\sqrt f},\qquad s=\mu^2=\frac{K\sigma^3f'^2}f .
$$
The density of $X$ at zero scales with $\beta^{-1/2}$, and $dt/M=f\,dx$. So the integrand in LL, Corollary 9, is $f(f\sigma)^{-1/2}\Phi(s)=\sqrt{f/\sigma}\,\Phi(s)$.

*Lemma 6 (gaps).* The gain is local and the same. The far ends of a bin see the pilot through
$$
\zeta(l')-\zeta(l)=-\varepsilon\sum_ie(X_i)\ \text{ up to sign},\qquad e(z)=\int_l^{l'}K_y(z)dy-\mathbf 1_{l<z<l'} .
$$
Now $K$ is not a convolution, so this is not a difference of two local averages. Split $e$ into the parts near $l$ and near $l'$, of size $O(1)$ within a few $s(l)$, $s(l')$, and the *deep* part, $|e(z)|\le Ch^2/(h^2+\sigma(z)^2)$ by (K3).

* *Near parts, noise.* $\varepsilon^2n\int e^2f\le C\varepsilon^2ns(l)=C$. All moments are bounded as in LL.
* *Near parts, mean.* $\varepsilon n|\int ef|\le\varepsilon n\{C\,h^2+Ch^{3/2}\Omega(l)\}$, the first term from $|\int e\,dz|\le Ch^2$. The second is the bias term of LL. The first adds at most $h(\varepsilon nh^2)^2=K_nh\to0$ to the loss.
* *Deep part.* The mean is at most $\varepsilon n\cdot C_fh^2\log(1/h)$ and adds $K_nh\log^2(1/h)\to0$. The noise has variance $\varepsilon^2n\int e^2f\le C\varepsilon^2nh^2=Ch$. It is a function of $l,l'$ with at most polynomially many relevant values, so it is $o(1)$ uniformly. (If $f$ is uniform the mean of $g$ is exactly one and all mean parts vanish.)

*Section 6 of LL* does not contain the pilot.

*Lemma 11 (away from $G$).* In PT (1), (2) use $V_S\le\int_S|f'|+\mathrm{TV}_S(\mathbb Eg-f)\le3\int_{S}|f'|+o(1)$ by (E2), and (E3), (E4) for the noise. As in LL
$$
\limsup\sqrt{\tfrac hn}\,\sup m_R\le C_*\int_R\Bigl\{\sqrt{f/\sigma}+K^{1/6}(f|f'|)^{1/3}\Bigr\}dx .
$$
($\sum_S\sqrt{|S|\int_Sf/\sigma}\to\int_R\sqrt{f/\sigma}$ as the parts $S$ shrink, because $f/\sigma\in L^1$.) This holds up to the ends of $[0,1]$. **No strip needs separate treatment.**

*Lemma 12.* $\operatorname{Var}g'(y)\sim\frac{f(y)}{4\sqrt\pi\,n(h\sigma(y))^3}$ on $V_0$ by (K5), bounded below after division by $\lambda_n^2=(nh^3)^{-1}$. The mean of $g'$ on a cell is $c_J+o(1)$, and exactly zero for uniform $f$. The rest is the same.

*Sections 7, 8* do not change. $\blacksquare$

## 4. $nh^3\to\infty$, $f$ not uniform

As in the proof of OR, Theorem 3. The good blocks need conditions (P) and (D) of A on compact intervals $V_0$ in the interior only. There $(\mathbb Eg)'\to f'$ in $L^2$ by (E2), and the noise in $g'$ is that of a Gaussian kernel estimate with bandwidth between two multiples of $h$, by (K5). A, Lemma 1, needs $\|g-f\|_2\to0$, which is (E1), (E3). Outside $V_0$ use PT (1), (2) as in Lemma 11 above. Divided by $n^{2/3}$ the noise term is $(nh^3)^{-1/6}\int\sqrt{f/\sigma}\to0$, so only $C_*\int_{[0,1]\setminus V_0}(f|f'|)^{1/3}$ is left, and $V_0\uparrow(0,1)$.
General sequences: subsequences, as in LL. This proves Theorem 1. $\blacksquare$

(Condition (P) on all of $[0,1]$ would need $nh^4\to\infty$, because the kernel has width $h^2$ at the ends. That is why the ends are treated by counting.)

*Theorem 3.* $\mathbb Eg-f=f'(y)(\mathbb EZ_y-y)+O(\mathbb E(Z_y-y)^2)=O(h^2)$ uniformly, by (K1). So $\mathbb E\|g-f\|_2^2\le C(h^4+\frac1{nh})=o(n^{-2/3})$, and $\sqrt{L(H)}\le\sqrt{L_*}+2\|g-f\|_2+\sqrt{\tau_n}$ gives the risk. Count and contents are Theorem 1. $\blacksquare$

## 5. The half-line

*(b) and the local part of (a)* are section 3 with $\sigma=\sqrt y$. Energy: (E1) uses $\int xf'^2<\infty$, and the comparison histogram is that of LL, section 9. Far ends $l$ in Lemma 6: the noise of the near part has variance at most $C_f\sqrt l$, against the length $|l-l'|\ge cl$. The bias part adds at most $CK\,l^{3/2}\int_{\rm near\ l}f'^2/l\le CK\int xf'^2$. So
$$
\liminf\sqrt{h/n}\,\inf m\ge\int_G\sqrt{f/\sigma}\,\Phi(s)
$$
for all $G$, which gives (b), since $\inf\Phi>0$.

*Tail for (a).* Let $\int\sqrt f\,x^{-1/4}<\infty$ with a monotone tail. Then $x^{3/4}\sqrt{f(x)}\to0$, so $f=o(x^{-3/2})$ and $P(X>B)=o(B^{-1/2})$. Go through OR, Proposition 6, on shells $S=[r,2r)$, $R\le r\le B:=\min(nh,n^{2/3})$, with the local bandwidth $b_r=h\sqrt r$. $b_r/r\le h$ for $r\ge1$, so the kernel does not leave the enlarged shell, up to $e^{-cr/h^2}$. $Q=C\max\{rf(r/2),\,re^{-cr/h^2},\,n^{-7/8}\}$. $V_S\le CQ/r$ by (E2). (3.1) holds with $b_r$: the envelope is $Cb_r^{-1/2}$. So
$$
m_S\le C\Bigl[n^{7/12}+n^{2/3}Q^{2/3}+\sqrt{\tfrac nh}\,r^{1/4}\sqrt Q\Bigr]+\sqrt{CnQ\log n}+n^{3/2}\sqrt{r\tau_n}.
$$
Divide by $D_n=\sqrt{n/h}\,(1+nh^3)^{1/6}\ge c\max(\sqrt{n/h},n^{2/3})$ and sum over shells.

* $\sum_rr^{3/4}\sqrt{f(r/2)}\le C\int_{x>R/4}\sqrt f\,x^{-1/4}$, and $\sum_r(rf(r/2))^{2/3}\le C\sum_rr^{-1/3}\le CR^{-1/3}$.
* $\sum_rr^{1/4}n^{-7/16}\le Cn^{1/6-7/16}\to0$. The terms with $n^{7/12}$ and $\sqrt{n\log n}$ vanish as before.
* Tolerance: $n^{3/2}\sqrt{B\tau_n}\le n^{3/2+1/3}o(n^{-7/6})=o(n^{2/3})$.
* Beyond $B$ there are $O(nP(X>B)+n^{1/2})$ observations, and $nP(X>B)=o(nB^{-1/2})=o(\sqrt{n/h}+n^{2/3})$.

So the region $x>R$ holds a share that vanishes as $R\to\infty$. On $[0,R]$ use Lemma 11 and section 4. $\blacksquare$

## 6. A check

Uniform density, exact-knot solver of OR, section 6, same samples for both pilots. (1.1) predicts that the beta kernel gives $\int_0^1(x(1-x))^{-1/4}dx=1.694$ times as many bins as the reflected Gaussian with $b=h$. With the width $h\sqrt{y(1-y)+h^2}$, which is a guess for finite $h$, it is $1.63$ at $h=0.1$ and $1.67$ at $h=0.05$.

| $n$, $h$ (samples) | reflected, $m/\sqrt{n/h}$ | beta | ratio (s.e.) |
|---|---:|---:|---:|
| $10^3$, 0.1 (40) | 0.92 | 1.51 | 1.64 (0.06) |
| $4\cdot10^3$, 0.1 (24) | 0.92 | 1.40 | 1.53 (0.09) |
| $4\cdot10^3$, 0.05 (24) | 0.84 | 1.49 | 1.77 (0.06) |
| $1.6\cdot10^4$, 0.05 (6) | 0.82 | 1.38 | 1.68 (0.06) |

This checks the weight $\sigma^{-1/2}$ for one density. The argument of $\Phi$, the gamma kernel and the risk were not simulated. Code: [sim/limitlaw](../sim/limitlaw).

## 7. Remarks

1. *Other kernels of this kind.* The proof uses (K1) to (K5) only. With any such family and local standard deviation $h\sigma$ the count is (1.1), and the condition on the tail is $\int\sqrt{f/\sigma}<\infty$.
2. *Heuristic: $\sigma(x)=x$*, for example a lognormal kernel on $(0,\infty)$. This is a Gaussian kernel for $\log X$. The condition would be $\int\sqrt{f/x}\,dx<\infty$, which holds for every power tail.
3. A wider kernel in the tail leaves fewer noise bins but has more bias. For $f\in H^1$ the bias costs $\int\sigma^2f'^2<\infty$.
