# Asymmetric kernels on the unit interval and the half-line

**Status.** Written proof, read by one referee ([H](../reviews/asymmetric-kernels-referee-H.md)): Theorems 1 to 3 right, four steps of the proof repaired. The repairs await a full second reading. The near-part noise estimate in section 3 has a further, unreviewed correction below. See also [general pilots](general-pilots.md) for a compact risk and count argument that avoids Lemma 6. The formula has one small simulation behind it (section 6).
LL = [limit-law.md](limit-law.md), OR = [one-rule.md](one-rule.md), A = [attainment.md](attainment.md), PT = [pilot-tail-upper.md](pilot-tail-upper.md).

Reflection is not the best pilot at a boundary. This note treats the beta kernel on $[0,1]$ and the gamma kernel on $[0,\infty)$. **At interior points they are Gaussian kernels whose bandwidth depends on the place, so $\Phi$ is the same function as in LL. Only the weight and the argument of $\Phi$ change.**

$h$ is the smoothing parameter ($h^2$ is Chen's $b$). $K_y(z)$ is a density in $z$ for each $y$, and $g(y)=\frac1n\sum_iK_y(X_i)$.

| | $I$ | $K_y$ | $\sigma(y)$ |
|---|---|---|---|
| Beta | $[0,1]$ | Beta$\,(y/h^2+1,\ (1-y)/h^2+1)$ | $\sqrt{y(1-y)}$ |
| Gamma | $[0,\infty)$ | Gamma$\,$(shape $y/h^2+1$, scale $h^2$) | $\sqrt y$ |

The local standard deviation is $h\sigma(y)(1+o(1))$ in the interior. Near the ends it is of order $s(y)=h\sigma(y)+h^2$. Fits, $\tau_n$, $m$, $\kappa$, $\Phi$ are those of LL, with $\Phi$ the function of the **Gaussian** kernel.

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
* (b) If the integral in (1.2) is infinite and $nh^3$ is bounded, then $m\sqrt{h/n}\to\infty$ almost surely. No monotonicity is needed.

**Tails.** For $f\asymp x^{-1-\alpha}$ (1.2) says $\alpha>\frac12$. With the ordinary or reflected Gaussian kernel the condition is $\int\sqrt f<\infty$, which is $\alpha>1$. The gamma kernel is wider in the tail, so it leaves less noise there.

**Theorem 3 (risk at the usual bandwidth).** Let $f'$ be Lipschitz on $[0,1]$, $f$ not uniform. With the beta kernel and $nh^3\to\infty$, $h=o(n^{-1/6})$, the fit has the oracle's risk, $n^{2/3}\mathbb E\|H-f\|_2^2\to C\int(f|f'|)^{2/3}$, its count and its contents. **This includes $h=cn^{-1/5}$, the order that is best for the pilot itself.**

With reflection and $f'(0)\ne0$ or $f'(1)\ne0$ the risk fails at $b=cn^{-1/5}$: it needs $b=o(n^{-2/9})$ (A, Theorem 3). At $b=cn^{-1/5}$ reflection changes the **order** of the risk, to at least $n^{-3/5}$. With $b=o(n^{-2/9})$ reflection has the oracle's risk too. The gain comes from a bias of order $h^2$ at the ends, so other pilots with this property, such as a local linear estimate, should do the same.

*Domination.* $\sqrt{f/\sigma}\,(nh^3\sigma^3f'^2/f)^{1/6}=(nh^3)^{1/6}(f|f'|)^{1/3}$: **$\sigma$ cancels**. So the integrand is at most $C\{\sqrt{f/\sigma}+(nh^3)^{1/6}(f|f'|)^{1/3}\}$. $\int_0^1\sqrt{f/\sigma}<\infty$ as $f$ is bounded and $\int_0^1(x(1-x))^{-1/4}dx=1.694\ldots$

## 2. Facts about the kernels

$F_y$ is the distribution function of $K_y$, $Z_y\sim K_y$, $s(y)=h\sigma(y)+h^2$. $C$ is absolute. For the gamma kernel $h\le1$.

* (K1) $|\mathbb EZ_y-y|\le Ch^2$ and $\|Z_y-y\|_{L^p}\le C_ps(y)$.
* (K2) $\int K_y(z)^2dz\le C/s(y)$, since $K_y$ is log-concave with standard deviation at least $cs(y)$.
* (K3) $\int K_y(z)dy\le C$ and $\int K_y(z)^2dy\le C/s(z)$ for all $z$. Also $|\int_IK_y(z)dy-1|\le C(h^2+e^{-z/h^2}+e^{-(1-z)/h^2})$ for the beta kernel and $\le e^{-z/h^2}$ for the gamma kernel.
* (K4) **$F_y(z)$ is decreasing in $y$**, because the family has a monotone likelihood ratio in $y$.
* (K5) *Locally Gaussian.* Let $V_0$ be a compact interval in the interior and $b=h\sigma(y)$. For $j=0,1,2$ and $y\in V_0$
$$
b^j\partial_y^jK_y(z)=b^j\partial_y^j\varphi_{b_0}(z-y)\big|_{b_0=b}+O\bigl(h^{1/2}b^{-1}e^{-c|z-y|/b}\bigr),
$$
$\varphi_{b_0}$ the $N(0,b_0^2)$ density.

*Proofs.* (K1), (K2), (K4) are standard. (K5) is Stirling's formula for $\log K_y(z)$, which is explicit, on $|z-y|\le h^{3/4}$, and log-concavity beyond. The derivative of $b$ itself in $y$ gives a term of relative size $O(h)$. 

(K3): let $N=h^{-2}$ and $p_N(u;z)=\binom Nuz^u(1-z)^{N-u}$ for real $u$, so $\int_IK_y(z)dy=\frac{N+1}N\int_0^Np_N(u;z)du$. From $\partial_zp_N(u;z)=N\{p_{N-1}(u-1;z)-p_{N-1}(u;z)\}$
$$\partial_z\int_0^Np_N(u;z)du=N\int_{-1}^0p_{N-1}(u;z)du-N\int_{N-1}^Np_{N-1}(u;z)du .$$
$Np_{N-1}(v-1;\cdot)$ is the density of Beta$(v,N+1-v)$. The integral is $0$ at $z=0$. So with $V$ uniform on $(0,1)$ and $B$ of law Beta$(V,N+1-V)$ given $V$
$$\int_IK_y(z)dy=(1+h^2)\bigl\{1-\Pr(B>z)-\Pr(B>1-z)\bigr\},\qquad\Pr(B>z)\le(1-z)^N\le e^{-z/h^2},$$
as $B$ is stochastically below Beta$(1,N)$. For the gamma kernel, in the same way, $\int_IK_y(z)dy=1-\Pr(\Gamma>z)$, where $\Gamma$ has shape $V$ and scale $h^2$, and $\Pr(\Gamma>z)\le e^{-z/h^2}$. The second bound follows from $\sup_yK_y(z)\le C/s(z)$ (Stirling).

**Consequences.** Let $f\in H^1(I)$, for the gamma kernel with $\int xf'^2<\infty$.

* (E1) $\mathbb Eg(y)-f(y)=\int f'(z)\{\mathbf 1_{z>y}-F_y(z)\}dz$. The weight has integral at most $Cs(y)$ in $z$ and $Cs(z)$ in $y$. With $k(y,z)$ the weight, also $\int s(y)|k(y,z)|dy\le Cs(z)^2$. So by Cauchy and Schwarz $|\mathbb Eg-f|^2(y)\le Cs(y)\int|k(y,z)|f'(z)^2dz$, and integration over $y$ gives
$$
\|\mathbb Eg-f\|_2^2\le C\int f'^2s^2\le Ch^2\int f'^2(1+\sigma^2).
$$
* (E2) $(\mathbb Eg)'(y)=\int f'(z)\{-\partial_yF_y(z)\}dz$, and by (K4) the weight is nonnegative, with integral at most one in $y$ and at most one in $z$. So **the pilot's mean varies no more than $f$**, $\mathrm{TV}(\mathbb Eg)\le\mathrm{TV}(f)$. On a set $S$ the variation is at most $\int|f'|w_S$, $0\le w_S\le1$, $w_S\to0$ outside $\bar S$. Moreover $\|(\mathbb Eg)'\|_2\le\|f'\|_2$ and $(\mathbb Eg)'\to f'$ in $L^2$. (The map $f'\mapsto(\mathbb Eg)'$ is a contraction of $L^2$ by Schur's test, so it is enough to take $f'$ continuous with compact support. The weight has mass $1+O(h^2)$ in $z$, and mass at most $C\delta^{-1}s(y)$ at $|z-y|>\delta$, because the score $\partial_y\log K_y(Z_y)$ has standard deviation at most $C/s(y)$. So convergence is uniform on compact sets, and far out the $L^2$ norm is small by the bound with $w_S$.)
* (E3) $\mathbb E\|g-\mathbb Eg\|_{2,S}^2\le\frac Cn\int_S\int K_y^2f\le\frac C{nh}\Bigl\{\int_S\frac f\sigma+o(1)\Bigr\}$. On $I$ it is at most $C_f/(nh)$.
* (E4) *Bousquet.* The envelope is $\sup_z\|K_\cdot(z)\|_{L^2(S)}\le C/h$ by (K3), as $s\ge h^2$, and the variance is at most $C\sup f$ by Schur's test. For a deviation $t$ with $t^2=\frac{\eta}{nh}+D\frac{\log n}n$ the exponent is at least $c_{f,\eta}\min(D\log n,\sqrt{nh})$. So for every fixed interval $S$ and $\eta>0$, almost surely for large $n$,
$$\|g-\mathbb Eg\|_{2,S}^2\le\frac C{nh}\Bigl\{\int_S\frac f\sigma+\eta\Bigr\}+C_f\frac{\log n}n .$$
If $h\log n\to0$ the last term is absorbed by $\eta$.

So $\|g-f\|_2^2\le C_f(h^2+\frac1{nh})$ almost surely for large $n$: if $h\le1/\log n$ then $\frac{\log n}n\le\frac1{nh}$, and otherwise $\frac{\log n}n\le h^2$.

## 3. Proof of Theorem 1, $nh^3$ bounded or $f$ uniform

In (H) of LL cut the kernel at distance $h\log^2n$, because (K5) has only an exponential tail. Go through LL with $M=1/h$, $\varepsilon=(nh)^{-1/2}$, $t=F(x)/h$, $K_n=nh^3\to K$.

*Section 2 of LL* does not change: the local problem has the Gaussian kernel. *Theorem 15 is not needed.*

*Lemma 5 (energy).* $n\|g-f\|^2\le CM$ by (E1), (E3), (E4). The comparison histogram is the same.

*(3.4) on $V_0$.* By (K1), (K5) and (3.2) of LL, uniformly near $x\in G$: $|\mathbb Eg-f|\le h\,\tilde e(h)$, and $|(\mathbb Eg)'-f'(x)|+h|(\mathbb Eg)''|\le\tilde e(h)$. To see it write $f(z)=f(x)+f'(x)(z-x)+o(h)$ on windows. $\int\partial_yK_y=0$ and $\partial_y\mathbb EZ_y=1+O(h^2)$.

*Proposition 7 (local limit).* In the time $t$ the kernel at $x$ has standard deviation $f(x)\sigma(x)=:\beta$, which is continuous on $G$. The curvature is still $\gamma=\sqrt Kf'/f^2$. By (K5) with $j=0,1$ the pilot's noise differs from that of the kernel $\varphi_b$, $b=h\sigma(x)$, by a process whose supremum over a window has second moment $O(h)$ in the units of $\pi$, as one sees from its variance and that of its derivative in $y$. So $(Z^\circ,\pi^\circ)\Rightarrow(W,(\varphi_\beta*W)')$ in $C_{loc}$. Scaling by $\beta$,
$$
\mu=\gamma\beta^{3/2}=\sqrt K\,\frac{f'\sigma^{3/2}}{\sqrt f},\qquad s=\mu^2=\frac{K\sigma^3f'^2}f .
$$
The density of $X$ at zero scales with $\beta^{-1/2}$, and $dt/M=f\,dx$. So the integrand in LL, Corollary 9, is $f(f\sigma)^{-1/2}\Phi(s)=\sqrt{f/\sigma}\,\Phi(s)$.

*Lemma 6 (gaps).* The gain is local and the same. The far ends of a bin see the pilot through
$$
\zeta(l')-\zeta(l)=-\varepsilon\sum_ie(X_i)\ \text{ up to sign},\qquad e(z)=\int_l^{l'}K_y(z)dy-\mathbf 1_{l<z<l'} .
$$
Now $K$ is not a convolution. Put $k(z)=\int_IK_y(z)dy$ and $a_l(z)=\int_{y\in I,\,y<l}K_y(z)dy-k(z)\mathbf 1_{z<l}$. Then exactly
$$e=a_{l'}-a_l+(k-1)\mathbf 1_{(l,l')}.$$
$a_l$ is the *near part*: it is $-\int_{y>l}K_y(z)dy$ for $z<l$ and $\int_{y<l}K_y(z)dy$ for $z>l$, so $|a_l(z)|\le Ce^{-c|z-l|/s(l)}$. By Fubini and (K3) $|\int a_l\,dz|=|\int_{z<l}(1-k)dz|\le Ch^2$. The last term is the *deep part*. The loss of the remaining part is $h(\zeta(l')-\zeta(l))^2/|l'-l|$ with $|l'-l|\ge cRh$. If $(l,l')\not\subset V_0$, then $|l'-l|\ge c_G$.

* *Near parts, noise (revised).* At fixed $l$, $\varepsilon^2 n\int a_l^2f\le C_f s(l)/h$, bounded on the unit interval. Since $a_l$ is bounded and $\varepsilon\le1$, the centered scaled sum has bounded moments of each fixed order there. The previous oscillation argument used $\sqrt{h/s(y)}\le C$, which fails at the ends. Instead keep the sign of the integral. On $\Delta=[u,u+h]\cap I$, the two increments for $u\le l\le u+h$ have the forms
  $$
  A_l(z)=\int_u^l K_y(z)dy,\qquad B_l(z)=k(z)\mathbf 1_{u\le z<l}.
  $$
  Both increase from zero, are bounded by $C$ by (K3), and have final expectation $O_f(h)$ by row mass one and boundedness of $f,k$. For either family $D_l$ write $D_l(z)/C=\Pr(T<l\mid z)$ on this range, allowing leftover probability at infinity. Use independent auxiliary draws given the observations. By conditional Jensen the $p$-th moment of the supremum of the centered sum is bounded by that for $C$ times the corresponding centered indicator process. Symmetrize with independent random signs, order the finite $T_i$ in $\Delta$ and apply the maximal inequality for partial sums of signs. Conditionally on the draws the resulting bound is $C_p N_\Delta^{p/2}$, where $N_\Delta$ counts the draws in $\Delta$. This binomial count has mean $O_f(nh)$, so for $p\ge2$ its $p/2$ moment is $O_{p,f}((nh)^{p/2})$ since $nh\ge1$. Multiplication by $\varepsilon^p$ gives the required uniform bound, including windows touching the ends. On the half-line the same increment bound holds, and the fixed-end moment grows as in section 5.
* *Near parts, mean.* $\varepsilon n|\int a_lf|\le C_f\varepsilon n\{h^2+h^{3/2}\Omega(l)\}$. The second term is the bias term of LL. The first adds at most $Ch(\varepsilon nh^2)^2/|l'-l|=CK_nh/|l'-l|\le CK_n/R$ to the loss, so at most a constant that does not depend on $R$.
* *Deep part.* By (K3) $\int_l^{l'}|k-1|f\le C_f\{h^2|l'-l|+h^2\mathbf 1_{|l'-l|\ge c_G}\}$ up to $e^{-c_G/h^2}$. So the mean adds at most $C_GK_nh(1+|l'-l|)\to0$ on $[0,1]$. For the gamma kernel $\int|k-1|\le h^2$ and it adds at most $C_GK_nh$. The noise has variance at most $C_f\{h^3|l'-l|+h\mathbf 1_{|l'-l|\ge c_G}\}$ and terms of size at most $\varepsilon\sup|k-1|$. By Bernstein's inequality it adds at most $C_G(h^2+h\varepsilon^2)\log^2n\to0$, uniformly over $l,l'$, with summable failure.

If $f$ is uniform, $\mathbb Eg=1=f$, the means of the near and deep parts add up to zero, and only the noise is left.

*Section 6 of LL* does not contain the pilot.

*Lemma 11 (away from $G$).* In PT (1), (2) use $V_S\le\int_S|f'|+\mathrm{TV}_S(\mathbb Eg-f)\le3\int_{S}|f'|+o(1)$ by (E2), and (E3), (E4) for the noise. As in LL
$$
\limsup\sqrt{\tfrac hn}\,\sup m_R\le C_*\int_R\Bigl\{\sqrt{f/\sigma}+K^{1/6}(f|f'|)^{1/3}\Bigr\}dx .
$$
($\sum_S\sqrt{|S|\int_Sf/\sigma}\to\int_R\sqrt{f/\sigma}$ as the parts $S$ shrink, because $f/\sigma\in L^1$.) This holds up to the ends of $[0,1]$. **No strip needs separate treatment.**

*Lemma 12.* $\operatorname{Var}g'(y)\sim\frac{f(y)}{4\sqrt\pi\,n(h\sigma(y))^3}$ on $V_0$ by (K5), bounded below after division by $\lambda_n^2=(nh^3)^{-1}$. The mean of $g'$ on a cell is $c_J+o(1)$, and exactly zero for uniform $f$. The rest is the same.

*Sections 7, 8* do not change. $\blacksquare$

## 4. $nh^3\to\infty$, $f$ not uniform

As in the proof of OR, Theorem 3. The good blocks need conditions (P) and (D) of A on compact intervals $V_0$ in the interior only. 

*Bias.* $r_n=|(\mathbb Eg)'-f'|$ is deterministic and tends to zero in $L^2(V_0)$ by (E2). *Noise.* Let $\nu=g'-(\mathbb Eg)'$ and $V_0$ be slightly enlarged. By (K5) with $j=1,2$, $\mathbb E\nu(y)^2+h^2\mathbb E\nu'(y)^2\le C_G/(nh^3)$ on $V_0$. So $\mathbb E\int_{V_0}\sup_{|y'-y|\le h}\nu(y')^2dy\le C_G/(nh^3)\to0$, and $h\ge n^{-1/3}$ for large $n$. One observation changes $\int_{V_0}\min(1,\sup_{|y'-y|\le n^{-1/3}}|\nu(y')|)dy$ by at most $C_G/(nh)$, so McDiarmid's inequality gives $\exp(-c_Gt^2nh^2)$. For $\|\nu\|_{L^2(V_0)}$ Bousquet's inequality has variance at most $C_Gh^{-2}$ and envelope at most $C_Gh^{-3/2}$, so deviations by a fixed $t$ have probability at most $\exp\{-c_{G,t}\min(nh^2,nh^{3/2})\}$. All this is summable, as in A, section 8. This is (P) and (D) on $V_0$, almost surely. A, Lemma 1, needs $\|g-f\|_{L^2(I)}\to0$ almost surely, which is (E1), (E4). A, Lemma 8(a), is not used.

Outside $V_0$ use PT (1), (2) as in Lemma 11 above. The term $\frac{\log n}n$ in (E4) adds at most $C\sqrt{n\log n}=o(n^{2/3})$ bins. Divided by $n^{2/3}$ the noise term is $(nh^3)^{-1/6}\int\sqrt{f/\sigma}\to0$, so only $C_*\int_{[0,1]\setminus V_0}(f|f'|)^{1/3}$ is left, and $V_0\uparrow(0,1)$.
General sequences: subsequences, as in LL. This proves Theorem 1. $\blacksquare$

(Condition (P) on all of $[0,1]$ would need $nh^4\to\infty$, because the kernel has width $h^2$ at the ends. That is why the ends are treated by counting.)

*Theorem 3.* $\mathbb Eg-f=f'(y)(\mathbb EZ_y-y)+O(\mathbb E(Z_y-y)^2)=O(h^2)$ uniformly, by (K1). So $\mathbb E\|g-f\|_2^2\le C(h^4+\frac1{nh})=o(n^{-2/3})$, and $\sqrt{L(H)}\le\sqrt{L_*}+2\|g-f\|_2+\sqrt{\tau_n}$ gives the risk. Count and contents are Theorem 1. $\blacksquare$

## 5. The half-line

*(b) and the local part of (a)* are section 3 with $\sigma=\sqrt y$. Energy: (E1) uses $\int xf'^2<\infty$, and the comparison histogram is that of LL, section 9. Far ends $l$ in Lemma 6: the noise of the near part, with supremum over an interval of length $h$, has $p$-th moment at most $C_p(1+l)^{p/4}$, against the length $|l-l'|\ge cl$. For $l\in[2^k,2^{k+1})$ there are at most $2^k/h+1$ such intervals. So the part exceeds $\eta$ in the loss somewhere there with probability at most $C_{p,\eta}h^{p/2-1}2^{k(1-p/4)}$. Sum over $k$ and take $p$ large: this is summable in $n$, since $h\le Cn^{-1/3}$. The bias part adds at most $CK\,l^{3/2}\int_{\rm near\ l}f'^2/l\le CK\int xf'^2$. So
$$
\liminf\sqrt{h/n}\,\inf m\ge\int_G\sqrt{f/\sigma}\,\Phi(s)
$$
for all $G$, which gives (b), since $\inf\Phi>0$.

*Tail for (a).* Let $\int\sqrt f\,x^{-1/4}<\infty$ with a monotone tail. Then $x^{3/4}\sqrt{f(x)}\to0$, so $f=o(x^{-3/2})$ and $P(X>B)=o(B^{-1/2})$. Also $\int_r^{2r}(f|f'|)^{1/3}\le(rf(r))^{2/3}\le Cr^{-1/3}$ by Hölder, so $\int(f|f'|)^{1/3}<\infty$ and the integral in (1.1) is finite. Go through OR, Proposition 6, on shells $S=[r,2r)$, $R\le r\le B:=\min(nh,n^{2/3})$, with the local bandwidth $b_r=h\sqrt r$. $b_r/r\le h$ for $r\ge1$, so the kernel does not leave the enlarged shell, up to $e^{-cr/h^2}$. $Q=C_f\max\{rf(r/2),\,re^{-cr/h^2},\,n^{-7/8}\}$. $V_S\le CQ/r$ by (E2). (3.1) of OR holds with $b_r$ in place of $b$, with its second term $C_DQ\log n/(nr)$: the envelope is $Cb_r^{-1/2}$ and the variance at most $CQ/r$. So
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

Uniform density, exact-knot solver of OR, section 6, same samples for both pilots. (1.1) predicts that the beta kernel gives $\int_0^1(x(1-x))^{-1/4}dx=1.694$ times as many bins as the reflected Gaussian with $b=h$. With the exact standard deviation of the kernel in place of $h\sigma$, which is a heuristic for finite $h$, it is $1.66$ at $h=0.1$ and $1.68$ at $h=0.05$.

| $n$, $h$ (samples) | reflected, $m/\sqrt{n/h}$ | beta | ratio (s.e.) |
|---|---:|---:|---:|
| $10^3$, 0.1 (40) | 0.92 | 1.51 | 1.64 (0.06) |
| $4\cdot10^3$, 0.1 (24) | 0.92 | 1.40 | 1.53 (0.09) |
| $4\cdot10^3$, 0.05 (24) | 0.84 | 1.49 | 1.77 (0.06) |
| $1.6\cdot10^4$, 0.05 (6) | 0.82 | 1.38 | 1.68 (0.06) |

This checks the weight $\sigma^{-1/2}$ for one density. The argument of $\Phi$, the gamma kernel and the risk were not simulated. Code: [sim/limitlaw](../sim/limitlaw).

## 7. Remarks

1. *Other kernels of this kind.* The local part uses only (K5), so at interior points the density of bins is $\sqrt{n/h}\sqrt{f/\sigma}\,\Phi(nh^3\sigma^3f'^2/f)$ for every such family with local standard deviation $h\sigma$. For the whole count one also needs (K1) to (K4) with $s=h\sigma+h^2$, $\partial_y\mathbb EZ_y=1+O(h^2)$ with $\partial_y\mathbb EZ_y\le1$, $\int f/\sigma<\infty$ and $\int\sigma^2f'^2<\infty$. On an unbounded interval I expect the condition $\int\sqrt{f/\sigma}<\infty$. It is proved here for $\sigma=\sqrt x$ only.
2. *Heuristic: $\sigma(x)=x$*, for example a lognormal kernel on $(0,\infty)$. This is a Gaussian kernel for $\log X$. The condition would be $\int\sqrt{f/x}\,dx<\infty$, which holds for every power tail. Near $0$ this needs $\int_0f/x<\infty$, for example $f(0)=0$ with $f\in H^1$, since otherwise the energy of the pilot is not $O(1/(nh))$.
3. A wider kernel in the tail leaves fewer noise bins but has more bias. The proof then needs $\int\sigma^2f'^2<\infty$. I do not know if this is necessary.
