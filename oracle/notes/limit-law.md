# One formula for the bin count at every bandwidth

**Status.** Written proof, read by two independent referees (reports [C](../reviews/limit-law-referee-C.md), [D](../reviews/limit-law-referee-D.md)): no error that changes a statement. Their three gaps and all minor points are repaired here. The repairs had a second reading by a third referee ([F](../reviews/limit-law-referee-F.md)), whose wording changes are made here. Section 10 was read by a fourth ([E](../reviews/limit-law-referee-E.md)). Its repairs, Theorem 2(c), section 9(c) and Corollary 13 were read by a fifth ([G](../reviews/limit-law-referee-G.md)): no wrong statement of a theorem. The replacement texts of G are used here. 
In sections 1 and 3 to 9, and in Theorem 14, $K$ is the limit of $nb^3$. In section 2 and Theorem 15, in $(K,u)$, $s_K$, $K_a$, "in $K$", "on $K$" and "off $K$" it is a set of knots. $K_y$ in section 10 is a kernel.
A = [attainment.md](attainment.md), L = [limit-theorem.md](limit-theorem.md), MC = [mean-constant.md](mean-constant.md), OR = [one-rule.md](one-rule.md), PT = [pilot-tail-upper.md](pilot-tail-upper.md), TS = [tube-scaling.md](tube-scaling.md).

$g_b$ is the Gaussian kernel estimate from the sample, reflected at both ends on $[0,1]$. A *fit* is a histogram on a partition of the interval in question ($[0,1]$, $[0,\infty)$, $\mathbb R$), with empirical bin masses, arbitrary real knots, and $\int(H-g_b)^2$ over that interval within $\tau_n$ of its infimum. $m$ counts occupied bins. "Uniformly" means over all fits.

## 1. Statements

**Main theorem (all three kinds of interval).** Let $I$ be $[0,1]$, $[0,\infty)$ or $\mathbb R$, and $f\in H^1(I)$ a density, eventually monotone at each infinite end. Let $g_b$ be the Gaussian kernel estimate, reflected at the finite ends of $I$, with deterministic $b\to0$, $b\ge n^{-1+\delta}$ for some $\delta>0$ (and $b\le n^{-\delta}$ if $f$ is uniform).

1. If $\int_I\sqrt f<\infty$, which always holds on $[0,1]$, then
$$
m\ \sim\ \sqrt{\frac nb}\int_I\sqrt f\;\Phi\Bigl(\frac{nb^3f'^2}{f}\Bigr)dx
$$
in probability, uniformly over the fits, and the contents converge to Borel(1) in total variation. Both hold almost surely if $nb^3$ is bounded, if $nb^3\to\infty$, or if $f$ is uniform.
2. If $\int_I\sqrt f=\infty$ and $nb^3$ is bounded, then $m\sqrt{b/n}\to\infty$ almost surely. This needs no monotone tails.

$\Phi:[0,\infty)\to(0,\infty)$ is one continuous function, $\Phi(s)\sim\kappa s^{1/6}$. So if $\int_I\sqrt f<\infty$, $nb^3\to\infty$ and $f$ is not uniform, $m\sim\kappa n^{2/3}\int_I(f|f'|)^{1/3}$, the oracle's count. Tolerance as in Theorem 1.

It collects Theorem 1, Theorem 2 with Corollary 13, and for $[0,\infty)$ Theorem 14 and section 11.

**Theorem 1 (compact).** There is a continuous function $\Phi:[0,\infty)\to(0,\infty)$, belonging to the Gaussian kernel and independent of $f$ and $b$, with
$$
\Phi(s)\sim\kappa\,s^{1/6}\quad(s\to\infty),
$$
$\kappa$ the constant of the oracle count (MC, Theorem 1), such that for **every** density $f\in H^1[0,1]$ and every deterministic bandwidth with $b\to0$, $b\ge n^{-1+\delta}$ for some $\delta>0$ (and $b\le n^{-\delta}$ if $f$ is uniform)
$$
\boxed{\ m\ \sim\ \sqrt{\frac nb}\int_0^1\sqrt f\;\Phi\Bigl(\frac{nb^3f'^2}{f}\Bigr)dx\ } \tag{1.1}
$$
in probability, uniformly. The bin contents converge to Borel(1), $p_k=e^{-k}k^{k-1}/k!$, in total variation. Both hold almost surely if $nb^3$ is bounded, or if $nb^3\to\infty$, or if $f$ is uniform.
Tolerance: $\tau_n=o(n^{-7/3})$. For the uniform density $\tau_n=o(\min\{n^{-7/3},(nb)^{-7/2}\})$.

The integrand is $0$ where $f=0$. Three regimes:

| $nb^3$ | $m$ |
|---|---|
| $\to0$ | $\Phi(0)\sqrt{n/b}\,\int\sqrt f$ |
| $\to K$ | $n^{2/3}J_K(f)$, $\ J_K(f)=K^{-1/6}\int\sqrt f\;\Phi(Kf'^2/f)\,dx$ |
| $\to\infty$ | $n^{2/3}\kappa\int(f\lvert f'\rvert)^{1/3}$, the oracle's count ($f$ not uniform) |

For the uniform density $m\sim\Phi(0)\sqrt{n/b}$ in all of them.

**Theorem 2 (line).** Let $f\in H^1(\mathbb R)$ be a density, $b\to0$ and $\tau_n=o(n^{-7/3})$. In (a) and (b) let $nb^3\to K\in(0,\infty]$, with $J_\infty(f)=\kappa\int(f|f'|)^{1/3}$.

* (a) $\liminf_nn^{-2/3}\inf m\ge J_K(f)$ almost surely, for every $f$, with $J_K(f)=\infty$ allowed.
* (b) Let $K<\infty$ and let the tails be eventually monotone. Then $m/n^{2/3}\to J_K(f)$ almost surely, uniformly. **$J_K(f)<\infty$ if and only if $\int\sqrt f<\infty$**, and then the contents are Borel.

* (c) Let $n^{-1+\delta}\le b=o(n^{-1/3})$ for some $\delta>0$ (the case $K=0$). Then $\liminf\sqrt{b/n}\,\inf m\ge\Phi(0)\int\sqrt f$ almost surely, for every $f$. With eventually monotone tails $m\sqrt{b/n}\to\Phi(0)\int\sqrt f\in(0,\infty]$ almost surely, uniformly, and the contents are Borel if the limit is finite.

**Other kernels, other boundary corrections, any closed interval:** Theorems 14 and 15 in section 10, for bounded $nb^3$, and for the uniform density. There the form of the law, $\kappa$, the criterion $\int\sqrt f<\infty$ and the contents stay the same. Only $\Phi$ depends on the kernel, and it does not depend on the correction.

So $\int\sqrt f$ enters because $\Phi(0)>0$: where the target is flat the pilot's noise makes bins at the rate $\sqrt f$. For $K=\infty$, (a) is A, Theorem 4(a), and (b) with $\int\sqrt f<\infty$ is OR, Theorem 3.

**What $\Phi$ is.** Let $W$ be two-sided Brownian motion, $\varphi$ the standard normal density, $\mu=\sqrt s$. Fit a curve $u$ to $W$ by bins on which $u''=-\mu$, so that $u=W$ at the knots and $\int(u'-(\varphi*W)')^2$ is locally minimal. The optimal curve $u$ on $\mathbb R$ is unique (Theorem 3) and $\Phi(s)$ is the density of the stationary variable $W(0)-u(0)$ at zero, in the sense of a limit of mollified densities. **The noise that is fitted and the target $\varphi*W$ come from the same path.** As $s\to\infty$ the target becomes a straight slope and the oracle problem of MC returns. In simulation $\kappa\approx0.52$ (MC). No proof uses the value.

**Plan.** Section 2: uniqueness, the new step. Section 3: units, energy, gaps between knots. Section 4: the limit at a typical point. Section 5: properties of $\Phi$. Section 6: tube counts. Section 7: the count. Section 8: contents. Section 9: the line. Section 10: other kernels and corrections.

## 2. The Brownian problem has one solution

Fix $\mu\in\mathbb R$. Put $\overline W=\varphi*W$, $Y=W+\mu t^2/2$, $\theta=\overline W+\mu t^2/2$ and $\zeta=W-\overline W=Y-\theta$. Constants in $W$ play no role. For a finite partition $P$ of $[p,q]$ let $\Pi_PY'$ be the step function $\Delta Y/h$ on the bins and
$$
V(P)=\int_p^q(\Pi_PY'-\theta')^2dt=\sum_B\Bigl\{\frac{(\Delta_B\zeta)^2}{h}+\int_B(\theta'-\bar\theta'_B)^2\Bigr\}. \tag{2.1}
$$

**Definition.** A *ground state* is a pair $(K,u)$, $K\subset\mathbb R$ closed and unbounded in both directions, $u\in H^1_{loc}$, $u=W$ on $K$, $u''=-\mu$ off $K$, with
$\int_p^q(u'-\overline W')^2\le V(P)$ for all $p<q$ in $K$ and all finite partitions $P$ of $[p,q]$.

*Facts.* Almost surely $W$ agrees with no absolutely continuous function on a set of positive measure (L, Proposition 5, step 4), so $K$ is null. Then $u'=s_K-\mu t$ a.e., where $s_K=\Delta Y/h$ on each gap of $K$, and $\int_p^q(u'-\overline W')^2=\int_p^q(s_K-\theta')^2=:V(K)$.
If $K'\ni p,q$ is any closed null set on which $W$ agrees with an $H^1$ function $v$, take finite $K_j\uparrow$ dense in $K'\cap[p,q]$. The $s_{K_j}$ are $L^2$ projections of $(v+\mu t^2/2)'$ on increasing spaces, so $s_{K_j}\to s_{K'}$ in $L^2$ and $V(K_j)\to V(K')$. So a ground state is also no worse than $K'$.

**Theorem 3.** For every $\mu$ and almost every $W$ there is at most one ground state curve $u$.

$(-W,-u)$ solves the problem for $-\mu$, so let $\mu\ge0$.

### 2.1 Common knots

**Lemma 4.** There are $\eta>0$, a short interval $S\subset(0,\eta)$ and a function $\psi$, all depending on $\mu$ only, such that for almost every $W$ there are infinitely many integers $i$ in each direction for which every ground state contains the point $t_i^*=\arg\min_{t\in i+S}\{W(t)-\psi(t-i)\}$.

*Idea.* The proof of MC, Lemma 5, uses quiet stretches on which the slope of the target alone forces knots. Here the target has no slope of its own if $\mu=0$. So look at stretches where $W$ happens to follow a parabola. There $\varphi*W$ follows the same parabola, up to a constant. The target gets a slope, and the noise $\zeta$ stays small.

*Proof.* Let $\Lambda=1+\mu$. Constants: $y_0=10^{-5}$, $L_0$ large and $M_0=\sqrt{L_0}$ as in MC, then $\rho,\delta,\gamma_0,\gamma_1$ small, then $\eta$ small, then $L$ large, last $\gamma'$ small. $B$ is absolute.
$\psi(0)=0$, $\psi'(t)=t$ on $[-L,L]$, $\psi'$ returns linearly to zero on $L\le|t|\le2L$ and vanishes beyond. $S=[(\frac12-\rho)\eta,(\frac12+\rho)\eta]$. Take $i=0$, $D=W-\psi$, $D(0)=0$. The event $\mathcal A$ requires

* *Quiet:* $|D|\le\gamma'$ on $[-3L,3L]\setminus[0,\eta]$.
* *Spike:* with $z(r)=D(\eta r)/(\Lambda\eta^2)$ on $[0,1]$: $-\gamma_0/4\le z\le2M_0$, $\ z\ge M_0+1$ on $[\rho,1-\rho]\setminus S/\eta$, and with $r^*$ the minimum point on $S/\eta$, $1.1y_0\le z(r^*)\le1.9y_0$ and $z(r)\ge z(r^*)+\frac4{y_0}|r-r^*|$ on $S/\eta$.
* *Guards:* the oscillation of $D$ on $\pm[3L+j,3L+j+1]$ is at most $B(1+\log(1+j))$ for all $j\ge0$.

*$\Pr(\mathcal A)>0$.* $\psi'\in L^2$, so by Cameron and Martin $D$ may be replaced by Brownian motion. The guards are independent of the rest and have probability at least $\frac12$ for large $B$. The rest has positive probability as in MC, Lemma 5. $\mathcal A$ is an event of the increments, so its shifts occur infinitely often in both directions.

*The problem on $\mathcal A$.* $|\psi-\varphi*\psi|\le\frac12$ everywhere, and it is $-\frac12$ up to $Ce^{-cL^2}$, with derivatives, on $[-\frac L2,\frac L2]$. The part of $D$ on $[0,\eta]$ is at most $2M_0\Lambda\eta^2$ and adds at most $CM_0\Lambda\eta^3$ to $\varphi*D$ and its first two derivatives. The rest adds at most $C\gamma'+CBe^{-cL^2}$ there. So for $L$ large and $\gamma'$ small, given the earlier constants:

1. $(1-\gamma_1)\Lambda\le\theta''\le(1+\gamma_1)\Lambda$ on $[-\frac L2,\frac L2]$.
2. $\tilde z(r)=(\zeta(\eta r)-\zeta(0))/(\Lambda\eta^2)$ satisfies $|\tilde z|\le\gamma_0$ for $r\notin[0,1]$, $|\eta r|\le\frac L2$, and $\tilde z-z$ is at most $\gamma_0/4$ with Lipschitz constant at most $\gamma_0$ on $[0,1]$. (The relative size of the correction is $CM_0\eta$.) So $\tilde z$ is at least $M_0$ on the walls, at most $2M_0+1$, between $y_0$ and $2y_0$ at $r^*$, and has the cone with slope $3/y_0$.
3. $|\zeta(t)-\zeta(0)|\le C_B(1+\log(2+|t|))$ for all $|t|\ge\frac L2$.

By (2.1), for bins inside $[-\frac L2,\frac L2]$, in units $t=\eta r$,
$$
V=\Lambda^2\eta^3\sum\Bigl\{\frac{(\Delta\tilde z)^2}{h}+\beta_B\Bigr\},\qquad(1-\gamma_1)^2\frac{h^3}{12}\le\beta_B\le(1+\gamma_1)^2\frac{h^3}{12}. \tag{2.2}
$$
This is the problem of MC, Lemma 5, with an error $\gamma_1$ in the bias.

*Each buffer $[-4L_0,0]$, $[1,1+4L_0]$ (in $r$) contains a knot.* Suppose a gap $(l,r')$ of a ground state covers the first one. Compare with the partition of $[l,r']$ at $-3L_0,-2L_0,-L_0$. The bias falls by at least the gain on $[-3L_0,-L_0]$, which is at least $(1-\gamma_1)^2(2L_0)^3/16\ge0.4L_0^3$ (if $\gamma_1\le\frac1{10}$) in units of $\Lambda^2\eta^3$. The new noise terms are:

* the two middle bins: at most $8\gamma_0^2/L_0$,
* at most two end parts. If the far end is in $|t|\le\frac L2$, the part has length at least $L_0$, and $|\Delta\tilde z|\le2M_0+2$, so at most $(2\sqrt{L_0}+2)^2/L_0\le16$,
* If the far end $t$ of an end part has $|t|>\frac L2$: at most $C_B\log^2(2+|t|)/|t|\le C_B\log^2L/L$ in the original units, below $\Lambda^2\eta^3$ for $L$ large.

The sum is below $0.4L_0^3$ for $L_0\ge5$. Contradiction. The other buffer is the same.

*The common knot.* So a ground state has knots $p$ and $q$ in the two buffers. Steps 1 to 4 of MC, Lemma 5, use only the costs between $p$ and $q$. They apply to (2.2): the error $\gamma_1$ is part of $\kappa'$ there, all margins are strict, and in step 4 the derivative of $\beta$ in the end point is $(\theta'(c)-\bar\theta')^2/(\Lambda\eta)^2\le(1+\gamma_1)^2h^2/4$ in these units, as before. So $\eta r^*=t_0^*\in K$. $\square$

$t_i^*$ depends on the increments of $W$ in $i+S$ only.

### 2.2 The slopes agree

*Proof of Theorem 3.* Let $(K_1,u_1)$, $(K_2,u_2)$ be ground states of the same $W$ and let $i<j$ be such that both contain $p=t_i^*$ and $q=t_j^*$. Let $e$ be an interval with rational ends **to the right of $j+S$**, so $e\cap[p,q]=\emptyset$. Put $E(t)=\int_0^t\mathbf 1_e$ and
$$
W=W^\perp+\chi E,\qquad \chi=\frac1{|e|}\int_edW .
$$
$\chi$ is Gaussian and independent of $W^\perp$. On $[p,q]$ and near $i+S$, $j+S$ the path changes with $\chi$ by a constant only. So $p,q$ are functions of $W^\perp$. **The path between $p$ and $q$ does not see $\chi$, but the target does:** $\theta'=\theta'^\perp+\chi\,\varphi*\mathbf 1_e$. For a partition $P$ of $[p,q]$
$$
V_\chi(P)=\bigl\|\Pi_PY'-\theta'^\perp-\chi\,\varphi*\mathbf 1_e\bigr\|^2_{L^2(p,q)}
$$
is a quadratic polynomial in $\chi$ whose leading coefficient $\|\varphi*\mathbf 1_e\|^2_{L^2(p,q)}=:c_e$ does not depend on $P$. So $\Gamma(\chi)=\inf_PV_\chi(P)$ is $c_e\chi^2$ plus an infimum of affine functions. It is finite, hence differentiable off a countable set that depends on $W^\perp$ only, and almost surely at the actual $\chi$, which is independent of $W^\perp$ and has a density. ($V_\chi(P)$ is continuous in the inner points of $P$. So these may be taken rational and $\Gamma$ is measurable.) This is one null set for all $e$ and $i<j$.

Each $K_a$ gives a polynomial $V_\chi(K_a)$, which is at least $\Gamma$ everywhere by the approximation above and equals $\Gamma$ at the actual $\chi$. So its derivative there is $\Gamma'(\chi)$:
$$
-2\int_p^q(s_{K_a}-\theta')\,\varphi*\mathbf 1_e\,dt=\Gamma'(\chi),\qquad a=1,2 .
$$
Subtract. With $d=(s_{K_1}-s_{K_2})\mathbf 1_{[p,q]}\in L^2$
$$
\int_e\varphi*d\,dt=0. \tag{2.3}
$$
This holds almost surely for all rational $e$ to the right of $j+S$ and all $i<j$ at once. So $\varphi*d$ vanishes on a half-line. **It is an entire function, since $d$ is integrable with compact support, so it vanishes identically. As $\hat\varphi$ has no zeros, $d=0$.**

Hence $s_{K_1}=s_{K_2}$ a.e. on $[p,q]$, so $u_1'=u_2'$ there, and $u_1(p)=W(p)=u_2(p)$. So $u_1=u_2$ on $[p,q]$. Let $i\to-\infty$, $j\to\infty$. $\square$

*Remarks.* 1. The fitted heights are unique, the knot set need not be: a point where the heights on both sides agree may be added. Only $u$ is used below. 2. The kernel enters through analyticity and $\hat\varphi\ne0$. 3. The proof fails for a target that does not see the fitted noise. MC treats that case by moving $e$ inside $[p,q]$.

## 3. Units, energy, gaps

**Convention.** By subsequences it is enough to treat $K_n:=nb^3\to K\in[0,\infty)$ with $f$ arbitrary, or $f$ uniform and $n^{-1+\delta}\le b\le n^{-\delta}$ (where only $K_nf'^2=0$ matters, and I put $K=0$). The case $nb^3\to\infty$, $f$ not uniform, is A, main theorem: by dominated convergence, since $\Phi(s)\le C(1+s^{1/6})$, (1.1) is then $\kappa I(f)n^{2/3}$. See section 7 for "almost surely".

*Units.* $M=1/b$, $\varepsilon=(nb)^{-1/2}$. So $M,\varepsilon^{-1}\ge n^{\delta'}$ and $M/\varepsilon=\sqrt{n/b}$. Time is $t=F(x)/b\in[0,M]$, so the sample is a process $N$ of rate $\varepsilon^{-2}$, and
$$
Z=\varepsilon(N-\varepsilon^{-2}t),\quad u=\varepsilon(nA-\varepsilon^{-2}t),\quad X=Z-u,\quad A(x)=\int_{-\infty}^xH,\qquad u'=\frac{H-f}{\varepsilon f},\quad\pi:=\frac{g-f}{\varepsilon f},
$$
$$
n\int(H-g)^2dx=\int f\,(u'-\pi)^2dt. \tag{3.1}
$$
$C$ may depend on $f$, $\delta$ and, if $f$ is not uniform, on $\sup K_n$. "Almost surely" statements come from Borel–Cantelli. In the Poisson model failure probabilities are $O(n^{-D})$ for every $D$, and conditioning on $N=n$ costs $C\sqrt n$.

With $nb^3$ bounded take $\delta<\frac13$, without loss.

*(H) Averages of local functions.* Let $\mathcal F(x)\in[0,1]$ depend on the sample within $Rb$ of $x$, $R\le n^{\delta/4}$. Then $\int\mathcal F(x)f(x)dx$ is within $\eta$ of its mean except with probability $\exp(-c\eta^2M/R)$, by Hoeffding for $O(R)$ classes of independent pieces. The same holds for the fraction of cells with a local property. For $O(\log n)$ functions at once with $R\le n^{\delta/4}$ one may take $\eta=n^{-\delta/16}$. The kernel is cut at distance $b\log n$, with error $O(n^{-D})$.

**Lemma 5 (energy).** Almost surely, for large $n$, $n\|g-f\|_2^2\le CM$ and $n\|H-g\|_2^2\le CM$ for all fits.

*Proof.* $n\|\mathbb Eg-f\|^2\le Cnb^2\|f'\|^2=CK_nM\|f'\|_2^2$. (It is $0$ for the uniform density.) The noise has mean square at most $C/(nb)$, so $n\|g-\mathbb Eg\|^2$ has mean at most $CM$. In Bousquet's inequality for $\|g-\mathbb Eg\|_2$ the envelope is $Cb^{-1/2}$ and the variance at most $C$ (Young). At a deviation $t=(nb)^{-1/2}$ the exponent is at least $c\min(nt^2,n\sqrt b\,t)=c\min(M,\sqrt n)$.
Compare with the histogram on $\lceil M\rceil$ equal cells $J$ of $[0,1]$. Its bias times $n$ is at most $CK_nM\|f'\|^2$. Its noise is $\sum_J(N(J)-nP(J))^2/(n|J|)$, independent terms with all moments bounded, as $nb\ge1$ and $f$ is bounded. So by Rosenthal it is at most $CM$. Finally $n\tau_n\to0$. $\square$

No local comparison is needed here. In A the pilot had to be compared between knots, because there the energy of its error is not $O(M)$.

**The good set.** Let $G\subset(0,1)$ be compact, $f_0\le f\le1/f_0$ and $|f'|\le1/f_0$ on $G$, and
$$
e(h)^2=\sup_{x\in G}\sup_{0<h'\le h}\frac1{h'}\int_{|y-x|\le h'}|f'(y)-f'(x)|^2dy\longrightarrow0\quad(h\to0). \tag{3.2}
$$
By Lebesgue's and Egorov's theorems there are such $G$ for which $\int_{[0,1]\setminus G}\{\sqrt f+(f|f'|)^{1/3}\}$ is as small as we like. $V_h$ is the closed $2h$-neighbourhood of $G$, a finite union of intervals. Take $h\le h_1$, where $V_0:=V_{h_1}\subset(0,1)$ and $f_0/2\le f\le2/f_0$ on $V_0$. By (3.2) $f'$ is continuous on $G$. Then $|V_h\setminus G|\to0$ as $h\to0$. By Lemma 5 there is $\Lambda=\Lambda_G$ with
$$
\int_{t(V_0)}(u')^2dt\le\Lambda M\quad\text{for all fits, almost surely for large }n. \tag{3.3}
$$
For a uniform density take $G=[2h_1,1-2h_1]$.

*Consequences of (3.2)*, uniformly for $x\in G$ and $|y-x|\le Rb$, $R$ fixed:
$$
|f(y)-f(x)-f'(x)(y-x)|\le C e(Rb)|y-x|,\qquad|k_b*f-f|(y)\le Cb\,\tilde e(b),\qquad|k_b*f'-f'(x)|(y)+b|(k_b*f')'(y)|\le\tilde e(b), \tag{3.4}
$$
with $\tilde e(b)\to0$ ($R$ fixed). For the second write $f(y+z)+f(y-z)-2f(y)=\int_0^z\{f'(y+v)-f'(y-v)\}dv$ and subtract $f'(x)$ from both terms. Shifts beyond a fixed distance cost $e^{-c/b^2}$.

**Lemma 6 (gaps between knots).** Let $x_0$ have the law $P(\cdot|G)$ and $t_0=t(x_0)$, for a fixed sample path. There is $\pi_G(R)\to0$ $(R\to\infty)$ such that almost surely
$$
\limsup_n\sup_{\rm fits}\Pr\nolimits_{x_0}\{\text{no knot in }[t_0+R,t_0+2R]\text{ or none in }[t_0-2R,t_0-R]\}\le\pi_G(R).
$$
*Proof.* For a new bin $J$ cut out of a bin of height $H_0$, with $\omega_J=P_n(J)-\int_Jg$, the loss changes by exactly
$$
\frac{\omega_J^2}{|J|}-|J|(\bar g_J-H_0)^2. \tag{3.5}
$$
Suppose a bin $[l,r)$ covers $Q=[t_0+R,t_0+2R]$. Cut out the middle third $Q'$ of $Q$ as bins $J$ of equal $t$-length close to $h_0$, a large constant chosen below. By (3.5) and (3.4), $n$ times the change is at most $f(x_0)(-(1-\epsilon)\mathcal G+\epsilon\mathcal N+o(1))$, $\mathcal N=\sum_J(\Delta_J\zeta^\circ)^2/h_0$, for every $\epsilon>0$ (use $(x+o)^2\ge(1-\epsilon)x^2-o^2/\epsilon$, as $H_0$ is arbitrary), plus the noise terms $n\omega^2/|\cdot|$ of the two remaining parts, where
$$
\mathcal G=\inf_{c,a}\sum_Jh_0\Bigl(\frac1{h_0}\int_J\pi^\circ-c-a\,t_J\Bigr)^2-\sum_J\frac{(\Delta_J\zeta^\circ)^2}{h_0},
$$
$t_J$ is the midpoint, $\pi^\circ=(g-k_b*f)/(\varepsilon f)$ and $\zeta^\circ=\varepsilon(N-n\!\int\!g)+\varepsilon n\int(k_b*f-f)$ are the noise parts. The free slope $a$ absorbs the slope of $f$.

*$\mathcal G$ is large.* For fixed $R$ the pair $(\pi^\circ,\zeta^\circ)$ near $t_0$ has the Brownian limit $((\varphi_\beta*W)',W-\varphi_\beta*W)$, $\beta=f(x_0)$, $\varphi_\beta$ the $N(0,\beta^2)$ density (step 1 of Proposition 7). There $\mathbb E(\Delta_J\varphi_\beta*W)^2=h_0-O(\beta)$ and $\mathbb E(\Delta_J\zeta)^2=O(\beta)$. **Following the pilot by long bins gains one unit per bin.**
The infimum over $c$ and $a$ removes $O(1)$ in mean, because $h_0^{-1/2}(\Delta_J\varphi_\beta*W)_J$ is a stationary sequence with spectral density bounded by a constant. For $h_0$ large the ergodic theorem gives $\mathcal G\ge R/(10h_0)$ with probability tending to one as $R\to\infty$, uniformly in $\beta\in[f_0,1/f_0]$, by scaling. In the same way $\mathcal N\le R/h_0$ with probability tending to one. Take $\epsilon\le\frac1{20}$.

*The remaining parts.* Let $l'$ be the left end of $Q'$. The left part has length at least $cRb$ in $x$, and $n\omega^2/|\cdot|=b\,(\zeta(l')-\zeta(l))^2/|l'-l|$, $\zeta=\zeta^\circ-\varepsilon n\int(k_b*f-f)$.

* *Noise.* $\zeta^\circ$ is a difference of values of $Z$ averaged at distance $b$, so its supremum over an interval of length $b$ has all moments bounded, uniformly in place. If $l$ is at distance in $[2^kRb,2^{k+1}Rb)$, or less than $Rb$ for $k=0$, the noise part exceeds $\epsilon R$ with probability at most $C_p2^kR\,(\epsilon2^kR^2)^{-p/2}$. The sum over $k$ tends to zero as $R\to\infty$. By (H) this holds for the frequency in $x_0$, for $2^kR\le n^{\delta/8}$. For larger $k$ it does not happen anywhere, with summable failure.
* *Bias.* $\varepsilon n|\int_{-\infty}^l(k_b*f-f)|\le\varepsilon n\int\varphi_b(v)|v|\int_{|w|\le|v|}|f'(l+w)|dw\,dv\le\varepsilon nb^{3/2}\,\Omega(l)$, where $\Omega(l)^2\le C\int\varphi(v)(1+v^4)\int_{|w|\le b|v|}f'(l+w)^2dw\,dv$. As $\varepsilon^2n^2b^3=K_n/b$, the bias part is at most $CK_n\bigl(\Omega(l)^2+\Omega(l')^2\bigr)/|l'-l|$. If $|l-x_0|\le h_1$ then $\Omega(l)^2\le C_G(|l-x_0|+b)$ by (3.2), and $|l-x_0|+b\le C|l'-l|$. Otherwise $\Omega(l)^2\le C\|f'\|^2$ and $|l'-l|\ge h_1/2$. So the bias part is at most $C_G$, **independent of $R$**.

The right part is the same. So for large $R$ the total change is at most $-cf_0R/h_0$, below $-n\tau_n$, except with frequency at most $\pi_G(R)$. $\square$

## 4. The limit at a typical point

For $x\in G$ put $\beta=f(x)$, $\gamma=\sqrt K\,f'(x)/f(x)^2$. The problem $(\gamma,\beta)$ is that of section 2 with curvature $\gamma$ and kernel $\varphi_\beta$. The scaling $W\mapsto\beta^{-1/2}W(\beta\,\cdot)$ turns it into bandwidth one and
$$
\mu=\gamma\beta^{3/2}=\sqrt K\,f'(x)/\sqrt{f(x)},\qquad\mu^2=s:=Kf'(x)^2/f(x). \tag{4.1}
$$

**Proposition 7.** Almost surely, for every sequence of fits, with $x_0\sim P(\cdot|G)$ and the path fixed,
$$
\bigl(x_0,\,Z(t_0+\cdot)-Z(t_0),\,u(t_0+\cdot)-Z(t_0)\bigr)\Rightarrow(x_0,W,u_{\gamma,\beta}),
$$
locally uniformly, where $W$ is a Brownian motion independent of $x_0$ and $u_{\gamma,\beta}$ is the ground state curve of $W$ for the parameters at $x_0$. In particular ground states exist for almost every $W$, for almost every parameter value that occurs.

*Proof.* As Proposition 5 of L, with the pilot carried along.

*Step 1 (paths).* The law of $(x_0,Z^\circ)$, $Z^\circ=Z(t_0+\cdot)-Z(t_0)$, converges to that of $(x_0,W)$, for almost every path: a countable family of test functions, (H), and the functional limit theorem for the mean. *The pilot.* $\pi^\circ$ is a fixed linear functional of $Z^\circ$, up to the change of variables $t(y)-t_0=\beta(y-x_0)/b\,(1+o(1))$, which is uniform on $G$:
$$
\pi^\circ(t)\approx\int\varphi_\beta'(t-r)Z^\circ(r)\,dr .
$$
The part from $|t-r|>R'$ has mean supremum at most $Ce^{-cR'^2}$ on a window. By (H) the frequency with which it exceeds $\eta$ is small. So $(x_0,Z^\circ,\pi^\circ)\Rightarrow(x_0,W,(\varphi_\beta*W)')$ in $C_{loc}$. The bias part of $\pi$ is $(k_b*f-f)/(\varepsilon f)=O(\varepsilon^{-1}b\,\tilde e(b))=O(\sqrt{K_n}\,\tilde e(b))\to0$ on windows, by (3.4).

*Step 2 (slope of $f$).* By (3.4), $f(x)=\beta\{1+\frac{f'(x_0)}{\beta^2}b(t-t_0)+o(b)\}$ on windows, and $\varepsilon^{-1}b=\sqrt{K_n}$. By (3.3) $\int(H/f-1)^2dt=\varepsilon^2\int(u')^2dt\to0$ on typical windows, so $H/\beta\to1$ on long enough bins. So on a stretch without knots $u'$ is a constant minus $(\gamma+o(1))(t-t_0)$, plus $o(1)$.

*Step 3 (tightness).* By (3.3) and Fubini the mean over $x_0$ of $\int_{t_0-R}^{t_0+R}(u')^2$ is at most $C_GR$. Lemma 6 gives knots near $t_0$, and there $|u-Z|\le\varepsilon$. So $u^\circ$ is tight locally uniformly and weakly in $H^1_{loc}$. The set of knots $K^\circ$ is tight as a closed set, and its limits are unbounded on both sides.

*Step 4 (limits are ground states).* Take a subsequence with almost sure convergence (Skorokhod). $\beta$ and $\gamma$ are continuous on $G$, so they converge too. $u_\infty=W$ on $K$, $u_\infty''=-\gamma$ off $K$. Let $p<q$ in $K$, knots $p_n\to p$, $q_n\to q$, and let $P$ be a finite partition of $[p,q]$. Replace the knots between $p_n$ and $q_n$ by the inner points of $P$. By (3.1), after division by $\beta$, the old cost is $(1+o(1))\int_{p_n}^{q_n}(u'-\pi)^2$. The new one tends to $V(P)$, because the increments of $Z$ and the function $\pi$ converge uniformly. $\pi$ converges strongly and $u'$ weakly, so $\int_p^q(u_\infty'-(\varphi_\beta*W)')^2\le V(P)$. The tolerance is $n\tau_n\to0$.

*Step 5 (identification).* As step 5 of L: couple two limits $u,\tilde u$ conditionally independently given $(x_0,W)$, and disintegrate over $x_0$. Given $x_0=x$, $W$ is a Brownian motion and $u,\tilde u$ are almost surely ground states for the parameters at $x$. By Theorem 3 $\{u\ne\tilde u\}$ lies in a null set of $W$, for almost every $x$. So $u=\tilde u$ almost surely, and the limit is a function of $(x_0,W)$, the same for all subsequences. $\square$

## 5. The function $\Phi$

Let $\rho$ be a smooth symmetric probability density on $[-1,1]$ and $\rho_a=a^{-1}\rho(\cdot/a)$.

**Proposition 8.** For every $\mu$ almost every $W$ has exactly one ground state curve $u_\mu$. $X_s=W-u_{\sqrt s}$ is stationary, and
$$
\Phi(s)=\lim_{a\to0}\omega_s(a),\qquad\omega_s(a)=\mathbb E\rho_a(X_s(0)),
$$
exists. $|\omega_s(a)-\Phi(s)|\le C_{s_0}a^{1/14}$ for $s\le s_0$, $a\le1$. $\Phi$ is continuous and positive, and $\Phi(s)/s^{1/6}\to\kappa$.

*Proof.* *Existence.* Let $f=(\alpha+\sigma x)^2$ on $[0,1]$ with $\int f=1$, $0\le\sigma\le1$, $\alpha>0$. Then $f'^2/f=4\sigma^2$ **is constant**. With $K=s/(4\sigma^2)$ Proposition 7 gives ground states for $\mu=\sqrt s$. For $s=0$ take the uniform density. $u_\mu$ is a function of $W$ that commutes with shifts, because the problem is invariant under shifts up to one constant added to both $Y'$ and $\theta'$, which changes no cost. So $(W,u_\mu)$ is stationary and ergodic.

*Energy.* For $p<q$ in $K$, $q-p\ge3$, compare with the integers in $[p+1,q-1]$ and $p,q$. By (2.1) the cost is at most $\sum_j\xi_j+C\mu^2(q-p)$, where $\xi_j$ is a stationary sequence with finite mean (squared oscillations of $\zeta$ and $\overline W'$ near $j$). Divide by $q-p\to\infty$. By the ergodic theorem, for nonnegative functionals whose mean may be infinite beforehand,
$$
\mathbb E\int_0^1(u_\mu'-\overline W')^2\le C(1+\mu^2),\qquad\mathbb E\int_0^1(u_\mu')^2\le C(1+\mu^2). \tag{5.1}
$$

*Limit $a\to0$.* The tube comparison of MC, Proposition 3, passes to Brownian motion, and it holds for all curves at once, whatever they know about $W$. By TS, Corollary E3, for a stationary pair with $\mathbb E\int_0^1(u')^2\le\Lambda$ and $a,a'\le1$
$$
|\mathbb E\rho_a(X(0))-\mathbb E\rho_{a'}(X(0))|\le C(1+\Lambda)^{7/8}(a^{1/14}+a'^{1/14}). \tag{5.2}
$$
With (5.1) this gives the limit and the uniform bound.

*Continuity.* Let $\mu_j\to\mu$. The curves $u_{\mu_j}$ are tight: energies by (5.1), and knots as follows. Let a gap with $s_K=c$ cover $Q=[R,2R]$. Cut out the middle third in pieces $J$ of length $h_0$. By (2.1) the cost changes by at most
$$
-\sum_Jh_0\Bigl(c-\mu t_J-\frac{\Delta_J\overline W}{h_0}\Bigr)^2+\sum_J\frac{(\Delta_J\zeta)^2}{h_0}+\sum_{\text{2 ends}}\frac{(\Delta\zeta)^2}{|\cdot|}.
$$
Replace the first sum by its infimum over $c$ and $\mu$. Then everything depends on $W$ only. As in Lemma 6 the first two sums are at most $-R/(10h_0)$ with probability tending to one, and the ends give at most $C(W)\log^2R/R$, as $\zeta$ is a stationary Gaussian process. (Each end part has length at least $R/3$.) So the probability of no knot in $Q$ tends to zero as $R\to\infty$, **uniformly in $\mu\in\mathbb R$**. The same holds for $[-2R,-R]$. As in step 4, limits are ground states for $\mu$. By Theorem 3 $(W,u_{\mu_j})\Rightarrow(W,u_\mu)$. So $\omega_{s_j}(a)\to\omega_s(a)$ for fixed $a$, and $\Phi$ is continuous by the uniform bound.

*Large $s$.* Scale to curvature one: $\widetilde W(r)=\mu^{1/3}W(\mu^{-2/3}r)$, $\tilde u$ likewise. The kernel is now $\varphi_{B}$ with $B=\mu^{2/3}\to\infty$, and
$$
\Phi(s)=s^{1/6}\lim_{a\to0}\mathbb E\rho_a(\widetilde W(0)-\tilde u(0)).
$$
The slope $(\varphi_B*\widetilde W)'$ of the target has variance of order $1/B$, and it tends to zero in mean square, locally uniformly. As in (5.1) the energy per unit length is bounded, uniformly in $B\ge1$. A stretch $[R,2R]$ without a knot has $\int(\tilde u'-(\varphi_B*\widetilde W)')^2\ge\frac12\cdot\frac{R^3}{12}-\int_R^{2R}((\varphi_B*\widetilde W)')^2$, so its probability is at most $C/R^2$. Limits of $\tilde u$ as $B\to\infty$ are therefore ground states of MC, section 4, with $\gamma=1$. By MC, Theorem 3, there is only one. So the last limit tends to $\kappa$, again because the approximation in $a$ is uniform.

*Positivity.* OR, Proposition 7, is stated on $\mathbb R$ with an absolute $\varepsilon_0$. Its proof gives more:

(5.3) *Let $f=(\alpha+\sigma x)^2$ on $[0,1]$ as above, $\varepsilon_0<\infty$ and $K\ge1$ with $Kf'^2/f=4\sigma^2K\le\varepsilon_0$. For fits of the reflected pilot with $nb^3\to K$ and $\tau_n=o(n^{-7/3})$, $m\ge\frac{c_0}2K^{-1/6}n^{2/3}\int\sqrt f$ with probability tending to one, $c_0=c_0(\varepsilon_0)>0$.*

Notation of A, Theorem 5, and OR, Proposition 7: $x$ is the place of the tilt, $f_0=f(x)$, $\lambda$ the size of the tilt, $B$ the noise constant in A (8.2). $\theta_0\in(0,\frac12)$ is small.

* *$\varepsilon_0$.* There $\gamma=(f_0/K)^{1/2}$ and $|f'|\le\sqrt{\varepsilon_0}\gamma$. Replace $B$ by $B+\sqrt{\varepsilon_0}$. The bias part of $n\zeta^2/|R|$ is at most $C\varepsilon_0f_0+o(1)$, and the gain in its step 1 is $f_0\{c\lambda^2-C(B^2+\varepsilon_0)-C\lambda-C\varepsilon_0\}$, positive for $\lambda\ge\lambda(\varepsilon_0)$. In the other steps the drift is at most $(B+\sqrt{\varepsilon_0})\lambda^{-1/3}$, and $g'\ge\frac12\lambda\gamma$ on the tilted stretch. The tilt costs a factor $\exp(C\lambda^5)$, independent of $n$, $K$ and $f$.
* *$[0,1]$.* Take points $x\in[\theta_0,1-\theta_0]$. The tilt lives within $2\lambda b$ of $x$. The far ends of a bin enter only through $\zeta=P_n-\int g$. With the even extension of $f$, which is in $H^1_{loc}$, the same bounds hold, and $\zeta(0)=\zeta(1)=0$. A small $\theta_0$ costs the factor $\frac12$.

For $0<s\le\varepsilon_0$ take $\sigma$ so small that $K=s/(4\sigma^2)\ge1$. By section 7, which does not use positivity, $m/n^{2/3}\to K^{-1/6}\Phi(s)\int\sqrt f$. So $\Phi\ge c_0(\varepsilon_0)/2$ on $(0,\varepsilon_0]$, and at $0$ by continuity. $\square$

**Corollary 9.** In Proposition 7, almost surely and uniformly, with $s(x)=Kf'(x)^2/f(x)$,
$$
\frac1M\int_{t(G)}\rho_a(X)\,dt\to\lambda_a(G)=\int_G\sqrt f\;\omega_{s(x)}\bigl(af^{-1/2}\bigr)dx,\qquad\lim_{a\to0}\lambda_a(G)=\int_G\sqrt f\,\Phi(s(x))\,dx .
$$
*Proof.* $dt/M=f\,dx$. By (4.1) $X(0)$ has at $x_0=x$ the law of $\pm f(x)^{1/2}X_{s}(0)$, and $\mathbb E\rho_a(f^{1/2}X_s(0))=f^{-1/2}\omega_s(af^{-1/2})$. The second limit is uniform for $a\le\sqrt{f_0}$, as $s$ and $1/f$ are bounded on $G$. Uniformity over fits: choose, for each $n$, a fit that is nearly extreme. $\square$

## 6. Tube counts

For a curve $u$ on $t(V_0)$ and $E\subset V_0$ let $S_E(u)$ be the number of observations in $E$ with $-\varepsilon\le X_-\le0$, and $S_E^\vartheta(u)$ the number of those that are not $\vartheta$-robust, that is without $X_-<-\vartheta\varepsilon$, $X>\vartheta\varepsilon$. $\mathcal U_n$ is the set of absolutely continuous $u$ with $\int_{t(V_0)}(u')^2\le\Lambda M$.

**Lemma 10.** Almost surely, for rational $a,\vartheta$ and $V,E$ from countable families, uniformly over $\mathcal U_n$:

1. $\limsup\bigl|\frac\varepsilon MS_V(u)-\frac1M\int_{t(V)}\rho_a(X)dt\bigr|\le C_\Lambda a^{1/14}$ and $\limsup\frac\varepsilon MS_V^\vartheta(u)\le C_\Lambda\vartheta$, for finite unions $V\subset V_0$ of intervals.
2. $\limsup\frac\varepsilon MS_E(u)\le C_\Lambda\,\Omega(P(E)/P(V))$ for a fixed Borel set $E\subset V$, $\Omega(x)=x^{1/13}$.
3. $|\{y\in nF(V_0):|N-y-u/\varepsilon|\le r\}|\le C_\Lambda\frac M\varepsilon r$ for all $r\ge1$ and large $n$, $y=\varepsilon^{-2}t$.
4. *(Few short intervals, chosen after the data.)* For every dyadic $\eta$ and all $\nu>0$: $\limsup\frac\varepsilon M\sup S_{\bigcup\mathcal F}(u)\le C_\Lambda\eta^{3/8}(1+\nu^{7/8})$, the supremum over $\mathcal U_n$ and **all** families $\mathcal F$ of at most $\nu M$ intervals of $t$-length at most $\eta$.

*Proof.* TS, Lemmas B and C. They restate Lemmas 3 and 4 of L with the two scales $M$ and $\varepsilon$ separated. $\square$

In 4 the number of intervals may be larger than $M$. That is what Lemma 12 needs.

## 7. The count

$m_R$ counts occupied bins with first observation in $R$. A crossing is $\vartheta$-robust if $X_-<-\vartheta\varepsilon$, $X>\vartheta\varepsilon$.

**Lemma 11 (away from $G$).** For every fixed interval $R\subset[0,1]$ almost surely
$$
\limsup_n\frac{\varepsilon}{M}\sup m_R\le C_*\int_R\Bigl\{\sqrt f+K^{1/6}(f|f'|)^{1/3}\Bigr\}dx,\qquad C_*\text{ absolute.}
$$
*Proof.* Divide $R$ into $r$ equal parts $S$, $w=|S|$, $q=P(S)$, and use PT (1), (2) on each, starting the subdivision with at least $n^{\delta/2}$ pieces instead of $n^{1/6}$. With $V_S=\int_S|f'|+\mathrm{TV}_S(k_b*f-f)=\int_S|f'|+o(1)$ this gives, except with probability $O(n^{-D})$,
$$
m_S\le C\Bigl[n^{1/2+\delta/4}+n^{2/3}(wqV_S)^{1/3}+n\sqrt w\,\bigl(\|g-\mathbb Eg\|_{2,S}+\sqrt{n\tau_n}\bigr)\Bigr].
$$
$n\,\mathbb E\|g-\mathbb Eg\|_{2,S}^2\le Cb^{-1}(q+o(1))$. By Bousquet's inequality, as in Lemma 5, $\|g-\mathbb Eg\|_{2,S}^2\le C(q+\eta)/(nb)$ almost surely for large $n$, for each rational $\eta>0$. Multiply by $\varepsilon/M=\sqrt{b/n}$. The first term is $\sqrt{b\,n^{\delta/2}}\to0$, as $b\le n^{-\delta}$ or $b\le Cn^{-1/3}$ (take $\delta<\frac13$). The second is $K_n^{1/6}(wqV_S)^{1/3}$, the third at most $C\sqrt{w(q+\eta)}$, and the tolerance adds $o(1)$. For the uniform density $V_S=0$. Let $n\to\infty$, $\eta\to0$ and then $r\to\infty$, as in L, Lemma 7. $\square$

**Upper bound.** An occupied bin inside a component of $V_h$ contains an observation with $-\varepsilon\le X_-\le0$ (MC, section 2). So
$$
m\le S_{V_h}(u)+C_h+m_{[0,1]\setminus V_h},\qquad S_{V_h}=S_G+S_{V_h\setminus G}.
$$
By Lemma 10, for every $h$ and $a$, $\frac\varepsilon MS_G$ is within $C_G\{a^{1/14}+\Omega(|V_h\setminus G|)+|V_h\setminus G|/a\}$ of $\frac1M\int_{t(G)}\rho_a(X)dt$ in the limit. Let $h\to0$, then $a\to0$. With Corollary 9
$$
\sup_{\rm fits}\Bigl|\frac\varepsilon MS_G(u)-\int_G\sqrt f\,\Phi(s)\,dx\Bigr|\to0\quad\text{a.s.} \tag{7.1}
$$
With Lemma 11
$$
\limsup\frac\varepsilon M\sup m\le\int_G\sqrt f\,\Phi(s)+C_*\int_{[0,1]\setminus G}\bigl\{\sqrt f+K^{1/6}(f|f'|)^{1/3}\bigr\}. \tag{7.2}
$$

**Lower bound.** Let $\mathcal C$ be the $\vartheta$-robust crossings at observations in $G$, in bins of height at most $C_0=4/f_0+2$. A higher bin that meets $G$ is shorter than $h_1$ for large $n$, since otherwise it would cost at least $c_Gn$. So $H\ge2f$ on it, and these bins hold at most $4n\int(H-f)^2/C_0$ observations, which is $O(M)$ by Lemma 5. So by (7.1) and Lemma 10
$$
\liminf\frac\varepsilon M\inf\#\mathcal C\ge\int_G\sqrt f\,\Phi(s)-C_G\vartheta. \tag{7.3}
$$
It remains to show that few bins contain more than one element of $\mathcal C$. In A this follows because $g'$ is close to $f'$, so that each cut has a gain of known sign. **Here $g'$ is a random function with zeros.** The next lemma says that this does not matter.

**Lemma 12.** Almost surely, uniformly, $\sum_{\rm bins}(\rho-1)_+=o(M/\varepsilon)$, $\rho$ the number of elements of $\mathcal C$ in the bin.

*Proof.* As in A, section 6, insert knots at zeros of $X$, at no cost, so that a bin with $\rho\ge2$ gives $\lfloor\rho/2\rfloor$ disjoint *pieces* $\mathcal P$, each with two elements $x_1<x_2$ of $\mathcal C$ strictly inside. $\rho-1\le2\lfloor\rho/2\rfloor$, so count pieces. Let $w=|\mathcal P|$, $\lambda_n=(nb^3)^{-1/2}$ the size of the noise in $g'$, and for $v\in\mathcal P$ let $\Delta(v)$ be the mean of $g$ on $\mathcal P$ to the right of $v$ minus that to the left. Fix a small dyadic $\eta$.

*Long pieces*, of $t$-length at least $\eta/2$: at most $2M/\eta=o(M/\varepsilon)$, because pieces are disjoint.

*Short pieces with $|\Delta(v)|>\eta\lambda_nw$ for all $v\in[x_1,x_2]$.* $\Delta$ has one sign there. Let it be positive. Take the last zero of $X$ in $(x_1,x_2)$ and go to its right. $X$ falls from $0$ to below $-\vartheta\varepsilon$ before $x_2$, and no observation comes before that, since it would force a later zero. So there is a point $v$ with $\int_{-\infty}^vH-P_n(-\infty,v)=z:=\kappa_0\lambda_nn^{-2}$ for every constant $\kappa_0$, as soon as $\kappa_0\lambda_n/n=\kappa_0(nb)^{-3/2}\le\vartheta/2$, that is for all large $n$. If $\Delta<0$ use the first zero and the points to its left, with $z<0$.
The distances from $v$ to the ends of $\mathcal P$ are at least $(\vartheta-n|z|)/(C_0n)\ge\vartheta/(2C_0n)$. By A (2.3) the cut at $v$ lowers the loss by $2|z||\Delta|-z^2w/(a_1a_2)$, $a_1a_2\ge\vartheta^2/(2C_0^2n^2)$ (one distance is at least $\vartheta/(C_0n)$). With $\kappa_0=\eta\vartheta^2/(2C_0^2)$ this is at least $|z|\eta\lambda_nw\ge c\,\lambda_n^2n^{-3}=c\,n^{-4}b^{-3}$, $c=c(\eta,\vartheta,C_0)>0$. Gains add up, so there are at most $Cn^4b^3\tau_n$ such pieces. Divided by $\sqrt{n/b}$ this is $C(nb)^{7/2}\tau_n\to0$ by the condition on $\tau_n$. (If $nb^3\le C$ then $(nb)^{7/2}\le Cn^{7/3}$.)

*Short pieces with $|\Delta(v)|\le\eta\lambda_nw$ for some $v$.* $\Delta(v)=\int_{\mathcal P}g'k$ with $k\ge0$ and $\int k=w/2$. So $|g'|\le2\eta\lambda_n$ at some point of $\mathcal P$. Cut $V_h$ into cells of $t$-length in $[\eta/2,\eta]$. $\mathcal P$ contains a point of $G$ and meets at most two cells. Let $\mathcal F_0$ be the set of cells that contain a point of $G$, or are next to one that does, and on which $\min|g'|\le2\eta\lambda_n$. Let $\mathcal F$ be $\mathcal F_0$ with all neighbours. Then $\mathcal P\subset\bigcup\mathcal F$, and $\mathcal P$ contains a jump counted in $S_{\bigcup\mathcal F}(u)$.

*$\mathcal F_0$ is small.* On a cell of this kind, with centre $y_J$, (3.4) gives $g'=c_J+\nu+o(1)$ with a constant $c_J$ and $\nu=g'-\mathbb Eg'$. $\nu(y_J)/\lambda_n$ is asymptotically normal with variance $f(y_J)/(4\sqrt\pi)\ge c_G$, with a Berry–Esseen error $C_G(nb)^{-1/2}$. $\sup_Jb|\nu'|/\lambda_n$ has all moments bounded. $\lambda_n$ is bounded below, so the $o(1)$ is also $o(\lambda_n)$. (For the uniform density $\mathbb Eg=1$ and both $c_J$ and the $o(1)$ are exactly zero.) So for every $A\ge1$
$$
\Pr(J\in\mathcal F_0)\le C_G(\eta+\eta A)+o(1)+C_pA^{-p}\le C_G\eta^{7/8}+o(1)\qquad(A=\eta^{-1/8},\ p=8).
$$
Whatever $c_J$ is: this is anticoncentration. By (H) $\#\mathcal F\le\nu_0M$ almost surely for large $n$, with $\nu_0=C_G\eta^{-1/8}$. By Lemma 10(4)
$$
\limsup\frac\varepsilon MS_{\bigcup\mathcal F}(u)\le C_G\,\eta^{3/8}(1+\eta^{-7/64})\le C_G\,\eta^{1/4}.
$$
$\mathcal F$ depends on the sample. Lemma 10(4) allows this. Let $\eta\to0$. $\square$

So $m\ge\#\mathcal C-\sum(\rho-1)_+$ gives $\liminf\frac\varepsilon M\inf m\ge\int_G\sqrt f\,\Phi(s)$, after $\vartheta\to0$. With (7.2) and $G\uparrow$,
$$
\sup_{\rm fits}\Bigl|\frac{m}{\sqrt{n/b}}-\int_0^1\sqrt f\,\Phi(Kf'^2/f)\,dx\Bigr|\to0. \tag{7.4}
$$
This is (1.1) for $nb^3\to K$, and for the uniform density, almost surely.

*General sequences.* The uniform density is covered by (7.4). Let $f$ be another density. In probability: every subsequence has a further one with $nb^3\to K\in[0,\infty]$. The right side of (1.1) divided by $\sqrt{n/b}\,(1+nb^3)^{1/6}$ is continuous in $nb^3$ up to $\infty$, bounded, and bounded away from zero, by dominated convergence and Proposition 8.
Almost surely if $nb^3$ is bounded: all almost sure statements above concern the sequence $b_n$ and not $K$. They are (H) for countably many functions, Lemmas 5, 10 and 11, step 1 and $\#\mathcal F$. So fix a path on which they hold. If (1.1) failed along some subsequence, choose a further one with $nb^3\to K$ and get a contradiction. $\blacksquare$

## 8. Contents

TS, Corollary D, with the components of $V_h$ between their first and last knots as spans: $\#$spans $\le C_h\le M$ and the energy is at most $\Lambda M$ by (3.3). Optimality of the fit is not used there. In its notation $m^\circ,S^\circ$ belong to occupied bins inside the spans, so $S^\circ\le S_{V_h}(u)$, and $m-m^\circ\le C_h+m_{[0,1]\setminus V_h}$. Let
$$
\mathcal J=\int_0^1\sqrt f\,\Phi(s)\,dx>0,\qquad\eta_2=C_*\int_{[0,1]\setminus V_h}\bigl\{\sqrt f+K^{1/6}(f|f'|)^{1/3}\bigr\}dx .
$$
By (7.1), Lemma 10(2), (7.4) and Lemma 11
$$
\limsup\frac\varepsilon M(S^\circ-m^\circ)\le\int_G\sqrt f\,\Phi(s)+C_\Lambda\Omega\Bigl(\frac{|V_h\setminus G|}{f_0^2P(G)}\Bigr)-\mathcal J+\eta_2 .
$$
For given $G$ let $h\to0$. The right side and $\eta_2$ become as small as $\int_{[0,1]\setminus G}\{\sqrt f+K^{1/6}(f|f'|)^{1/3}\}$, up to an absolute constant. The constant in Corollary D is absolute, although $\Lambda=\Lambda_G$ is not. So the contents tend to Borel(1) in total variation, almost surely and uniformly. The passage to general sequences is as in section 7. $\blacksquare$

## 9. The line

*(a)* All of sections 3 to 7 is local except Lemma 5, Lemma 11 and the far ends in Lemma 6.

* *Lemma 5.* Use cells of length $b$ on $[-A,A]$, with $A$ so large, depending on the sample, that everything outside costs less than $1/n$. The noise terms $(N(J)-nP(J))^2/(nb)$ have mean $P(J)/b$, with sum at most $M$. Their variances sum to at most $C(M+M/(nb))$ and their $p$-th moments to at most $C_p(M+n(nb)^{-p})$. As $nb\ge cn^{2/3}$, Rosenthal gives $O(M)$ almost surely.
* *Lemma 6.* The union over $k$ is infinite and still converges. An unbounded bin has $H=0$ and is empty, so it does not cover $Q$ for large $n$.
* *Lemma 11* is not needed for the lower bound.

So $\liminf n^{-2/3}\inf m\ge K^{-1/6}\int_G\sqrt f\,\Phi(s)$ for all compact $G$ as in (3.2). On each $[-A,A]$ there are such $G$ for which the integral is as close as we like to $\int_{-A}^A\sqrt f\,\Phi(s)<\infty$. Let $A\to\infty$ through integers.

*(b)* By Proposition 8 $c(1+s^{1/6})\le\Phi(s)\le C(1+s^{1/6})$. So
$$
J_K(f)<\infty\iff\int\sqrt f<\infty\ \text{ and }\int(f|f'|)^{1/3}<\infty .
$$
For monotone tails the first implies the second (OR, proof of Theorem 3). If $\int\sqrt f=\infty$ use (a).
Let $\int\sqrt f<\infty$. On $[-R,R]$ use Lemma 11 and (7.2). For $|x|>R$ use OR, Proposition 6. It is stated for $nb^3\to\infty$, but its proof uses only $b\to0$ and $B\le n^{2/3}$, and it gives for $B=\sqrt{nb}$
$$
\limsup_nn^{-2/3}m_{\{R\le|x|<B\}}\le C\int_{|x|>R/4}\Bigl\{f^{2/3}|x|^{-1/3}+K^{-1/6}\sqrt f\Bigr\}dx .
$$
(The number $1$ in OR, Proposition 6, bounds terms that tend to zero: $\sum_rre^{-r^2/(32b^2)}$, and $\sum_r\sqrt{rn^{-7/8}}\le Cn^{-3/16}$ for $r\le B\le n^{1/2}$.) Beyond $B$ there are $o(\sqrt{n/b})$ observations, as there. The right side tends to zero as $R\to\infty$. Contents: section 8 on $V_h$, and the rest is a small share. $\blacksquare$

*(c)* Let $nb^3\to0$, $b\ge n^{-1+\delta}$. The unit is now $\sqrt{n/b}\gg n^{2/3}$. In (a) only Lemma 5 used $nb\ge cn^{2/3}$. With $nb\ge n^\delta$ the term $n(nb)^{-p}$ is still small for $p>1/\delta$. The rest of the proof is sections 3 to 7 with $K=0$. This gives the lower bound.

Let the tails be monotone and $\int\sqrt f<\infty$. Take $B=\sqrt{nb}\le n^{1/3}$ and go through the proof of OR, Proposition 6. (3.1) there needs only $b\to0$ and $nQ\ge n^{1/8}$. (3.2) has no condition on $nb^3$: OR uses $nb^3\ge1$ only when it divides by $n^{2/3}$. Divide (3.2) by $\sqrt{n/b}$ and sum over the $O(\log n)$ shells $R\le r\le B$:

* $n^{7/12}\log n\,\sqrt{b/n}\to0$ and $n^{2/3}\sqrt{b/n}\sum_rQ_r^{2/3}=(nb^3)^{1/6}\sum_rQ_r^{2/3}\to0$.
* $\sum_r\sqrt{rQ_r}\le C\int_{|x|>R/4}\sqrt f+o(1)$, as in (b).
* $\sum_r\sqrt{bQ_r\log n}\to0$.
* The tolerance gives $n^{3/2}\sqrt{\tau_nB}\sqrt{b/n}=n\sqrt{\tau_n}\sqrt{bB}\le n\sqrt{\tau_n}\to0$, as $bB\le1$.

Beyond $B$ there are at most $2nP(|X|>B)+n^{1/2}$ observations, and $nP(|X|>B)=o(n/B)=o(\sqrt{n/b})$, $n^{1/2}=\sqrt b\,\sqrt{n/b}=o(\sqrt{n/b})$. So
$$
\lim_{R\to\infty}\limsup_n\sqrt{b/n}\;m_{\{|x|>R\}}=0\quad\text{a.s.}
$$
On $[-R,R]$ use Lemma 11 and (7.2) with $K=0$. Contents as in (b). $\blacksquare$

**Corollary 13 (the line at every bandwidth).** Let $f\in H^1(\mathbb R)$ have eventually monotone tails and $\int\sqrt f<\infty$, let $b\to0$, $b\ge n^{-1+\delta}$ for some $\delta>0$, and $\tau_n=o(n^{-7/3})$. Then
$$
m\sim\sqrt{\frac nb}\int_{\mathbb R}\sqrt f\;\Phi\Bigl(\frac{nb^3f'^2}f\Bigr)dx
$$
in probability, uniformly, with Borel contents, and almost surely if $nb^3$ is bounded or $nb^3\to\infty$.
*Proof.* $\sqrt f\,\Phi(nb^3f'^2/f)\le C\{\sqrt f+(nb^3)^{1/6}(f|f'|)^{1/3}\}$, and both are integrable. For $nb^3\to K$ the claim is (c), (b) or OR, Theorem 3, by dominated convergence. In general pass to subsequences as in section 7. (Give the other $n$ the bandwidth $(K/n)^{1/3}$, or $n^{-1/2}$ if $K=0$ and $n^{-1/4}$ if $K=\infty$. Then the theorems for full sequences apply.) If $nb^3$ is bounded, fix a path on which the almost sure statements of section 7, Lemma 5 on the line and the tail bounds of (b), (c) hold. They concern $b_n$ and not $K$. $\blacksquare$

*If $\int\sqrt f=\infty$* and $nb^3$ is bounded, $b\ge n^{-1+\delta}$, then $m\sqrt{b/n}\to\infty$ almost surely, for every $f\in H^1(\mathbb R)$. On the same path every subsequence has a further one with $nb^3\to K\in[0,\infty)$, and along it $\liminf\sqrt{b/n}\,\inf m\ge\inf\Phi\int_{-A}^A\sqrt f$ for every integer $A$. Here $\inf\Phi>0$ by Proposition 8.

## 10. Other kernels, other boundary corrections, any interval

**Kernels.** Let $k$ be a symmetric probability density with support $[-1,1]$ whose derivative is Lipschitz on $\mathbb R$, for example the quartic kernel $\frac{15}{16}(1-x^2)_+^2$. $k_b=b^{-1}k(\cdot/b)$ replaces the Gaussian. $\sigma_k^2=\int x^2k$. *Case G* is the Gaussian kernel.

**Boundary.** Let $I\subset\mathbb R$ be a closed interval, bounded or not, and $f\in H^1(I)$ a density. $g^\sharp$ is the estimate reflected at the finite ends. The *strips* are the points of $I$ within $C_0b$ of a finite end, within $b\log n$ in case G. Let $g$ be computed from the sample with

* (B1) $g=g^\sharp$ outside the strips (in case G up to $O(n^{-D})$ for every $D$, in supremum and in $L^1$),
* (B2) $\int_I(g-f)^2\le C/(nb)$ almost surely for large $n$,
* (B3) $\int_{\rm strips}|g-g^\sharp|\le Cn^{-1/2}$ almost surely for large $n$.

For compact $k$ (B3) follows from (B2) by Cauchy and Schwarz.

*Examples.* $g(y)=\frac1n\sum_iK_y(X_i)$ with $\int_IK_y=1$, $|K_y|\le C/b$, $K_y$ supported within $Cb$ of $y$, and $K_y=k_b(y-\cdot)$ outside the strips. This contains reflection, division by $\int_Ik_b(y-z)dz$ at each $y$, boundary kernels, and the linear form of the local linear estimate. (B2) holds for every $f\in H^1(I)$ if $nb^3\le C$: the bias in a strip is at most $C\sqrt b\,\|f'\|_{L^2}$, and inside $\|k_b*f-f\|_2\le Cb\|f'\|_2$. For uniform $f$ the bias is zero and (B2) holds for all $b$. 
In case G let $k_y^\sharp$ be the reflected kernel, $d$ the distance from $y$ to the nearest finite end, and suppose $\int_IK_y=1$ and $|K_y(z)-k_y^\sharp(z)|\le\frac Cb\exp\{-c(d^2+(y-z)^2)/b^2\}$. This holds for the division by $\int_Ik_b(y-z)dz$ and for the linear form of the local linear estimate. Then (B1) holds. If $nb^3\le C$, the means of $g$ and $g^\sharp$ differ by at most $C\sqrt b\,\|f'\|e^{-cd^2/b^2}$. This has $L^2$ norm at most $Cb\le C(nb)^{-1/2}$ and integral at most $Cb^{3/2}\le Cn^{-1/2}$. For uniform $f$ the means agree. The noise satisfies (B2) as in Lemma 5, and the noise part of (B3) is $o(n^{-1/2})$.

$g$ may be negative and need not have mass one.

The *plain* estimate, without correction, has squared bias of order $f(a)^2b$ in the strip at a finite end $a$. So if $f(a)>0$, it fails (B2) when $nb^2\to\infty$. That does not show that its count is different. If $nb^2\le C$, or if $f=0$ at all finite ends and $nb^3\le C$, it satisfies (B1) to (B3) and Theorem 14 applies.

**Theorem 14.** Let $nb^3$ be bounded and $b\ge n^{-1+\delta}$, or let $f$ be uniform and $n^{-1+\delta}\le b\le n^{-\delta}$. For these kernels and corrections Theorem 1 holds on every bounded $I$, and Theorem 2 with $K<\infty$ on every unbounded $I$, with monotone tails required at infinite ends only. $\Phi$ is replaced by a function $\Phi_k$ that depends **only on the kernel**. It is continuous and positive, and $\Phi_k(s)\sim\kappa s^{1/6}$ with the same $\kappa$.

*Boundary.* The good set $G$ is compact in the interior of $I$, and on $V_0$ only (B1) is used. (B2) replaces the first half of Lemma 5.

* *Lemma 6.* The far ends of a bin see $g$ through $\zeta(l')-\zeta(l)$. This has the additional term $\varepsilon n\int_{\rm strips}|g-g^\sharp|\le Cb^{-1/2}$, only if $|l'-l|\ge c_G$. It adds at most $b\cdot Cb^{-1}/c_G=C_G$ to the change of the loss. This does not depend on $R$, like the bias part there, and the gain is $cf_0R/h_0$.
* *Lemma 11.* PT (1) compares inside one cell, so nothing changes outside the strips. On a strip of width $w$ (B2) gives $n\sqrt w\,\|g-f\|_2\le C\sqrt{n\log n}=o(\sqrt{n/b})$. The root term, with $V\le C\sqrt w$ and $q\le Cw$, is at most $Cn^{2/3}w^{5/6}=o(\sqrt{n/b})$. (For uniform $f$, $V=0$.)

*Kernel.* The proof uses about the kernel: decay, symmetry, $\int k'^2>0$, $\mathbb E(\Delta_J k*W)^2=h-O(1)$, bounds for $\nu$ and $\nu'$, and Theorem 3.

* *Lemma 12.* There $\sup_Jb|\nu'|$ may have no moments, but only the oscillation is needed. $\operatorname{osc}_J\nu\le\int_J|\nu'|$ and pointwise $\|\nu'(y)\|_p\le C_p\lambda_n/b$, so $\|\operatorname{osc}_J\nu\|_p\le C_p\eta\lambda_n$. The exponents stay. In case G take $g^\sharp$ for $g$ on $V_0$. This changes $\Delta(v)$ by $O(n^{-D})$, which is less than $\frac12\eta\lambda_nw$, as $w\ge\vartheta/(C_0n)$ and $\lambda_n\ge n^{-1/2}$.
* *Positivity.* (5.3), and OR, Proposition 7, hold for $k$, with $c_0$ depending on $k$ and $\varepsilon_0$. In A (8.3) $\frac12$ becomes $\frac12\sigma_k^2$. As $\Phi_k$ does not depend on the correction, use reflection.
* *Large $s$.* The slope of the target has variance $B^{-1}\int k^2\to0$, and the limit problem does not contain the kernel. So $\kappa$ is the same.
* *Theorem 3* is replaced by Theorem 15. $\square$

**Theorem 15.** Theorem 3 holds with $k$ in place of $\varphi$.

*Proof.* Lemma 4 holds with the same proof: $\psi-k*\psi=-\frac12\sigma_k^2$ on $[-L+1,L-1]$ by symmetry, and $|(k*D)''|\le C\int_{t-1}^{t+1}|D|$. Moreover the buffer argument shows

(10.1) on $\mathcal A$ every interval of length $4L_0\eta$ in $[-\frac L4,0]$ contains a knot of every ground state. We may take $4L_0\eta\le\frac1{10}$ and $L\ge4$.

*All perturbations are allowed.* Let $K_1,K_2$ be ground states with $p=t_i^*$, $q=t_j^*$ in both, on the events $\mathcal A_i$, $\mathcal A_j$. Let $e$ be **any** rational interval, $E$, $\chi$ and $W^\perp$ as in section 2.2. For given $W^\perp$ consider those $\chi$ for which the minimum of $W-\psi(\cdot-i)$ on $i+S$ has a cone of *some positive slope* $c$ under it, and the same for $j$. As $|E(t)-E(t')|\le|t-t'|$, the minimum point stays the same while $\chi$ moves by less than $c$. So this set is open, it contains the actual $\chi$, and on each of its countably many components $p$ and $q$ are constant. In $V_\chi(P)=\|\Pi_PY'-\theta'\|^2_{L^2(p,q)}$ the coefficient of $\chi^2$ is $\|\Pi_P\mathbf 1_e-k*\mathbf 1_e\|^2\le4|e|$. So on each component $\Gamma(\chi)-4|e|\chi^2$ is concave, and $\Gamma$ is differentiable off a countable set. As in section 2.2 the derivatives of $V_\chi(K_a)$ at the actual $\chi$ agree:
$$
\int_p^q(s_{K_a}-\theta')\bigl(\Pi_{K_a}\mathbf 1_e-k*\mathbf 1_e\bigr)dt\quad\text{is the same for }a=1,2 .
$$
Let $r_a=\Pi_{K_a}\theta'$ be the gap averages of $\theta'$ on $[p,q]$, $r_a=0$ outside, and $d=(s_{K_1}-s_{K_2})\mathbf 1_{[p,q]}$. As $k$ is symmetric and $e$ arbitrary,
$$
d-(r_1-r_2)=k*d\quad\text{a.e. on }\mathbb R. \tag{10.2}
$$
Let $h=k*d$. It is absolutely continuous. Suppose $d\ne0$ and let $z$ be the right end of the support of $d$. By Titchmarsh's convolution theorem the support of $h$ has right end $z+1$. By (10.2) $h=0$ on $(q,\infty)$. So $z\le q-1$.

On $J=(z,q)$, an interval of length at least one, $s_{K_1}=s_{K_2}$. Hence $u_1=u_2$ on $J$, and $h=r_2-r_1$. Off the closed null set $K_1\cup K_2$ this is locally constant. So $h'=0$ a.e. on $J$, and $h=c$ on $J$, because $h$ is absolutely continuous.

*$c=0$.* By (10.1) $K_1$ has two points $t_1<t_2$ in $J$. Let $K_2'=K_2\cup\{t_1,t_2\}$. There $W=u_1=u_2$, so $K_2'$ has the same heights and the same cost as $K_2$. It also has $V_\chi(K_2')\ge\Gamma$, with equality at the actual $\chi$. That is all the derivative step uses, and its null set was fixed before any knot set was chosen. So (10.2) holds for $K_1$ and $K_2'$ with the same $d$, and $r_1-r_2'=-c$ on $J$. But $t_1,t_2$ belong to both, so $\int_{t_1}^{t_2}r_1=\int_{t_1}^{t_2}\theta'=\int_{t_1}^{t_2}r_2'$. So $c=0$.

Now $h=0$ on $(z,\infty)$, against the right end $z+1$. So $d=0$, and the curves agree on $[p,q]$. Let $i\to-\infty$, $j\to\infty$. $\square$

*Remarks.* 1. The same proof works for the Gaussian, with analyticity in place of Titchmarsh's theorem. 2. *Epanechnikov.* Theorem 15 still holds, as $|(k*D)''|\le C\sup|D|$. But $\nu$ varies by $\eta^{1/2}\lambda_n$ over a cell of length $\eta$, and the bookkeeping in Lemma 12 just fails. Open. 3. For $nb^3\to\infty$ only the reflected Gaussian is covered (A, OR and section 11), and the kernels of [asymmetric-kernels.md](asymmetric-kernels.md).

## 11. The half-line

*Status: read by one referee ([I](../reviews/limit-law-referee-I.md)), whose text this is. Not reread.*

Let $f\in H^1[0,\infty)$ be a density, $\tau_n=o(n^{-7/3})$, and $\tilde f$ the even extension of $f$. $\tilde f'\in L^2(\mathbb R)$, and $\mathbb Eg=\varphi_b*\tilde f$ on $[0,\infty)$.

**$nb^3\to\infty$.** Let the tail be eventually monotone, $\int\sqrt f<\infty$ and $b\to0$. Then $\int|f'|<\infty$. The proof of OR, Theorem 3, applies:

* *Conditions (P) and (D) of A on $[0,R]$, up to the end $0$.* $(\mathbb Eg)'=\varphi_b*\tilde f'\to f'$ in $L^2(0,\infty)$. The noise of $g'$ is that of a kernel estimate from the sample and its mirror image, as on $[0,1]$ in A, Theorem 2. Both conditions hold almost surely for all integers $R$.
* *Lemma 1 of A* needs $\|g-f\|_{L^2(0,\infty)}\to0$ almost surely. This is shown as in A, Theorem 4(a): the bias is at most $\|\varphi_b*\tilde f-\tilde f\|_2\to0$, the noise has mean norm at most $C(nb)^{-1/2}$, and one observation changes it by at most $C/(n\sqrt b)$.
* *The rest of $[0,R]$* is A, Lemma 8(a). It compares between knots inside one cell, so the end $0$ is not special.
* *The tail.* The proof of OR, Proposition 6, works on each side separately. Use it on $S=[r,2r)$, $r\ge R\ge1$, with $\varphi_b*\tilde f$ for $\varphi_b*f$ and the reflected kernel. The mirrored points are covered by the term $(1+\|f'\|_1)\,r\,e^{-r^2/(16b^2)}$ in $Q$: they add at most $4\|f'\|_1e^{-r^2/(8b^2)}$ to $\mathrm{TV}_S(\mathbb Eg)$, at most $\frac C{nb}e^{-r^2/b^2}$ to $\mathbb E\|\xi\|_{2,S}^2$, and at most $C\|f'\|_1e^{-r^2/b^2}$ to the variance in Bousquet's inequality. So (3.1) and (3.2) there hold. (They cannot simply be dropped: if $b$ tends to zero slowly, their part of $g$ is larger than $n^{-1/3}$.) Beyond $\sqrt{nb}$ there are $o(n^{2/3})$ observations, as there. So $\lim_{R\to\infty}\limsup_nn^{-2/3}m_{\{x>R\}}=0$ almost surely.

Hence $m/n^{2/3}\to\kappa\int_0^\infty(f|f'|)^{1/3}$ almost surely, uniformly over the fits, with Borel contents.

**$nb^3$ bounded, $b\ge n^{-1+\delta}$.** If $nb^3$ converges this is Theorem 14. In general fix a path on which the almost sure statements behind Theorem 14 hold: those of section 7, Lemma 5 with (B2) and (B3), and the tail bounds of section 9(b), (c). They concern $b_n$ and not $K$. So, as in Corollary 13 and the paragraph after it, the law holds almost surely if $\int\sqrt f<\infty$ and the tail is eventually monotone, and $m\sqrt{b/n}\to\infty$ almost surely, for every $f\in H^1[0,\infty)$, if $\int\sqrt f=\infty$.

**Other sequences.** If $nb^3$ is neither bounded nor tends to infinity, pass to subsequences as in Corollary 13. This gives the law in probability. $\blacksquare$
