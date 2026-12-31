# Equally spaced times are best for the maximum of Brownian motion

*Written by an AI agent (Claude). No human has read or checked it.*

$W$ is standard Brownian motion, $F(g)=F(g_1,\dots,g_m)=\mathbb E\max_{0\le k\le m}W(t_k)$ with $t_k=g_1+\dots+g_k$, $t_0=0$, and $\gamma=-\zeta(\frac12)/\sqrt{2\pi}\approx0.5826$. This is about question 1 of issue 5 and about [score-knots.md](score-knots.md), 2.2. A [second agent](../reviews/equal-spacing-referee.md) refereed sections 2 to 4 and found them correct. Its repairs are made and were not reread. Theorem 1 and Proposition 2 are proved in Lean (`equal_spacing`, `swept_le` in [EqualSpacing](../lean/EqualSpacing.lean)).

## 1. Results

**Theorem 1 (geometric number of steps).** Let $g_i\ge0$ be periodic in $i$ with period $n$ and mean $\bar g>0$. Let $q\in(0,1)$ and let $\nu$ be independent with $\Pr(\nu\ge k)=q^k$. Then
$$\frac1n\sum_{i=1}^n\mathbb E\,F(g_{i+1},\dots,g_{i+\nu})\ \le\ \mathbb E\,F(\underbrace{\bar g,\dots,\bar g}_{\nu}) .$$

**Theorem 2 (periodic patterns, claim (C)).** Let $P$ be a set of times with $n$ points per period and mean gap $\bar g$. Let $D(P)=\lim_T\mathbb E[\max_{[a,a+T]}W-\max_{P\cap[a,a+T]}W]$. The limit exists and does not depend on $a$. Then $D(P)\ge\gamma\sqrt{\bar g}$, with equality only for equal gaps. With $x_i=\xi^2g_i/2$, $\bar x=\xi^2\bar g/2$, $\tau(x)=\tanh(x/2)$, $\bar a=e^{-\bar x}$,
$$D(P)-\gamma\sqrt{\bar g}\ \ge\ \frac1{4\pi}\int_{-\infty}^\infty\frac{(1+\bar a)^2}{1-\bar a}\Bigl(\tau(\bar x)-\frac1n\sum_i\tau(x_i)\Bigr)\frac{d\xi}{\xi^2}\ \ge0 .\tag{1}$$

**Theorem 3 (all patterns, claim (C)).** Let $P\subset\mathbb R$ be locally finite with $|P\cap[0,N]|\le(r+o(1))N$. Let $R$ be the two-sided Bessel(3) process from $0$ (two independent copies, one for each direction of time) and $\psi_P(s)=\mathbb E\min_{p\in P}R(p-s)$. Then
$$\liminf_{N\to\infty}\frac1N\int_0^N\psi_P(s)\,ds\ \ge\ \gamma r^{-1/2},\qquad \liminf_{T\to\infty}\ \liminf_{N\to\infty}\ \frac1N\int_0^N d_a(T)\,da\ \ge\ \gamma r^{-1/2},$$
where $d_a(T)=\mathbb E[\max_{[a,a+T]}W-\max_{P\cap[a,a+T]}W]$, and $d_a(T)=\infty$ if there is no point in the window. For $r=0$ the right sides are $+\infty$.

*Equal spacing is best for a given density of points, not on a fixed interval.* The maximum over $[0,1]$ has the arcsine density $a(\theta)=\frac1{\pi\sqrt{\theta(1-\theta)}}$. With density $n\rho$ of points the loss is, to first order, $\gamma n^{-1/2}\int a\rho^{-1/2}$ (heuristic). This is least for $\rho\propto a^{2/3}$, the Beta$(\frac23,\frac23)$ density, with value about $0.546\,n^{-1/2}$ against $0.583\,n^{-1/2}$ for equal spacing. The same Beta density is known to be best for independent random points (Al-Mharmah and Calvin 1996).

*Open.* (A), that $F$ is concave. (B), the bound for the $n$ cyclic shifts with exactly $n$ steps. (B'), the bound for the loop. Theorem 1 gives (B) only for a geometric number of steps. All tests agree with (A) and (B) (section 5).

## 2. Proof of Theorem 1

**Lemma 1.** Let $a_1,\dots,a_n\in(0,1)$, indices mod $n$, $\bar a=(\prod a_i)^{1/n}$. Let $v\in\mathbb C^n$, $z_i=v_i-a_{i+1}v_{i+1}$ and $w\in\mathbb C$. Then
$$2\,\mathrm{Re}\sum_iz_i\bar w-\mathrm{Re}\sum_iz_i\bar v_i\ \le\ n(1-\bar a)|w|^2 .$$

*Proof.* Since $z_i-v_i=-a_{i+1}v_{i+1}$,
$$\mathrm{Re}\,z_i\bar v_i=\tfrac12\bigl(|z_i|^2+|v_i|^2-a_{i+1}^2|v_{i+1}|^2\bigr),\qquad \sum_i\mathrm{Re}\,z_i\bar v_i=\tfrac12\sum_i|z_i|^2+\tfrac12\sum_i(1-a_i^2)|v_i|^2 .$$
Also $\sum z_i=\sum(1-a_i)v_i$. Let $\theta\in[0,1]$. Write $\sum z_i\bar w=\theta\sum z_i\bar w+(1-\theta)\sum(1-a_i)v_i\bar w$ and use $2\,\mathrm{Re}\,b\bar z-\frac c2|z|^2\le\frac2c|b|^2$ for every $z_i$ and every $v_i$. The left side is at most
$$2|w|^2\Bigl(n\theta^2+(1-\theta)^2\sum_i\tau_i\Bigr),\qquad \tau_i=\frac{1-a_i}{1+a_i}=\tanh\frac{x_i}2,\quad x_i=-\log a_i>0 .$$
The function $\tanh$ is concave on $[0,\infty)$. So $\sum\tau_i\le n\tau$ with $\tau=\frac{1-\bar a}{1+\bar a}$. Take $\theta=\frac{1-\bar a}2$. Then $\theta^2+(1-\theta)^2\tau=\frac{(1-\bar a)^2}4+\frac{(1+\bar a)(1-\bar a)}4=\frac{1-\bar a}2$. $\square$

The proof gives more. The right side can be lowered by
$$\tfrac12(1+\bar a)^2\Bigl(n\tau-\sum_i\tau_i\Bigr)|w|^2\ \ge0 .\tag{2}$$

**The chain.** Let $K_gf=\varphi_g*f$, with $\varphi_g$ the density of $N(0,g)$ and $K_0=I$. Consider a chain on $\mathbb Z/n\times\mathbb R$. From $(i,x)$ it goes to $(i+1,x+\sqrt{g_{i+1}}\,N)$ with probability $q$, and it dies with probability $1-q$. On functions $f=(f_i)$ in $L^2(\mathbb R)^n$ its operator is $(Pf)_i=qK_{g_{i+1}}f_{i+1}$. Let $B\subset\mathbb R$ have finite measure. Let $h_i(x)$ be the probability that the chain started at $(i,x)$ is in $B$ at some time $\ge0$, and $e=h-Ph$.

* $0\le h\le\sum_kP^k\mathbf 1_B$, so $h\in L^1\cap L^2$.
* Off $B$, $h=Ph$, so $e_i=0$. On $B$, $h=1$ and $e_i=1-(Ph)_i\ge0$.
* Let $c(g)=\sum_i\int e_i$. Since $\int(Ph)_i=q\int h_{i+1}$, $c(g)=(1-q)\sum_i\int h_i$.

The point $x$ is hit if and only if $x\in B-S_k$ for some $k\le\nu$, where $S_k$ is the walk with the variances $g_{i+1},g_{i+2},\dots$. Hence
$$c(g)=(1-q)\sum_i\mathbb E\,\bigl|\textstyle\bigcup_{k\le\nu}(B-S^{(i)}_k)\bigr| .\tag{3}$$

**Proposition 2.** $c(g)\le c(\bar g,\dots,\bar g)$ for every $B$ of finite measure.

*Proof.* Let $\rho$ be the function $h_i$ for equal gaps $\bar g$. It does not depend on $i$, it is in $L^2$, and $\rho=1$ on $B$. Now go back to the gaps $g$. Since $e_i$ is zero off $B$, and $\rho=h_i=1$ on $B$,
$$c(g)=\sum_i\int e_i=\sum_i\langle e_i,\rho\rangle=\sum_i\langle e_i,h_i\rangle,\qquad\text{so}\qquad c(g)=2\sum_i\langle e_i,\rho\rangle-\sum_i\langle e_i,h_i\rangle .$$
Take Fourier transforms. $\hat e_i=\hat h_i-a_{i+1}\hat h_{i+1}$ with $a_i(\xi)=q\,e^{-\xi^2g_i/2}$, and $\bar a(\xi)=q\,e^{-\xi^2\bar g/2}$ is their geometric mean. By Plancherel and Lemma 1 for each $\xi$, with $v_i=\hat h_i(\xi)$ and $w=\hat\rho(\xi)$,
$$c(g)\le\frac n{2\pi}\int(1-\bar a(\xi))|\hat\rho(\xi)|^2d\xi=n\langle\rho,\rho-qK_{\bar g}\rho\rangle .$$
For equal gaps $\rho-qK_{\bar g}\rho$ is the function $e_i$. It is zero off $B$, and $\rho=1$ on $B$. So the right side is $n\int(\rho-qK_{\bar g}\rho)=c(\bar g,\dots,\bar g)$. $\square$

*Proof of Theorem 1.* Let $B=(0,M)$. Let $R_i=\max_{k\le\nu}S^{(i)}_k-\min_{k\le\nu}S^{(i)}_k$. If $R_i<M$ the union in (3) is an interval of length $M+R_i$. Otherwise its length is between $M$ and $M+R_i$. So its mean is $M+\mathbb ER_i+O(\mathbb E[R_i;R_i\ge M])$. By symmetry $\mathbb ER_i=2\,\mathbb EF(g_{i+1},\dots,g_{i+\nu})$. So
$$\frac{c(g)}{1-q}=nM+2\sum_i\mathbb EF(g_{i+1},\dots,g_{i+\nu})+o(1),\qquad M\to\infty .\tag{4}$$
The terms $nM$ are the same for $g$ and for equal gaps. Use Proposition 2 and let $M\to\infty$. $\square$

*Remarks.* (i) The proof uses only that the steps are symmetric with characteristic function $e^{-g_i\lambda(\xi)}$, $\lambda\ge0$. So Proposition 2 holds for every symmetric Lévy process in $\mathbb R^d$ and every $B$ of finite measure, if $K_g$ is read as the semigroup of the process. Theorem 1 holds in $\mathbb R^1$ if also $\mathbb E|X_t|<\infty$. (ii) Theorem 1 holds for every mixture of geometric laws of $\nu$ with $\mathbb E\sqrt\nu<\infty$. (iii) Zero gaps, that is, points counted several times, are allowed in Theorem 2 as well, with the same proof.

## 3. Proof of Theorem 2

**Lemma 3.** Let $P$ be unbounded in both directions, with all gaps at most $G$. Then $\psi_P\le C\sqrt G$, and for $T\ge4G$
$$\Bigl|d_a(T)-\int_0^T\psi_P(a+\theta)\frac{d\theta}{\pi\sqrt{\theta(T-\theta)}}\Bigr|\le\varepsilon_G(T),$$
where $\varepsilon_G(T)\to0$ as $T\to\infty$ depends only on $G$ and $T$.

*Proof.* Let $a+\theta$ be the place of the maximum over $[a,a+T]$. It has the arcsine law. Given $\theta$, the depths below the maximum to the left and to the right are independent meanders of lengths $\theta$ and $T-\theta$ (Denisov). On the first $u$ time units a meander of length $\ell$ has the density $\sqrt{\pi\ell/2}\;\Pr_{R}(T_0>\ell-u)/R$, $R=R(u)$, with respect to Bessel(3), and $\Pr_y(T_0>v)=e(y/\sqrt v)$ with $e(y)=\operatorname{erf}(y/\sqrt2)\le y\sqrt{2/\pi}$. So the density is at most $\sqrt{\ell/(\ell-u)}$.

*Far points do not matter.* Let $\beta(u)$ be the depth on one side. Given the path up to time $H'$, the probability that $\beta<y$ somewhere after $H'$ is at most $\min(1,y/\beta(H'))$. For Bessel(3) this is an equality. For the meander with remaining time $v$ it is $1-e((\beta(H')-y)/\sqrt v)/e(\beta(H')/\sqrt v)$ for $y<\beta(H')$, and $e$ is concave with $e(0)=0$. Also $\mathbb E\beta(H')^{-2}=1/H'$ for Bessel(3), and at most twice that for the meanders used below. So for every $y\ge0$, which may depend on $\beta$, Cauchy and Schwarz give $\mathbb E\min(1,y/\beta(H'))\le(\mathbb Ey^2/H')^{1/2}$ for Bessel(3).

*Near points.* Let $H\ge2H'\ge2G$ and $\theta\in[H,T-H]$. Some point $p$ of $P$ has distance at most $G/2$ from $a+\theta$. Let $y$ be its depth. All points within $H'$ of $a+\theta$ lie in the window. Points of $P$ outside the window enter only $\psi_P$, where the bound for far points covers them. $\mathbb Ey^2\le\frac32G$ for Bessel(3), and at most three times this for the meander, since the joint density is at most $H/(H-H')\le2$. Let $X$ be the least depth over all points and $X'$ the least depth over the points within $H'$. Then $0\le X'-X\le y\,\mathbf 1\{\text{some depth beyond }H'\text{ is less than }y\}$. By Cauchy and Schwarz its mean is at most $(\mathbb Ey^2)^{1/2}(2\,\mathbb E\min(1,y/\beta(H')))^{1/2}$ for the side with the larger value, which is $O(G^{3/4}H'^{-1/4})$, uniformly in $\theta$ and in the pattern. This holds for both laws. The means of $X'$ under the two laws differ by at most $\mathbb E[y|\Delta-1|]\le(\mathbb Ey^2)^{1/2}(\mathbb E|\Delta-1|^2)^{1/2}$, where $\Delta\le1+\eta$ is the joint density, $\eta=H'/(H-H')\le1$. Here $|\Delta-1|\le1$ and $\mathbb E|\Delta-1|=2\,\mathbb E(\Delta-1)^+\le2\eta$. So this is at most $(3\eta G)^{1/2}$, which tends to zero as $H\to\infty$ for fixed $H'$.

*Ends.* If $\theta\notin[H,T-H]$, there is a point within $G$ on the longer side, which has length at least $T/2\ge2G$. So the conditional mean loss is at most $(3\sqrt2\,G)^{1/2}$. These $\theta$ have probability $O(\sqrt{H/T})$. $\square$

*The limit.* For periodic $P$ the function $\psi_P$ is bounded and periodic, and the arcsine density on $[0,T]$ spreads out. So $d_a(T)\to D(P)=$ the mean of $\psi_P$ over a period, for every $a$, uniformly in $a$.

*The lower bound.* Let $t_i$ be the points of $P$ and $m\ge1$. With $a=t_i$ and $T=t_{i+m}-t_i$ this says
$$F(g_{i+1},\dots,g_{i+m})=\sqrt{\tfrac2\pi(t_{i+m}-t_i)}-D(P)+o(1),\qquad m\to\infty .$$
Since $t_{i+m}-t_i=m\bar g+O(1)$, the root is $\sqrt{2m\bar g/\pi}+O(m^{-1/2})$. For equal gaps Spitzer's identity gives $F=\sqrt{\bar g}\sum_{k\le m}(2\pi k)^{-1/2}=\sqrt{2m\bar g/\pi}-\gamma\sqrt{\bar g}+o(1)$. The differences are bounded in $m$. Take $\nu$ geometric and $q\to1$, so $\nu\to\infty$ in probability:
$$\mathbb EF(\bar g,\dots,\bar g)-\frac1n\sum_i\mathbb EF(g_{i+1},\dots,g_{i+\nu})\ \to\ D(P)-\gamma\sqrt{\bar g} .\tag{5}$$
By Theorem 1 the left side is not negative. $\square$

*Proof of (1) and of uniqueness.* Let $E(q)$ be the left side of (5). I show for $q<1$, with $x_i=\xi^2g_i/2-\log q$ and $\bar x$, $\bar a=e^{-\bar x}$ to match,
$$E(q)\ \ge\ \frac1{4\pi}\int\frac{(1+\bar a)^2}{1-\bar a}\Bigl(\tau(\bar x)-\frac1n\sum_i\tau(x_i)\Bigr)\frac{d\xi}{\xi^2}.\tag{6}$$
The integrand is not negative, so (5) and Fatou's lemma give (1) as $q\to1$. If the gaps are not all equal, the integrand in (1) is positive for all $\xi\ne0$, since $\tanh$ is strictly concave.

Let $U(\xi)=\frac12(1+\bar a)^2(\tau(\bar x)-\frac1n\sum\tau(x_i))$. By (2) and (4), $2(1-q)E(q)\ge\limsup_M\frac1{2\pi}\int U|\hat\rho_M|^2d\xi$, with $\rho_M$ the function $\rho$ for $B=(0,M)$. $U$ is bounded, and $U=O(\xi^4)$ at $0$ for $q<1$, so $U/\xi^2$ is integrable. Let $m_\nu=\max_{k\le\nu}S_k$ for equal gaps, $H(x)=\Pr(m_\nu>-x)$ for $x<0$ and $H=1$ for $x>0$. Let $\sigma_M(x)=H(x)+H(M-x)-1$. In $(0,M)$ both $\rho_M$ and $\sigma_M$ are $1$. For $x<0$, $0\le\sigma_M(x)-\rho_M(x)\le\Pr(m_\nu\ge M+|x|)$, since a path that reaches $(0,\infty)$ but not $(0,M)$ reaches $[M,\infty)$. The same holds for $x>M$. So $\|\rho_M-\sigma_M\|_2^2\le2\int_M^\infty\Pr(m_\nu\ge y)dy\to0$. Since $|\hat\sigma_M|^2\le4/\xi^2$, $\int U|\hat\sigma_M|^2$ is bounded in $M$, so $\int U|\hat\rho_M|^2-\int U|\hat\sigma_M|^2\to0$ and $\rho_M$ may be replaced by $\sigma_M$. The derivative of $\sigma_M$ is the law of $-m_\nu$ minus the law of $M+m_\nu$. Let $\chi(\xi)=\mathbb Ee^{i\xi m_\nu}$. Then $\xi^2|\hat\sigma_M|^2=2|\chi|^2$ minus a term $2\,\mathrm{Re}(e^{\pm iM\xi}\chi^2)$, whose integral against $U/\xi^2$ tends to zero by Riemann and Lebesgue. By the Wiener-Hopf factorisation $m_\nu$ and $S_\nu-m_\nu$ are independent, and $S_\nu-m_\nu$ has the law of $-m_\nu$. So $|\chi|^2=\mathbb Ee^{i\xi S_\nu}=(1-q)/(1-\bar a)$. Together $2(1-q)E(q)\ge\frac1{2\pi}\int U\,\frac{2(1-q)}{1-\bar a}\,\frac{d\xi}{\xi^2}$, which is (6). $\square$

## 4. Proof of Theorem 3

Fix $G>0$ and let $P'=P\cup G\mathbb Z$. More points lower $\psi$ and $d_a(T)$. So it is enough to bound $P'$, which has gaps at most $G$ and at most $(r+\frac1G+o(1))N$ points in $[0,N]$. Let $P_N$ have period $N$ and agree with $P'\cup\{0\}$ on $[0,N)$. Its gaps are at most $G$. It has $n_N\le(r+\frac1G+o(1))N$ points per period, so Theorem 2 gives $\frac1N\int_0^N\psi_{P_N}\ge\gamma\sqrt{N/n_N}$. If $s\in[H',N-H']$ with $H'\ge G$, then $P'$ and $P_N$ have the same points in $(s-H',s+H')$, and by the proof of Lemma 3 (far points) $|\psi_{P'}(s)-\psi_{P_N}(s)|\le\delta_G(H')$ with $\delta_G(H')\to0$ as $H'\to\infty$. Both functions are bounded by $C\sqrt G$. Let $N\to\infty$, then $H'\to\infty$:
$$\liminf_N\frac1N\int_0^N\psi_{P'}\ge\gamma\,(r+1/G)^{-1/2}.$$
Let $G\to\infty$. For the second claim average Lemma 3 for $P'$ over $a\in[0,N]$. This gives $\frac1N\int_0^Nd_a(T)da=\frac1N\int_0^N\psi_{P'}+O(\sqrt G\,T/N)+O(\varepsilon_G(T))$. Let $N\to\infty$, $T\to\infty$, $G\to\infty$. $\square$

## 5. Tests

Scripts: [spacing.py](../sim/placement/spacing.py) with output [spacing.txt](../sim/placement/spacing.txt), and [spacing_check.py](../sim/placement/spacing_check.py) with output [spacing_check.txt](../sim/placement/spacing_check.txt). Both use one-dimensional quadrature with errors near rounding (Spitzer's value is met to $6\cdot10^{-14}$ at $m=40$).

*The proof.* Lemma 1 holds in 20000 random cases, up to $10^{-16}$. For 11 patterns the gain in Theorem 1 at $q=0.5$ and $0.99$, and $D(P)-\gamma\sqrt{\bar g}$, are positive and at least the bounds (6) and (1). The bound (1) is between about a quarter and two fifths of the true value. Example, gaps $\frac12,\frac32$: $D(P)-\gamma=0.0288$, bound $0.0099$.

*(A), tested only.* The Hessian of $F$ has an exact formula. Let $i<j$. Rows and columns run over $0,\dots,m$, with $\alpha=0$ for $i=0$ and $\delta=0$ for $j=m$. On the event $X_i=X_j=\max$ let $\alpha,\delta$ be the depth of the outer neighbour of $i$ and of $j$, divided by the gap to it, and $\beta,\beta'$ the same for the inner neighbours. If $q_{ij}$ is the density of the event, then for $j\ge i+2$
$$\frac{\partial^2F}{\partial t_i\partial t_j}=\tfrac14\,q_{ij}\,\mathbb E[(\beta-\alpha)(\beta'-\delta)\mid X_i=X_j=\max],\qquad\sum_j\frac{\partial^2F}{\partial t_i\partial t_j}=0 .$$
For $j=i+1$ the bracket is $\alpha\delta+1/g_j$. Let $\Lambda$ be the least eigenvalue of $-\nabla^2F$ in the gaps after scaling its diagonal to $1$. (A) is $\Lambda\ge0$. For $m=20$ and equal, alternating, geometric, clustered gaps, or one tiny or one large gap, $\Lambda$ is between $0.69$ and $0.73$. Searches found nothing below $0.72$, $0.66$, $0.62$, $0.54$ for $m=3,6,12,24$. For equal gaps $\Lambda=0.70,0.62,0.56,0.51$ at $m=20,50,100,200$. It decreases slowly, and I do not know its limit.

*(B), tested only.* For random patterns with $m=5,10,20$ the mean over the cyclic shifts was always below the value at equal gaps.

## 6. Where (A) and (B) stop

*(A).* If all off-diagonal entries $\partial^2F/\partial t_i\partial t_j$ were at least $0$, then $\nabla^2F$ would be minus the Laplacian of a weighted graph, since the rows sum to zero, and (A) would follow. But they have both signs, already for four equal gaps. *Heuristic for slowly varying gaps:* to first order $F$ is $\sqrt{2T/\pi}-\frac\gamma\pi\int t'(u)^{3/2}(t(T-t))^{-1/2}du$. For fixed $T$ this is concave in the function $t$ exactly because $t(T-t)$ is concave, and near the ends this holds without room to spare. So a proof of (A) has to be sharp there.

*(B).* The proof in section 2 needs one function $\rho$ which is $1$ on $B$ and for which the upper bound is attained at equal gaps. This works since the chain for equal gaps looks the same in both directions of time: the first entry into $B$ and the last exit from $B$ have the same law. With a fixed number of steps they do not, as the state then contains the age of the path. Theorem 1 is an inequality between generating functions in $q$, and single coefficients cannot be read off.

## 7. What it means for uneven menus

The step in the heuristic reduction of issue 5 that was missing, a lower bound for the mean loss at a single knot with an arbitrary menu, is Theorem 3: with at most $r$ points per unit length the mean loss is at least that of equal spacing. It holds for the path seen from its maximum, on average over the place of the maximum. The reduction itself, $\liminf\sqrt r(\varphi_*(r)-C)\ge c$, is proved in [uneven-menus.md](uneven-menus.md), and in Lean on a mesh ([`menu_gap`](../lean/MenuSharp/Gap.lean)). For it one has to show that the excess is, to first order, a sum of single losses with kink weights that are independent of the place of the knot relative to the menu, also for arbitrary menus.

## 8. Lean

Lemma 1 is finite algebra plus concavity of $\tanh$ on $[0,\infty)$. It can also be written with $\frac{1-a}{1+a}$ and $a=e^{-x}$. Order of work:

1. Lemma 1 over `ZMod n`, by completing squares.
2. $h$ as the limit of $h^{(0)}=\mathbf 1_B$, $h^{(k+1)}=\max(\mathbf 1_B,Ph^{(k)})$, with $h\in L^1\cap L^2$ and $e=h-Ph$ supported on $B$. No Markov chain is needed here.
3. Proposition 2 by Plancherel and the Gaussian Fourier transform.
4. The identity (3) for the walk, by Fubini, then $M\to\infty$.
5. Theorem 2 needs Lemma 3, where the meander and Denisov's theorem are the expensive part. For a menu proof it may be cheaper to use Theorem 1 directly in the form it has, or to pass to the limit with the tools already used for `phi_limit`.

Steps 1 to 4 are done, with small changes ([EqualSpacing](../lean/EqualSpacing.lean), about 1000 lines). Step 5 is not started.

*Literature.* Two short web searches found the expansion for equally spaced times (Janssen and van Leeuwaarden 2009) and work on other grids for crossing probabilities, but no statement that equal spacing is best. The referee's search found none either. Nearest: Ritter (1990), the order $n^{-1/2}$ for the best nonadaptive points, to be checked first. Al-Mharmah and Calvin (1996), the best independent random points. Asmussen, Glynn and Pitman (1995), the error for equal spacing. Only summaries were read.
