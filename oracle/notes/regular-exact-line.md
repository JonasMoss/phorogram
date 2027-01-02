# The hindsight grid can be found exactly, on $[0,1]$, $[0,\infty)$ and $\mathbb R$

**Verification status.** The AI-written paper proof has had a second AI reading and awaits human review.

| Result | Verified in Lean |
|---|---|
| Theorem 1 | [Uniform near-tie bound](../lean/RegularSecond/LineRate/Main.lean) with a polynomial remainder on both unbounded domains. The [unit interval bound](../lean/RegularSecond/Gap/Final.lean) covers all positive counts. |
| Theorem 2 | [Integer recovery](../lean/RegularSecond/LineSpline/Main.lean) with $f'\in L^1$ or (T$_{1/2}$) for the plain rule and no extra tail condition for leave-one-out. [Unit interval recovery](../lean/RegularSecond/Other/Recovery.lean) has a polynomial error bound. |
| Proposition 3 | [Even–odd separation](../lean/RegularSecond/Parity/RestSample.lean) at spline spacing $n^{-1/4}$ for both the mean and the observed score discrepancy. |
| Theorem 4 | [Continuous regret](../lean/RegularSecond/Continuous/Main.lean) for $\theta=3/4$ and $\theta=2$ at spacing $c n^{-1/4}$ for every fixed $c>0$. The second case also gives agreement on all but a vanishing fraction of observations. |
| Proposition 5 | [Deterministic polynomial lists](../lean/RegularSecond/Sharp/Lists.lean) in both smoothness classes. |

This note extends [regular-exact.md](regular-exact.md), cited as E1, E2.3 and so on by section. Q1 to Q10 are in [regular-second-order-line.md](regular-second-order-line.md), (F1), (14) and "section 9" in [regular-ranking.md](regular-ranking.md). What is cited and what is not proved is listed in sections 8 and 9.

## 0. Setting and results

$\Omega$ is $[0,1]$, $[0,\infty)$ or $\mathbb R$, and $f\in H^1(\Omega)$ is a density, not uniform. $A=\int f'^2$, $m_0=(An/6)^{1/3}$, $\xi=P_n-P$. A grid is $G=(\mu,b)$ with $\mu=1/h>0$ and edges $(k+b)/\mu$, $k\in\mathbb Z$, so $b\in\mathbb R/\mathbb Z$ is the origin in units of $h$. The point $x$ has the phase $\mu x-b$ mod $1$.
- $[0,1]$: $b=0$ and $\mu=m$ an integer.
- $[0,\infty)$: $b=0$, any $\mu$.
- $\mathbb R$: any $\mu$, and either $b=0$ or any $b$.

$L(G)=\|\hat f_G-f\|^2$, $M=\mathbb EL$, $D=L-M$, $\gamma_n=\|f\|\sqrt{m_0\log m_0}/n$, and
$$s_n=\frac{\sqrt{m_0}}n\asymp n^{-5/6},\qquad d(G,G')=\max\big(|\mu-\mu'|,\|b-b'\|\big),$$
with $\|u\|$ the distance of $u$ to the nearest integer. So $s_n$ is the size of one noise standard deviation, and $s_n/\sqrt{\log n}$ the spacing of the best losses. (S) is $\omega(\delta)=O(\delta^{1/2})$ for the $L^2$ modulus of $f'$. (T$_\theta$) is $\int(\log^+|x|)^\theta f<\infty$.

**Theorem 1 (near ties are neighbours; no (S), no tail condition).** Let $\mathcal G_n$ be any deterministic (Borel) set of grids that contains some $G_n$ with $\mu(G_n)/m_0\to1$. There is $C=C(f)$ such that, uniformly over $0<\eta\le1$ and $n^{-1/8}\le\epsilon\le\frac12$,
$$P\Big(\exists\,G,G'\in\mathcal G_n:\ L(G),L(G')\le\inf_{\mathcal G_n}L+\frac{\eta\,s_n}{\sqrt{\log n}},\ d(G,G')\ge\epsilon\Big)\le C\frac\eta\epsilon+o(1).$$

Special cases.
- *Isolated grids.* If $b=0$ and $\mu$ is an integer for all grids in $\mathcal G_n$, different grids have $d\ge1$. So with $\epsilon=\frac12$: **best and second best loss differ by more than $\eta s_n/\sqrt{\log n}$ except with probability $C\eta+o(1)$.** This holds on the integer menu on $[0,\infty)$ and $\mathbb R$, and on $[0,1]$ it is Theorem A of [regular-exact.md](regular-exact.md) with $o(1)$ in place of the rate.
- *All grids.* Any two grids within $o(s_n/\sqrt{\log n})$ of $\inf L$ have $\mu-\mu'\to0$ and $\|b-b'\|\to0$ in probability.

*The rules.* $g$ is the least squares continuous linear spline on $\Omega$ from the same sample, with knot spacing $\delta\asymp n^{-1/4}$ (part 5 of the line note). Let $\Pi$ be the projection on the splines in $L^2(\Omega)$, $k(x,y)$ its kernel, and $K_G(x,y)$ the average of $k(\cdot,y)$ over the bin of $x$. The **plain** rule and the **leave-one-out** rule minimize
$$\mathcal C(G)=\|\hat f_G\|^2-\frac2{n^2}\sum_{i,j}K_G(X_i,X_j)=\|\hat f_G-g\|^2-\|g\|^2,\qquad\mathcal C^\circ(G)=\|\hat f_G\|^2-\frac2{n^2}\sum_{i\ne j}K_G(X_i,X_j).$$
In $\mathcal C^\circ$ the spline that is averaged over the bin of $X_i$ does not use $X_i$.

**Theorem 2 (exact choice on the menu).** Let (S) hold, and let the menu be $b=0$, $\mu$ an integer in $[n^{1/3}/\log n,\,n^{1/3}\log n]$. Let $\tilde m$ minimize $L$ over the menu.
- (a) The leave-one-out rule has $P(\hat m^\circ=\tilde m)\to1$, with **no tail condition**.
- (b) The plain rule has $P(\hat m=\tilde m)\to1$ if
$$\sup_{|\mu/m_0-1|\le1/2}\int|f-f_G|\,dx=o\big(1/\sqrt{\log n}\big).\tag{L1}$$
The left side of (L1) is $O(1/m_0)$ if $f'\in L^1$, so always on $[0,1]$. And (T$_{1/2}$) implies (L1).

**Proposition 3 (why (L1)).** On $[0,\infty)$ and $\mathbb R$ there is a density $f\in H^1$ with (S) and (T$_\theta$) for all $\theta<\frac12$, and $n_j\to\infty$, along which the deterministic part of $\mathcal C-L$ is larger at even $m$ than at odd $m$ by at least $c\,\frac{\log\log n_j}{\sqrt{\log n_j}}s_{n_j}$, up to $o(s_n/\sqrt{\log n})$, for all but $m_0^{0.51}$ of the integers with $|m-m_0|\le m_0^{3/4+1/100}$. This is larger than the spacing of the best losses. So the proof of (b) fails for this $f$. That the rule itself fails is not proved.

**Theorem 4 (all grids).** Let (S) and (T$_\theta$) hold with some $\theta>\frac14$. Let the infimum of $L$ run over all grids of $\Omega=[0,\infty)$ or $\mathbb R$ (with $b=0$, or with free $b$). Let $\hat G$ minimize $\mathcal C$ or $\mathcal C^\circ$ over the mesh $\mathcal T_n$: $\mu\in n^{-2}\mathbb Z$ in $[n^{1/3}/\log n,n^{1/3}\log n]$, and $b=0$ or $b\in n^{-2}\mathbb Z/\mathbb Z$ (spacing $1/\lceil n^2\rceil$). Then
$$L(\hat G)-\inf L=o_p\big((\log n)^{\kappa(\theta)}\big)\,s_n,\qquad\kappa(\theta)=\max\Big(\frac12-\frac{2\theta}3,\,-\frac\theta4\Big).$$
In particular:
- (T$_{3/4}$): the regret is $o_p(s_n)$, less than one noise standard deviation.
- (T$_2$): the regret is $o_p(s_n/\sqrt{\log n})$. By Theorem 1, $d(\hat G,\tilde G)\to0$ in probability for every $\tilde G$ with $L(\tilde G)\le\inf L+o(s_n/\sqrt{\log n})$. The share of the sample that lies in bins with different indices in $\hat G$ and $\tilde G$ tends to $0$.
- $\int|x|^a f<\infty$ for some $a>0$: there is $c>0$ with $P(L(\hat G)-\inf L>n^{-c}s_n)\to0$ and $P(d(\hat G,\tilde G)>n^{-c})\to0$ for every $\tilde G$ with $L(\tilde G)\le\inf L+n^{-c}s_n$.

So a rule finds the hindsight histogram itself: exactly when the grids are isolated, and up to a vanishing shift when they are not. With (T$_{1/4}$) alone the regret is $o_p(\gamma_n)$ by Q6 and Q10.

**Proposition 5 (some tail condition is needed in Theorem 4).** For every $\theta<\frac16$ there are $f\in H^{3/2}(\Omega)$ with (T$_\theta$) and $c>0$ such that every rule that chooses from a deterministic list of polynomially many grids has $\mathbb E[L(\hat G)-\inf L]\ge n^{-5/6+c}$ for all large $n$. Theorem 1 still holds for this $f$.

## 1. A lemma on clusters of near ties

**Lemma 1.** Let $w$ be standard normal in $\mathbb R^p$, $X_i=\nu_i+w^\top B_iw-\mathrm{tr}B_i$, $i\in\mathcal I$, $|\mathcal I|\le n^{C_0}$, with $B_i$ symmetric and any $\nu_i\in\mathbb R$. Let $\mathcal I$ be divided into cells $\alpha$, each with a symmetric matrix $B_\alpha\in\{B_i:i\in\alpha\}$. Let some pairs of cells be called close. The relation is symmetric, a cell is close to itself, and a cell is close to at most $K$ cells. Let $0<c\le1$ and
$$\mathrm{tr}B_i^2\le1,\qquad\|B_i\|_{op}\le q,\qquad q\log n\le c_1c,$$
$$2\mathrm{tr}B_\alpha^2-2\mathrm{tr}B_\alpha B_i\le\tfrac c8\ (i\in\alpha),\qquad2\mathrm{tr}B_\alpha^2-2\mathrm{tr}B_\alpha B_j\ge c\ (j\in\beta,\ \beta\text{ not close to }\alpha).\tag{1}$$
Here $c_1$ is small and depends on $C_0$. Let $0<\eta\le1$, $n\ge n_0(C_0)$. Then the probability that the maximum is attained in a cell $\alpha$, and a value within $\eta/\sqrt{\log n}$ of it in a cell not close to $\alpha$, is at most $C(K\eta/c+n^{-2})$ with $C=C(C_0)$.

With one index per cell and $K=1$ this is Lemma 1 of [regular-exact.md](regular-exact.md). The new point is in the last step: the events into which we push may overlap, but at most $K$ fold.

*Proof.* Let $\lambda=\sqrt{\log n}$, $\tau=1/\lambda$, $\vartheta=\eta/\lambda$. Let $\mathcal H$ be the event that for all $i,\alpha$
$$|w^\top B_iw-\mathrm{tr}B_i|\le C_1\lambda,\quad|B_iw|^2\le2,\quad|2w^\top B_iB_\alpha w-2\mathrm{tr}B_iB_\alpha|\le\tfrac c{16}.$$
$\mathbb E|B_iw|^2\le1$. The forms $|B_iw|^2$ and $w^\top B_iB_\alpha w$ (symmetrized) have Hilbert-Schmidt norm at most $q$ and operator norm at most $q^2$. By the chaos tail their deviations are at most $C(q\lambda+q^2\lambda^2)$ off an event of probability $n^{-2C_0-2}$. So $P(\mathcal H^c)\le Cn^{-2}$ for $C_1$ large and $c_1$ small.

*Flow.* $\phi_s=\phi_s^\alpha(w)=e^{sB_\alpha}w$, $0\le s\le\tau$. For $w\in\mathcal H$, $\phi_s-w=EB_\alpha w$ with $E=\int_0^se^{rB_\alpha}dr$, $\|E\|\le2$. So $|\phi_s-w|\le3$ and $|B_\alpha(\phi_s-w)|\le3q$, $|B_i(\phi_s-w)|\le3q$, and
$$\frac d{ds}X_i(\phi_s)=2(B_i\phi_s)\cdot(B_\alpha\phi_s)=2(B_iw)\cdot(B_\alpha w)+O(q)=2\mathrm{tr}B_iB_\alpha+e,\qquad|e|\le\tfrac c8.$$
By (1), for $w\in\mathcal H$, $s\le\tau$, $i\in\alpha$ and $j$ in a cell not close to $\alpha$,
$$\frac d{ds}(X_i-X_j)(\phi_s)\ge c-\tfrac c8-\tfrac{2c}8\ge\tfrac c2.\tag{2}$$

*Density.* Let $Z=w^\top B_\alpha w-\mathrm{tr}B_\alpha$. As in E1, $P(\phi_s(E))=\mathbb E[1_E\exp(-\int_0^sZ(\phi_r)dr)]$. On $\mathcal H$ $Z\le C_1\lambda$, and $Z$ grows at speed at most $3$. As $s\lambda\le1$,
$$P(\phi^\alpha_s(E))\ge c_2P(E),\qquad E\subset\mathcal H,\ 0\le s\le\tau.\tag{3}$$

*Conclusion.* Let $Y_\alpha=\max_{i\in\alpha}X_i$, and $G_\alpha=Y_\alpha-\max Y_\beta$ over the $\beta$ not close to $\alpha$ ($G_\alpha=\infty$ if there are none). Let $E_\alpha=\mathcal H\cap\{0\le G_\alpha\le\vartheta\}$ and $\mathcal A_\alpha=\{G_\alpha>0\}$. If $w\in E_\alpha$ and $0\le s_1<s_2\le\tau$, apply (2) from $s_1$ to $s_2$ with $i$ the index that attains $Y_\alpha$ at time $s_1$. So $G_\alpha(\phi_{s_2})\ge G_\alpha(\phi_{s_1})+\frac c2(s_2-s_1)$. Hence $\phi_s(E_\alpha)\subset\mathcal A_\alpha$ for $0<s\le\tau$, and for fixed $w'$ the set $\{s\in(0,\tau]:\phi_{-s}(w')\in E_\alpha\}$ has length at most $2\vartheta/c$. With (3) and Fubini
$$c_2\tau P(E_\alpha)\le\int_0^\tau P(\phi_s(E_\alpha))ds\le\frac{2\vartheta}cP(\mathcal A_\alpha).$$
*Overlap.* If $\mathcal A_\alpha$ and $\mathcal A_\beta$ both occur, then $\alpha$ and $\beta$ are close, since otherwise $Y_\alpha>Y_\beta>Y_\alpha$. So all cells $\alpha$ for which $\mathcal A_\alpha$ occurs are close to one of them, and there are at most $K$. So $\sum_\alpha P(\mathcal A_\alpha)\le K$ and $\sum_\alpha P(E_\alpha)\le\frac{2K\vartheta}{c_2c\tau}=CK\eta/c$. The event of the lemma lies in $\mathcal H^c\cup\bigcup E_\alpha$. $\square$

## 2. Separation of grids

Let $I\subset\Omega$ be a fixed compact interval with $\int_If^2>0$. On $[0,1]$ take $I=[0,1]$.

**Lemma 2.** There is $c_I>0$ with
$$\Psi(t,b):=\int_If^2(x)\,\|tx-b\|\,dx\ \ge\ c_I\min\big(1,|t|+\|b\|\big)\qquad(t\in\mathbb R,\ b\in\mathbb R/\mathbb Z).$$

*Proof.* $\{f\ne0\}\cap I$ contains an interval $I'$. If $\Psi(t,b)=0$ then $tx-b\in\mathbb Z$ on $I'$, so $t=0$ and $b=0$. $\Psi$ is continuous. By the Riemann-Lebesgue lemma for $f^21_I$ and the Fourier series of $\|\cdot\|$, $\Psi\to\frac14\int_If^2$ as $|t|\to\infty$, uniformly in $b$. So $\Psi$ is bounded below on $\{|t|+\|b\|\ge r\}$ for each $r>0$. For small $r$ and $|t|+\|b\|\le r$, with $b\in(-\frac12,\frac12]$, $\|tx-b\|=|tx-b|$ on $I$, and $(t,b)\mapsto\int_If^2|tx-b|dx$ is a norm on $\mathbb R^2$. $\square$

For grids with $\mu,\mu'\ge\frac12m_0$ let $t=\mu'-\mu$, and let $B(x),B'(x)$ be the bins that contain $x$. As in E2.3, with $\varphi=\{\mu x-b\}$, $\varphi'=\{\mu'x-b'\}$,
$$1-\mu|B(x)\cap B'(x)|\ \ge\ \|tx-(b'-b)\|-C\tfrac{|t|}{m_0},\qquad\int_If^2\big(1-\mu|B\cap B'|\big)dx\ \le\ C\big(|t|+\|b'-b\|+m_0^{-1}\big).\tag{4}$$
The second bound does not hold for each $x$, since $x$ can lie between two matched edges. It holds for the integral: let $\bar b$ be the representative of $b'-b$ in $(-\frac12,\frac12]$. The $k$th edges of the two grids in $I$, numbered with $\bar b$, differ by at most $\frac C\mu(|t|+|\bar b|)$. If this is less than $\frac1{4\mu}$, then the $x\in I$ for which $B(x)$ and $B'(x)$ have different numbers fill a share $C(|t|+|\bar b|)$ of $I$ up to $O(1/m_0)$, and for the other $x$ $1-\mu|B\cap B'|\le C(|t|+|\bar b|)$. Otherwise the right side exceeds $\int_If^2$ for $C$ large.

## 3. Proof of Theorem 1

**3.1. Localization.** *For each $\kappa>0$ there is $c>0$ with $P(\exists G\in\mathcal G_n:|\mu/m_0-1|>\kappa,\ L(G)\le\inf_{\mathcal G_n}L+cm_0/n)\to0$.* This is Q4 (on $[0,1]$, Lemma 1(ii) of [regular-formula.md](regular-formula.md)). Q4 shows: for each $\eta'>0$, with probability tending to $1$, all grids with $n^{-1/3}/\log n\le h\le n^{-1/3}\log n$ have $L(G)\ge\|f-f_G\|^2+\frac{1-2\eta'}{nh}$, and all others have $L(G)\ge2\inf M$. By Q1 $\|f-f_G\|^2=\frac{Ah^2}{12}(1+o(1))$ on the first set. For small $\eta'$ the sum exceeds $\inf M+2cm_0/n$ if $|\mu/m_0-1|>\kappa$. Finally $L(G_n)\le\inf M+o_p(m_0/n)$, since $M(G_n)=(1+o(1))\inf M$ and $\mathrm{Var}L(G_n)=O(m_0/n^2)$. No tail condition is used.

Fix a small $\kappa\le\frac14$ and consider only grids with $|\mu/m_0-1|\le\kappa$. All bounds below are uniform over these grids.

**3.2. Everything outside $I$ is frozen.** Let $N$ be the number of observations in $I$, and $\mathcal F$ the $\sigma$-field of $N$ and all observations outside $I$. Given $\mathcal F$, the observations in $I$ are $N$ independent draws from the density $\bar f=f/P(I)$ on $I$. Let $q_B=P(B)/P(I)$. Call a bin inner if it lies in $I$. At most two bins meet both $I$ and its complement in intervals. We have
$$L(G)=\|f-f_G\|^2+\frac1{n^2h}\sum_B(N_B-nP(B))^2 .$$
- Bins outside $I$ give an $\mathcal F$-measurable term.
- The at most two bins across the boundary give $O(\log n/n)$ whp, since $|N_B-nP(B)|\le C\sqrt{nh\log n}$ for all intervals of length $h\le2/m_0$ whp.
- For inner bins $N_B-nP(B)=(N_B-Nq_B)+(N-nP(I))q_B$. The square of the second part is $\mathcal F$-measurable. The cross term is
$$\frac{2(N-nP(I))}{n^2}\sum_{B\text{ inner}}\frac{q_B}h(N_B-Nq_B)=O\Big(\frac{\log n}n\Big)\quad\text{whp},$$
by Bernstein for the sum of $N$ centered variables bounded by $C$, on a mesh as in 3.3.

So whp, for all $G$ at once,
$$L(G)=\nu(G)+S(G)+O\Big(\frac{\log n}n\Big),\qquad S(G)=\frac1{n^2h}\sum_{B\text{ inner}}(N_B-Nq_B)^2,\tag{5}$$
with $\nu(G)$ $\mathcal F$-measurable. **The tail, the bias and the far noise are all in $\nu$, about which Lemma 1 asks nothing.** This is why no tail condition and no (S) appear.

*On the menu* this is exact at the boundary: the integers are edges of every grid, so $I=[j,j+1]$ has no bins across its ends.

**3.3. Mesh and normal version.** Let $\mathcal I$ be the grids of a mesh of spacing $n^{-2}$ in $\mu$ and $b$ (only $b=0$ if the origin is fixed), with $|\mu/m_0-1|\le\kappa$. Give each $G$ to a nearest $i=i(G)$ in the mesh. Edges in $I$ of $G$ and $i(G)$ differ by $O(n^{-7/3})$. The $O(m_0)$ slabs of this width around the edges of one mesh grid have total probability $O(n^{-2})$. So the probability that they hold $6$ or more observations is $O(n^{-6})$. There are $O(n^{13/3})$ mesh grids. So with probability tending to $1$ at most $5$ observations change bins in $I$ for every $G$, and
$$|S(G)-S(i(G))|\le\frac C{n^2h}\Big(\sqrt{nh\log n}+\frac1h\,n^{-4/3}\sqrt{nh\log n}\Big)+\frac{C\log n}n\le\frac{C\log n}n .$$
The last term is for the at most two bins that are inner for only one of the two grids.

Given $\mathcal F$ and $|N-nP(I)|\le C\sqrt{n\log n}$, KMT for the $N$ inner observations gives a Brownian bridge $\mathcal B$ with
$$S(i)=\frac N{n^2h}\sum_{B\text{ inner}}\beta_B^2+O\Big(\frac{\log^{3/2}n}n\Big)\quad\text{for all }i\in\mathcal I\text{ whp},$$
$\beta_B$ the increment of $\mathcal B\circ\bar F$ over $B$, as in (4) of E2.2: there are $O(1/h)$ inner bins, and each contributes $\frac C{n^2h}\log n\sqrt{nh\log n}$. Note that this needs a compact $I$. On an infinite set of bins it would fail.

The sum is $w^\top A_iw$ with $w$ a finite standard normal vector and, as in E2.2,
$$\|A_i\|_{op}\le\frac Cn,\qquad\mathrm{tr}A_iA_{i'}=\frac{\mu\mu'}{n^2}\Big(\frac N{nP(I)}\Big)^2\Big[\int_If^2(x)|B_i(x)\cap B_{i'}(x)|dx+O(h^{3/2})\Big].\tag{6}$$
(The oscillation of $f$ on a bin is $O(h^{1/2})$, the bins that are not inner cost $O(h^2)$, and the correction for the bridge $O(h^2)$ inside the bracket.)

**3.4. End.** Let $\sigma^2=2\int_If^2\cdot m_0/n^2$ and $B_i=-A_i/\sigma$. By (6) $\mathrm{tr}B_i^2\le1$ for large $n$, and $\|B_i\|_{op}\le Cm_0^{-1/2}$. By (4) and (6), for $t=\mu'-\mu$ and any $i,i'$,
$$2\mathrm{tr}B_i^2-2\mathrm{tr}B_iB_{i'}\ \ge\ c\Big[\Psi(t,b'-b)-C\tfrac{|t|}{m_0}-Cm_0^{-1/2}\Big],\qquad\le C\Big[|t|+\|b'-b\|+m_0^{-1/2}\Big].$$
Here $\frac{\mu'}\mu=1+O(\frac{|t|}{m_0})$ was used, and for the right side that $I$ is bounded. By Lemma 2, for $\kappa$ small and $d(i,i')\ge\epsilon/8\ge n^{-1/8}/8$, the first bracket is at least $\frac{c_I}2\min(1,|t|+\|b'-b\|)$: if $|t|\le1$ then $C\frac{|t|}{m_0}$ is a vanishing part of $|t|$, if $|t|>1$ then $C\frac{|t|}{m_0}\le2C\kappa$, and $m_0^{-1/2}\asymp n^{-1/6}\ll\epsilon$. So the left side is at least $c:=c_3\epsilon$.

Divide the $(\mu,b)$ set into squares of side $\zeta\epsilon$ with $\zeta$ small, so that the upper bound above is at most $c/8$ within a square. Call two squares close if they contain points with $d\le\epsilon/8$. Then $K\le C\zeta^{-2}$, free of $n$ and $\epsilon$. For indices in squares that are not close, $d>\epsilon/8$. So (1) holds, and $q\log n\le Cm_0^{-1/2}\log n\ll c$.

Let $\nu_i=\sup\{-\nu(G):G\in\mathcal G_n,\,i(G)=i\}$ and drop the $i$ with no such $G$. By 3.2 and 3.3
$$\sup_{G\in\mathcal G_n,\,i(G)=i}(-L(G))=\nu_i-\frac N{n^2h}\sum\beta_B^2+O\Big(\frac{\log^{3/2}n}n\Big).$$
So up to constants and this error it is $\sigma X_i$ with $X_i$ as in Lemma 1, given $\mathcal F$. Let $G,G'$ be as in the theorem. Then $i(G),i(G')$ have values within $\frac\eta{\sqrt{\log n}}s_n+C\frac{\log^{3/2}n}n$ of the maximum, and one of them has $d\ge\frac\epsilon2-n^{-2}$ from the index at which the maximum is attained. For $\zeta$ small it lies in a square that is not close. Lemma 1 with $\eta$ replaced by $C(\eta+n^{-1/6}\log^2n)$ gives the bound $C\frac{\eta+n^{-1/6}\log^2n}\epsilon+Cn^{-2}$ given $\mathcal F$, off an $\mathcal F$-event of small probability. As $\epsilon\ge n^{-1/8}$ the second part is $o(1)$. Integrate over $\mathcal F$. $\square$

*Measurability.* $\nu(G)$ is jointly Borel in $G$ and the data, so $\nu_i$ is measurable for the completed $\sigma$-field.

**Lean proof.** [LineGap.uniform_gap](../lean/RegularSecond/LineRate/Main.lean) gives $C(\eta/\epsilon+n^{-1/400})$ uniformly over both tolerances in Theorem 1. It uses outer probability and allows arbitrary deterministic moving families. Even the sample size threshold can be made independent of the family once a reference grid stays in a sufficiently small fixed relative window about $m_0$.
- *Resampling in place of conditioning.* Redraw the observations in one unit interval. All else stays.
- *Lemma 2 by pairs.* Compare $x$ with $x+s$. No Riemann-Lebesgue and no compactness.
- *[Localization](../lean/RegularSecond/LineRate/Far.lean).* A simultaneous lower bound on noise excludes distant grids. A variance bound controls the loss at one reference grid.
- *[Countable approximation](../lean/RegularSecond/LineRate/Countable.lean).* Almost surely every grid in the search can be approximated from a countable subset of the family with the sample bin indices preserved.

## 4. The error of the criterion

$\langle\hat f_G,F\rangle=P_nF_G$. Let $e_0=\Pi f-f$, $\phi_l$ an orthonormal basis of the splines, $\psi_l=\phi_l-(\phi_l)_G$, $F^\circ=F-PF$, and
$$a(G)=\langle f-f_G,e_0-(e_0)_G\rangle,\qquad T^\circ_G=\frac1{n(n-1)}\sum_{i\ne j}\kappa(X_i,X_j),\quad\kappa(x,y)=\sum_l\psi_l^\circ(x)\phi_l^\circ(y).$$

**4.1. Identity.** Expand the U-statistic with kernel $K_G$ in its mean $\langle f_G,\Pi f\rangle$, its linear parts $\xi((\Pi f)_G)$, $\xi(\Pi f_G)$ and its degenerate part, whose kernel is $\sum_l(\phi_l)_G^\circ(x)\phi_l^\circ(y)$. Subtract $\langle\hat f_G,f\rangle=\langle f_G,f\rangle+\xi(f_G)$, and use $(\phi_l)_G=\phi_l-\psi_l$. With $c_n$ free of $G$,
$$\mathcal C^\circ(G)=L(G)+c_n+2a(G)+2\xi\big(e_0-(e_0)_G\big)+2\xi\big(\Pi(f-f_G)\big)+2T^\circ_G+\frac2nU(K_G),\tag{7}$$
where $U(K_G)$ is the U-statistic itself. $\frac2nU(K_G)$ is a constant plus $O(\frac{h^2}n+n^{-3/2}\sqrt{\log n})$ whp on lists of polynomial size. This is the sum of the terms on the right of (6') in E3, except that the diagonal of $T_G$ is gone. The plain rule has $\mathcal C=\mathcal C^\circ-\frac2{n^2}\sum_iK_G(X_i,X_i)$.

**4.2. Random part.** *For $f\in H^1(\Omega)$ and a deterministic list of polynomially many grids, whp for all with $\mu\asymp m_0$*
$$|\xi(e_0-(e_0)_G)|+|\xi(\Pi(f-f_G))|+|T_G^\circ|\le C\sqrt{\log n}\,(n^{-23/24}+n^{-11/12}+n^{-5/6}\|e_0'\|).$$
*For $n^{1/3}/\log n\le\mu\le n^{1/3}\log n$ the sum is $o(h^2+\frac1{nh})$.*

This is E3.1. The bounds there do not contain the length of $\Omega$: Bernstein uses only $L^2$ and sup norms, (14) holds cell by cell, and $\sum_l\phi_l(x)^2\le C/\delta$, $\sum_l\psi_l(x)^2\le Ch^2/\delta^3$ follow from (14) by duality. The Hilbert-Schmidt norm with weight $f(x)f(y)$ is at most $(\|f\|_\infty\sup_x\int\kappa_0(x,y)^2dy)^{1/2}$, with $\kappa_0=\sum\psi_l(x)\phi_l(y)$. Centering subtracts $\sum_lP\psi_l\,\phi_l=\Pi(f-f_G)$, $\sum_l\psi_lP\phi_l=\Pi f-(\Pi f)_G$ and a constant, which are smaller. The mean $\mathbb ET_m$ of E3.1 does not occur, as $\mathbb ET^\circ_G=0$.

**4.3. The diagonal (plain rule only).** Let $\tau_G(x)=k(x,x)-K_G(x,x)$. $\frac1{n^2}\sum K_G(X_i,X_i)$ is $\frac1{n^2}\sum k(X_i,X_i)$, free of $G$, minus $\frac1{n^2}\sum\tau_G(X_i)$. By Cauchy-Schwarz $|\tau_G|\le Ch/\delta^2$. So the fluctuation of the last sum is $O(n^{-3/2}\frac h{\delta^2}\sqrt{\log n})=O(n^{-4/3}\sqrt{\log n})$. Its mean satisfies
$$\frac1n\Big|\int f\tau_G\Big|\le\frac Cn\Big[\frac{h^2}{\delta^3}+\frac h{\delta^2}\int|f-f_G|\Big].\tag{8}$$
*Proof.* On a bin $B$, by symmetry in $x$ and $y$,
$$\int_B\tau_G=\frac1{2h}\iint_{B^2}\sum_l(\phi_l(x)-\phi_l(y))^2dxdy\le\frac{h^3}2\sup_x\sum_l\phi_l'(x)^2\le\frac{Ch^3}{\delta^3}.$$
Multiply by the value of $f_G$ on $B$ and sum: $\sum_Bh f_G=1$. For $f-f_G$ use the bound on $|\tau_G|$. $\square$

The first term is $O(n^{-11/12})$. The second is at most $Cn^{-5/6}\int|f-f_G|$. **E3.1 bounded it by a sum over the $K$ cells of $[0,1]$. On an unbounded domain there are infinitely many cells, and the $L^1$ norm of $f-f_G$ is what is left.** If $f'\in L^1$ it is at most $h\|f'\|_1$. In general, for $R=n^{1/3}$ and $\mu\asymp m_0$,
$$\int|f-f_G|\le h\int_{|x|\le R}|f'|+2P(|X|>R-h)\le Ch\sqrt R+2P(|X|>\tfrac12n^{1/3}),\tag{9}$$
so (T$_\theta$) gives $o((\log n)^{-\theta})$, and (T$_{1/2}$) gives (L1).

**4.4. Deterministic part under (S).** The formulas of E3.2 are sums over bins of $L^2$ norms, so they hold on $\Omega$ and for every grid. With $u=f'$, $v=e_0'$, $\|v\|\le C\omega(\delta)$, $\|u-u_G\|\le Ch^{1/2}$ and $\mathsf b(s)=\frac12\{s\}(1-\{s\})-\frac1{12}$,
$$a(G)=\frac{h^2}{12}\langle f',e_0'\rangle+h^2\int u_G\,(v-v_G)\,\mathsf b(\mu x-b)\,dx+O(n^{-23/24}).\tag{10}$$
Also $\|v-v_G\|\le Ch^{1/2}$ by section 9. So always $|a(G)-\frac{h^2}{12}\langle f',e_0'\rangle|\le Cn^{-5/6}$ for $\mu\asymp m_0$. Let $k_\mu=\mu-m_0$, $\mathcal W=\{|k_\mu|\le m_0^{3/4+1/100}\}$. As in (9') of E3.4, for the grids of a polynomial list with $|k_\mu|\le m_0/2$, and with $c_n'$ free of $G$,
$$|\mathcal C-L-c_n'|\le Cn^{-9/8}|k_\mu|+Cn^{-5/6},\tag{11}$$
for both rules, and the error is $o(M(G))$ relative to $M(G)+M(G_n)$ on the menu or mesh.

**4.5. Exceptional integers, on the menu.** *There is a deterministic $\mathcal J\subset\mathcal W\cap\mathbb Z$ with $|\mathcal J|\le Cn^{1/6}\log^2n$ such that for $b=0$ and $\mu=m\in\mathcal W\cap\mathbb Z\setminus\mathcal J$ the integral in (10) is $O(n^{-5/24})$. No tail condition.*

Let $u_*$ be the averages of $u$ over dyadic cells of length $2^{-r}\in[\frac\delta2,\delta]$. As in E3.2, E3.3 the integral is $\int u_*v\,\mathsf b(mx)dx+O(n^{-1/4})$. Let $\psi=u_*v$ and fold: $\bar\psi(x)=\sum_{i\in\mathbb Z}\psi(x+i)$ on $[0,1]$. **As $m$ and $i$ are integers, $\mathsf b(m(x+i))=\mathsf b(mx)$, so $\int_\Omega\psi\,\mathsf b(mx)=\int_0^1\bar\psi\,\mathsf b(mx)$**, and Bessel's inequality on $[0,1]$ applies as in E3.3: $\sum_m|\int_0^1\bar\psi\,\mathsf b(mx)|^2\le C\|\bar\psi\|^2$. It remains to bound
$$\|\bar\psi\|\le\sum_i\|\psi\|_{L^2(i,i+1)}\le\sum_i\|u_*\|_{L^\infty(i,i+1)}\|v\|_{L^2(i,i+1)}\le\Big(\sum_i\|u_*\|^2_{L^\infty(i,i+1)}\Big)^{1/2}\|v\| .$$
Let $u_j$ be the averages over dyadic cells of length $2^{-j}$. $u_{j+1}-u_j$ is constant on cells of length $2^{-j-1}$, so
$$\sum_i\|u_{j+1}-u_j\|^2_{L^\infty(i,i+1)}\le2^{j+1}\|u_{j+1}-u_j\|^2\le C2^{j+1}\omega(2^{-j})^2\le C.$$
By Minkowski in $\ell^2$ over the $O(\log n)$ levels, $(\sum_i\|u_*\|^2_{L^\infty(i,i+1)})^{1/2}\le C\log n$. So $\|\bar\psi\|^2\le Cn^{-1/4}\log^2n$, and the integral exceeds $n^{-5/24}$ for at most $Cn^{5/12-1/4}\log^2n$ integers. $\square$ On $[0,1]$ $\bar\psi=\psi$.

**4.6. Exceptional grids, continuous $\mu$ and any $b$.** Let $R=n^{1/300}$ and $U_R=(\int_{|x|>R/2}f'^2)^{1/2}$. *There is a set $\mathcal J'$ of at most $Cn^{1/6+1/300}\log^2n$ unit intervals $[j,j+1)$ in $\mathcal W$ such that for every grid with $\mu\in\mathcal W\setminus\bigcup\mathcal J'$ the integral in (10) is $O(n^{-5/24}+U_Rn^{-1/6})$.*

*Far part.* The bins that are not in $[-R,R]$ give at most $\|u_G1_{|x|>R-2h}\|\,\|v-v_G\|\le CU_Rn^{-1/6}$. This is free of the phases.

*Near part.* In the bins in $[-R,R]$ replace $v-v_G$ by $v$ and $u_G$ by $u_*$ as before, and then add the ends of $[-R,R]$. These are in two bins, and $|u_*|\le C\log n$, so the cost is $Ch^{1/2}\log n\|v\|=O(n^{-7/24}\log n)$. Let $\psi=u_*v1_{[-R,R]}$, $\hat\psi(y)=\int\psi e^{2\pi ixy}dx$. By the Fourier series of $\mathsf b$, for every $b$,
$$\Big|\int\psi\,\mathsf b(\mu x-b)dx\Big|\le\frac1{4\pi^2}\sum_{j\ne0}\frac1{j^2}|\hat\psi(j\mu)| .$$
For $Q(\mu)=\hat\psi(j\mu)$ and a unit interval $U$, $\sup_U|Q|^2\le\int_U|Q|^2+2\int_U|Q||Q'|$. By Plancherel $\int|Q|^2=\|\psi\|^2/|j|$ and $\int|Q'|^2=|j|\,\|2\pi x\psi\|^2\le C|j|R^2\|\psi\|^2$. So
$$\sum_U\sup_{\mu\in U}|\hat\psi(j\mu)|^2\le CR\|\psi\|^2\le CRn^{-1/4}\log^2n,$$
and by Cauchy-Schwarz over $j$ the same for $\sum_U\sup_{U,b}|\int\psi\,\mathsf b(\mu x-b)|^2$. So the supremum exceeds $n^{-5/24}$ on at most $CRn^{1/6}\log^2n$ intervals. $\square$

**4.7. Far slope is controlled by far mass.** *Under (S), $U_R\le CP(|X|>R/2)^{1/4}$. For $f\in H^1$, $F_R:=(\int_{|x|>R/2}f^2)^{1/2}\le CP(|X|>R/2)^{2/3}$.*

*Proof.* One side of the origin is enough, say $J=(R/2,\infty)$. Let $p,F,U$ be the mass, the $L^2$ norm of $f$ and that of $f'$ on $J$. For $x\in J$ $f(x)^2\le2FU$. So $F^2\le p\sqrt{2FU}$, that is $F\le Cp^{2/3}U^{1/3}$. Let $0<t\le1$ and $u_t(x)=\frac1t\int_0^tf'(x+r)dr=\frac{f(x+t)-f(x)}t$. Then $U\le\omega(t)+\|u_t\|_{L^2(J)}\le Ct^{1/2}+\frac2tF$. With $t=p^{1/2}$: $U\le Cp^{1/4}+Cp^{1/6}U^{1/3}$. Take $\Lambda$ with $C\Lambda^{-2/3}\le\frac12$. Either $U\le\Lambda p^{1/4}$, or $p^{1/6}U^{1/3}\le\Lambda^{-2/3}U$ and then $U\le2Cp^{1/4}$. $\square$

## 5. Proof of Theorem 2

**5.1. Few grids do not contain the minimizer.** *Let $\mathcal S$ be a deterministic set of grids with $\mu\in\mathcal W$, covered by $m_0^{a+o(1)}$ sets of $d$-diameter $1$, $a<\frac34$ fixed. Let $\mathcal S$ belong to a list of polynomially many grids, or let (T$_{1/4}$) hold. Then $\inf_{\mathcal S}L\ge\inf M-(\sqrt{4a/3}+o_p(1))\gamma_n$.*

This is Q6, with the number of covering sets $m_0^{a+o(1)}$ in place of $C_\epsilon w$: by (0) of [regular-formula.md](regular-formula.md) $\sigma\sqrt{2a\log m_0}=\sqrt{4a/3}\,\gamma_n$. The average that is removed there is taken over a cover of all of $\mathcal W$. It is $O_p(s_n)=o_p(\gamma_n)$. The bins beyond $n^C$ need Q3, hence (T$_{1/4}$), only if $\mathcal S$ is not part of such a list.

**5.2. Localization.** By (11) and Q4, both $\hat m$ and $\tilde m$ are in $\mathcal W$ with probability tending to $1$, as in E4.1: for $|k|\le m_0/2$ outside $\mathcal W$, Q1 under (S) gives $M(m)-\inf M\ge c\frac{k^2}{m_0n}-Cs_n$, and $|D|\le C\gamma_n$ on the menu by Q2.

**5.3. End.** By Q7, which uses only integers $\mu$, $b=0$ and no tail condition, $L(\tilde m)\le\inf M-(1-o_p(1))\gamma_n$. As $|\mathcal J|\le m_0^{0.51}$ and $\sqrt{\frac43\cdot0.51}<0.83$, 5.1 gives $\tilde m\notin\mathcal J$. By (11) on $\mathcal W$, $L(\hat m)\le L(\tilde m)+Cn^{-5/6}=L(\tilde m)+o(\gamma_n)$, so $\hat m\notin\mathcal J$. Now both are in $\mathcal W\setminus\mathcal J$. By (7), 4.2, 4.5 and $|h^2-h_0^2||\langle f',e_0'\rangle|\le Cn^{-7/8+1/300}$ (as in E3.4), whp
$$L(\hat m)-L(\tilde m)\le Cn^{-7/8+1/100}+Cn^{-5/6}\sup_{|\mu/m_0-1|\le1/2}\int|f-f_G|,$$
where the last term is there only for the plain rule. The right side is $o(s_n/\sqrt{\log n})$. By Theorem 1 for $\mathcal G_n$ the menu and $\epsilon=\frac12$, $P(\hat m\ne\tilde m)\le C\eta+o(1)$ for every $\eta>0$. $\square$

On $[0,1]$, $\tilde m$ is also the minimizer over all $m\ge1$, by E2.1. So Theorem B of [regular-exact.md](regular-exact.md) without a rate is the case $\Omega=[0,1]$ of (b).

*Proved in Lean* ([exact_choice_line](../lean/RegularSecond/LineSpline/Main.lean)). Simplifications there:
- *The kernel exists by Riesz.* The square integrable splines are a closed subspace of $L^2(\Omega)$ with bounded point evaluations. No inverse of an infinite matrix is needed.
- *Few integers.* The upper bound for the noise over few integers (5.1) cuts at bins that expect $m_0^{5/4}$ observations. Heavier bins go through the normal approximation, lighter ones through the one-sided tail. No tail condition.
- *The least loss.* Every $T$th integer within $m_0^{3/4}$ of $m_0$ gives a loss at most $\inf M-(1-o(1))\gamma_n$, without the formula.
- *Exceptional integers.* One coarse mesh in place of dyadic levels gives at most $m_0^{13/20}$ of them.
- *(L1).* $f-f_G$ has integral $0$ on each bin, so its $L^1$ norm is twice the integral of its positive part, which is at most $f$. This handles the tail in (9).

## 6. Proof of Theorem 4 and Proposition 5

**6.1. Far noise.** *Let $\theta>\frac14$, $R=n^{1/300}$, and let $D_{far}(G)$ be the part of $D(G)$ from bins with left edge outside $[-R,R]$. With $\epsilon_n=\mathbb E[(\log|X|)^\theta;|X|>R/2]\to0$ and some $c=c(\theta)>0$, whp for all grids with $\mu\asymp m_0$*
$$D_{far}(G)\ge-\big[C\epsilon_n^{2/3}(\log n)^{1/2-2\theta/3}+n^{-c}\big]s_n .$$
*For the grids of a polynomial list $|D_{far}|$ has the same bound.*

*Proof.* The second claim is Q2 with 4.7: $C\sqrt{\log n}F_Rs_n+O(n^{-1}\log^2n)$, and $P(|X|>R/2)\le C\epsilon_n(\log n)^{-\theta}$. For the first we use the proof of Q3 with shells $R^{2^k}<|x|\le R^{2^{k+1}}$, $s_k=2^k\log n$, up to the first $s_k\ge n^{2/3-c'}$, with $c'>0$ so small that $(\frac23-c')\theta>\frac16$. The lists for shell $k$ have $e^{Cs_k}$ members. Let $Q_k$ be the mass and $A_k$ the energy of shell $k$, so $Q_k\le Cs_k^{-\theta}\epsilon_n$.
- *Main terms.* Q3 bounds them by $C(\log n)^{1/3}(s_k^{1/4}Q_k)^{2/3}A_k^{1/6}s_n\le C(\log n)^{1/3}s_k^{1/6-2\theta/3}\epsilon_n^{2/3}s_n$. For $\theta>\frac14$ the sum over $k$ is geometric, and at most $C(\log n)^{1/2-2\theta/3}\epsilon_n^{2/3}s_n$. (At $\theta=\frac14$ the number of shells enters. This is the second factor $(\log n)^{1/6}$ in Q3.)
- *Second terms:* $Cn^{-7/6}(s_kQ_k)^{1/2}\le n^{-5/6-c}$.
- *Third terms:* $Cn^{-5/3}\big[n^{1/3}\sqrt{\log n}(s_k/\log n)^{3/4}+s_k\big]\le n^{-5/6-c}$, since $s_k\le2n^{2/3-c'}$. The loss from the mesh, $\frac C{n^2h}(\sqrt{nhs_k}+s_k)$, is $O(n^{-1})$.
- *Beyond the last shell* the mass is at most $Cn^{-(2/3-c')\theta}\le n^{-1/6-c}$ (whp also for $P$ alone, which is all that is needed), and $-D\le\text{mass}/(nh)\le n^{-5/6-c}$. $\square$

If $\int|x|^af<\infty$, then $Q_k\le Ce^{-c s_k}$ and $\epsilon_n$ may be replaced by $n^{-c}$. So then $D_{far}(G)\ge-n^{-c}s_n$.

**6.2. The mesh loses little.** *With probability tending to $1$, for every grid $G$ with $\mu\in\mathcal W$ the nearest $G'\in\mathcal T_n$ has $L(G')\le L(G)+\varrho_ns_n$, $\varrho_n=o((\log n)^{\kappa(\theta)})$.*

*Near noise.* Edges in $[-2R,2R]$ move by at most $CRn^{-7/3}$. The slabs around the edges of $G'$ in $[-2R,2R]$ have probability at most $\sum_BCRn^{-7/3}\sup_Bf\le CRn^{-7/3}\mu(1+h\int_{|x|\le3R}|f'|)\le CRn^{-2}$. As in 3.3, whp at most $6$ observations change bins, for all $G$ at once, and $D-D_{far}$ changes by $O(n^{-1}\log n)$. (A bin whose left edge crosses $\pm R$ costs $O(n^{-1}\log n)$ also.)

*Far noise.* By 6.1 $D_{far}(G')-D_{far}(G)\le C\epsilon_n^{2/3}(\log n)^{1/2-2\theta/3}s_n+n^{-c}s_n$: one term is bounded above on the list $\mathcal T_n$, the other below for all grids.

*Variance.* $\frac1{nh}$ changes by $O(n^{-3})$, and $\frac1n\|f_G\|^2$ by $O(h^2/n)$.

*Bias.* By E3.2 with $u$ in place of $v$,
$$\|f-f_G\|^2=\frac{h^2}{12}\|f'\|^2+2h^2\int u_G(u-u_G)\,\mathsf b(\mu x-b)dx+O(h^3).\tag{12}$$
(The terms with two factors $u-u_G$ are $O(h^2\omega(h)^2)=O(h^3)=O(\frac1n)$.) The bins outside $[-R,R]$ contribute at most $Ch^2U_Rh^{1/2}\le CU_Rs_n$ to the integral, and $U_R\le CP(|X|>R/2)^{1/4}=o((\log n)^{-\theta/4})$ by 4.7. The bins in $[-R,R]$ contribute to $\|f-f_G\|^2$ a quantity that moves by $O(n^{-1}\log^2n)$ when $G$ is replaced by $G'$: there $\|f-f_G\|^2=\int f^2-\sum_B\mu P(B)^2$, and each of the $O(R\mu)$ values $P(B)=O(h)$ changes by $O(Rn^{-7/3})$, in total $O(\mu\cdot R\mu\cdot h\cdot Rn^{-7/3})=O(R^2n^{-2})$. If a bin crosses the ends of $[-R,R]$, this costs $h^2\int_Bf'^2=O(h^3\log^2n)$ by (F1). $\square$

**6.3. End.** Let $\tilde G$ be any grid with $L(\tilde G)\le\inf L+\frac1n$. By 6.1 and Q2, $D\ge-C\gamma_n$ for all grids with $\mu\asymp m_0$. With Q1 and Q4, $\mu(\tilde G)\in\mathcal W$ (up to replacing $\frac1{100}$ by $\frac1{200}$, so that also its neighbour is in $\mathcal W$). Let $\tilde G'$ be its neighbour in $\mathcal T_n$. By 6.2 $L(\tilde G')\le\inf L+\varrho_ns_n+\frac1n$. As in 5.2, $\mu(\hat G)\in\mathcal W$.

The mesh grids in $\mathcal W$ with $\mu\in\bigcup\mathcal J'$ are covered by $Cn^{1/6+1/300}\log^2n\le m_0^{0.52}$ sets of diameter $1$. By 5.1 for the list $\mathcal T_n$ their losses are at least $\inf M-0.85\gamma_n$. By Q7 $\inf L\le\inf M-(1-o_p(1))\gamma_n$. As $\kappa(\theta)<\frac13$ for $\theta>\frac14$, $\varrho_ns_n=o(\gamma_n)$, so $\tilde G'$ is not among them. By (11) $L(\hat G)\le L(\tilde G')+Cn^{-5/6}$, so $\hat G$ is not among them. Off $\mathcal J'$, by (7), 4.2, 4.3, (9) and 4.6, whp for both rules
$$|\mathcal C-L-c_n'|\le C\big[n^{-1/30}+U_R+P(|X|>\tfrac12n^{1/3})\big]s_n=o\big((\log n)^{-\theta/4}\big)s_n .$$
Here $n^{-7/8+1/300}\le n^{-1/30}n^{-5/6}$. With $\mathcal C(\hat G)\le\mathcal C(\tilde G')$ the bound on the regret follows. If $\int|x|^af<\infty$ every term is at most $n^{-c}s_n$.

*Distance.* For $\theta=2$, $\kappa=-\frac12$. So $\hat G$ and $\tilde G$ are both within $o_p(s_n/\sqrt{\log n})$ of $\inf L$, and Theorem 1 gives $d(\hat G,\tilde G)\to0$ in probability. If $\int|x|^af<\infty$, take $\eta=n^{-c}\sqrt{\log n}$ and $\epsilon=n^{-c/2}$, $c\le\frac14$, in Theorem 1.

*Shares.* Let $d(\hat G,\tilde G)\le d_n\to0$, $d_n$ deterministic. For $|x|\le\varrho$ the two bin indices of $x$ can differ only if $\hat\mu x-\hat b$ is within $(\varrho+1)d_n$ of an integer (choose the representatives of $b$ next to each other). For fixed $\varrho$ and one grid this set has probability $O_\varrho(d_n)$. By Bernstein over the list $\mathcal T_n$ its empirical probability is $O_\varrho(d_n)+O(\sqrt{\log n/n})$. So the share of misplaced observations is at most $P_n(|X|>\varrho)+o_p(1)$. Let $\varrho\to\infty$. $\square$

**Lean proof for $\theta=3/4$ and $\theta=2$.** On both domains, [the search](../lean/RegularSecond/Continuous/Menu.lean) uses $\mu=1/h$ and $b=a/h$ on the $n^{-2}$ mesh, with $a=0$ when anchored. [The plain score](../lean/RegularSecond/Continuous/Score.lean) includes the common $\|g\|^2$ term. The leave-one-out score omits the diagonal and keeps the $n^2$ denominator. [Continuous.exists_selector](../lean/RegularSecond/Continuous/Main.lean) gives kernels and minimizers for all sufficiently large samples.

1. [Rounding](../lean/RegularSecond/Continuous/Round.lean) controls the loss change using the bias estimate, the near noise and the two one-sided bounds on the far noise. [Continuous.mesh_comparator](../lean/RegularSecond/Continuous/Oracle.lean) starts from a grid arbitrarily close to the infimum. Attainment over the continuous family is unnecessary.
2. Grids at [exceptional frequencies](../lean/RegularSecond/Continuous/Exception.lean) have loss at least $3m_0/(2n)-0.96\gamma_n$ in the central window, while continuous hindsight costs at most $3m_0/(2n)-0.99\gamma_n$, with probability tending to one. [Continuous.tracking](../lean/RegularSecond/Continuous/Select.lean) shows that the coarse score error is small enough to exclude these frequencies and the finer error bound applies to both the comparator and the selected grid.
3. [Continuous.mesh_regret](../lean/RegularSecond/Continuous/Select.lean) applies simultaneously to every minimizer of either score. [Continuous.noise_regret and Continuous.gap_regret](../lean/RegularSecond/Continuous/Main.lean) express the two rates in units of $s_n$ and $s_n/\sqrt{\log n}$. The proof allows the choice of score and tie-breaking to depend on the same sample.

**Agreement.** [Continuous.share_of_regret](../lean/RegularSecond/Continuous/Share.lean) gives both conclusions for any two random grids with $o_p(s_n/\sqrt{\log n})$ excess loss. Under $H^1$ alone, for any fixed $\epsilon>0$, the probability of finding *any* pair within $\eta$ gap units of hindsight with distance or disagreement fraction at least $\epsilon$ is at most $C_\epsilon(\eta+n^{-1/400})$. Bin indices are compared after aligning phase representatives. With (S) and (T$_2$), [Continuous.agreement](../lean/RegularSecond/Continuous/Main.lean) applies this to the selected grid and any random grid within $o_p(s_n/\sqrt{\log n})$ of continuous hindsight. The full $\kappa(\theta)$ formula and the polynomial improvement under a positive absolute moment remain paper results.

**6.4. Proposition 5.** Let $f$ be the density of Q9 in $H^{3/2}$, so $\Gamma_n=\inf M-\mathbb E\inf L\ge n^{-5/6+c}$. By Q2 and Q4, off an event of probability $n^{-1}$ every grid $G$ of the given list has $L(G)\ge\inf M-C\gamma_n$. As $L\ge0$, $\mathbb EL(\hat G)\ge\inf M-C\gamma_n-n^{-1}\inf M$. Subtract. $\square$ (In $H^1$ the same holds for all $\theta<\frac14$.)

## 7. Proof of Proposition 3

Let $f_0$ be a smooth density with compact support, $\psi$ a smooth symmetric density on $[-\frac12,\frac12]$, $w_j=\zeta n_j^{-1/3}$ with a small fixed $\zeta$, $\pi_j=\frac{\log\log n_j}{\sqrt{\log n_j}}$, $N_j=\lceil\pi_j^2w_j^{-4}\rceil$ and
$$f=\Big(1-\sum_j\pi_j\Big)f_0+\sum_j\frac{\pi_j}{N_j}\sum_{l=1}^{N_j}\frac1{w_j}\psi\Big(\frac{x-\frac12-i_{j,l}}{w_j}\Big),$$
with different positive integers $i_{j,l}$ to the right of the support of $f_0$, taken in increasing order. Let $n_j$ grow so fast that $\sum\pi_j\le\frac12$, $\sum_{i>j}\pi_i\le\pi_j/j$, and more as needed. Let the knots be the multiples of $\delta=1/K$ with $K=\lceil c\,n^{1/4}\rceil$, and choose $n_j$ with $K$ even.

- *(S).* Stage $j$ of $f'$ has squared norm $C\pi_j^2/(N_jw_j^3)\le Cw_j$, and its derivative has squared norm $\le C/w_j$. So its modulus is at most $C\min(w_j,t^2/w_j)^{1/2}$. The sum over $j$ is $O(t^{1/2})$, since the $w_j$ decrease at least geometrically.
- *(T$_\theta$), $\theta<\frac12$.* The positions in stage $j$ are at most $CN_j$, so $\int(\log^+|x|)^\theta f\le C+C\sum\pi_j(\log n_j)^\theta<\infty$ for fast $n_j$.
- *The diagonal.* All pieces of stage $j$ have their center at a knot. The center is an edge of the grid $m$ if $m$ is even, and the center of a bin if $m$ is odd. Far from the end of $\Omega$, up to exponentially small terms, $k(x,y)=\frac{\sqrt3}\delta\sum_{i,l}N_i(x)N_l(y)r^{|i-l|}$ with $r=\sqrt3-2$ and $N_i$ the hat functions. So at $x=z+hs$, $y=z+hs'$ near a knot $z$
$$k(x,y)=\frac1\delta\Big[\sqrt3-c_1\frac h\delta(|s|+|s'|)+O\big(\tfrac{h^2}{\delta^2}\big)\Big],\qquad c_1=\sqrt3(1-r)=2.196,$$
$$\tau_m(x)=\frac{h}{\delta^2}\Big[c_1\big(\overline{|s'|}-|s|\big)+O\big(\tfrac h\delta\big)\Big],\qquad\overline{|s'|}=\tfrac12\ (m\text{ even}),\quad\tfrac14\ (m\text{ odd}),$$
where the bar is the mean over the bin. So stage $j$ makes $\frac1n\int f\tau_m$ larger at even $m$ by $\frac{c_1}4\pi_j\frac h{n\delta^2}(1+o(1))\ge c\pi_js_n$. The stages $i<j$ and $f_0$ are a fixed function with $f'\in L^1$, so they give $O_j(n^{-11/12})$ by (8). The stages $i>j$ give at most $C\frac{\pi_j}js_n$. By 4.3 $\mathcal C$ contains $+\frac2n\int f\tau_m$, and by 4.2 and 4.5 all else in $\mathcal C-L-c_n'$ is $O(n^{-7/8+1/100})$ off $\mathcal J$. $\square$

**Lean proof.** [Parity.proposition_three](../lean/RegularSecond/Parity/Main.lean) gives the stated lower bound on the [mean centered score minus loss](../lean/RegularSecond/Parity/RestMean.lean) at spacing $n^{-1/4}$, simultaneously for both domains. The [construction](../lean/RegularSecond/Parity/Cloud.lean) uses $n_j^8$ disjoint bumps of radius at most $1/n_j$ in each stage. The log moment fails at $1/2$. The [diagonal itself](../lean/RegularSecond/Parity/Diagonal.lean) separates all even and odd counts within one percent of $m_0$. For the full deterministic part the [remainder bound](../lean/RegularSecond/Parity/Rest.lean) leaves at most $m_0^{0.51}$ exceptions in the stated window. [Both parities survive](../lean/RegularSecond/Parity/Window.lean) removal of the exceptions. [Parity.proposition_three_sample](../lean/RegularSecond/Parity/RestSample.lean) proves the same separation for the observed plain score minus loss, with probability tending to one along the same subsequence. The difference is at least $c\log\log n$ gap units. This leaves the identity of the winning count open.

## 8. What is cited, what is fragile

*Cited.* KMT for $N$ observations in a compact interval. The chaos tail (Hanson-Wright), Bernstein, Giné-Latała-Zinn (in Q2 and 4.2). From the notes: Q1 to Q4, Q6, Q7, Q9, E1 (change of variables), E2.1, E3.1, E3.2, E4.1, (14), section 9 ($\|v\|\le C\omega(\delta)$, $\|v-v_G\|\le Ch^{1/2}$). See the [formal results](regular-second-order-lean.md) for the coverage of the line arguments.

*Fragile.*
- 6.1 rests on the shells of Q3, which have been refereed by AI only. It is the only place where the exponent $\frac12-\frac{2\theta}3$ comes from.
- 5.1 uses Q6 for a set of grids that is not an interval. Q6 uses only the number of covering sets.
- The formal bound in section 3 gives a polynomial probability remainder once the density-dependent threshold for localization is reached.

*Theorems 1 and 2 do not use Q3.* For Lean they need: Lemma 1 (the discrete times of E1 work as before, and the bound $\sum P(\mathcal A_\alpha)\le K$ replaces disjointness), the conditioning in 3.2, and on the menu nothing at the ends of $I=[j,j+1]$. There $\bar f$ is a density in $H^1[j,j+1]$ (it may be uniform), and [gap_forms](../lean/RegularSecond/Gap/Main.lean) with $\nu$ the frozen part applies as it stands.

## 9. What is open

- *Sharp tail conditions.* (T$_2$) is sufficient for $d(\hat G,\tilde G)\to0$. It is not known to be necessary. It comes from $U_R$ in 4.6 and 6.2, that is from waves of $f'$ near frequency $m_0$ in far pieces. (T$_{3/4}$) for a regret $o_p(s_n)$ is also only sufficient. Between $\frac16$ and $\frac14$ nothing is claimed under (S).
- *Whether the plain rule fails on the menu in Proposition 3.* The shift between the even and the odd integers is much larger than the spacing of the best losses. To conclude one needs an upper bound of order $s_n/\sqrt{\log n}$ for the difference of the minima of $L$ over even and over odd $m$, which is not proved here.
- *The true order of the regret in Theorem 4.* For bounded support the proof gives $n^{-5/6-c}$ with a small $c$. Near its minimum $L$ is a rough function of $\mu$ (its increments over a distance $t$ have standard deviation of order $\sqrt t\,s_n$), so the best $\mu$ is probably determined up to $O(1/\log n)$ at level $s_n/\sqrt{\log n}$. Theorem 1 gives only $O(\eta)$ at level $\eta s_n/\sqrt{\log n}$.
- *Minimizing the criterion over all grids instead of a mesh.* The far random terms in 4.2 were bounded only on lists.
- *Rates* in Theorem 2.

## 10. Checks

Scripts in [exact-line](../sim/regular/exact-line/). In the tables $V=2\|f\|^2m_0/n^2$, so $\sqrt V$ is one noise standard deviation. The counts are Poisson on a lattice of $2^{18}$ cells, divided by their sum. The search is over $|\mu-m_0|\le2.5m_0^{3/4}$ (at most $0.6m_0$), not the whole menu. So the tables test sections 2 to 6 and not the localization.

[exact_line.py menu](../sim/regular/exact-line/exact_line.py) ([output](../sim/regular/exact-line/menu.txt)): origin $0$, integer $\mu$. Share of samples with exactly the hindsight grid, and mean regret over $\sqrt V$. 400, 320 and 60 samples for $m_0=30,100,300$.

| density | $m_0$ | $n$ | plain, $\delta=2n^{-1/4}$ | leave-one-out, $\delta=2n^{-1/4}$ | plain, $\delta=n^{-1/4}$ | leave-one-out, $\delta=n^{-1/4}$ |
|---|---|---|---|---|---|---|
| normal, $\mathbb R$ | 30 | 1.1e6 | 0.52, 0.161 | 0.57, 0.131 | 0.06, 1.150 | 0.15, 0.749 |
| | 100 | 4.3e7 | 0.66, 0.067 | 0.68, 0.054 | 0.15, 0.720 | 0.29, 0.404 |
| | 300 | 1.1e9 | 0.72, 0.032 | 0.73, 0.030 | 0.32, 0.370 | 0.43, 0.172 |
| Laplace, $\mathbb R$ | 30 | 6.5e5 | 0.62, 0.090 | 0.67, 0.071 | 0.13, 0.774 | 0.26, 0.480 |
| | 100 | 2.4e7 | 0.70, 0.046 | 0.69, 0.045 | 0.25, 0.429 | 0.35, 0.267 |
| | 300 | 6.5e8 | 0.77, 0.023 | 0.80, 0.021 | 0.42, 0.275 | 0.57, 0.150 |
| exponential, $[0,\infty)$ | 30 | 3.2e5 | 0.67, 0.055 | 0.67, 0.059 | 0.27, 0.423 | 0.36, 0.321 |
| | 100 | 1.2e7 | 0.77, 0.031 | 0.77, 0.030 | 0.38, 0.250 | 0.42, 0.198 |
| | 300 | 3.2e8 | 0.90, 0.009 | 0.88, 0.010 | 0.50, 0.139 | 0.65, 0.065 |

The shares grow with $n$, slowly. The constant in $\delta$ matters a lot, since $h/\delta\asymp n^{-1/12}$ is hardly small. Leaving one out helps most where $\delta$ is too small.

The gap law of Theorem 1 in the same runs: $P(\mathrm{gap}\le\eta\sqrt V/\sqrt{\log n})/\eta$ is between $0.60$ and $1.03$ for $\eta=0.1,0.25,0.5$ in all nine rows.

[exact_line.py cont](../sim/regular/exact-line/exact_line.py) ([output](../sim/regular/exact-line/cont.txt)): $\mu$ in steps of $0.05$, on $\mathbb R$ with 16 origins. (This mesh is much coarser than $\mathcal T_n$.) "Ties" is the probability that a grid at distance $d\ge\epsilon$ from the best one is within $\eta\sqrt V/\sqrt{\log n}$ of it, divided by $\eta$, for $\eta=0.1,0.25,0.5$. "Near" is the share of samples with $|\hat\mu-\tilde\mu|<\frac12$ and $\|\hat b-\tilde b\|\le\frac14$. The rule is the plain one with $\delta=2n^{-1/4}$. 160 and 80 samples.

| density | $m_0$ | ties, $\epsilon=\frac14$ | ties, $\epsilon=\frac12$ | near | regret$/\sqrt V$ |
|---|---|---|---|---|---|
| normal, free origin | 30 | 1.25, 1.12, 1.08 | 1.06, 0.98, 0.98 | 0.36 | 0.262 |
| | 100 | 1.50, 1.00, 0.80 | 1.50, 1.00, 0.80 | 0.47 | 0.126 |
| Laplace, free origin | 30 | 1.75, 1.45, 1.16 | 1.62, 1.35, 1.12 | 0.40 | 0.209 |
| | 100 | 1.38, 1.05, 0.98 | 1.25, 1.00, 0.95 | 0.56 | 0.086 |
| exponential, origin 0 | 30 | 1.25, 1.35, 1.09 | 1.19, 1.23, 1.04 | 0.64 | 0.079 |
| | 100 | 0.75, 0.90, 0.95 | 0.62, 0.85, 0.90 | 0.69 | 0.050 |

So the law of Theorem 1 is linear in $\eta$ also for continuous $\mu$ and free origin, with a constant that hardly depends on $\epsilon$. The rule is often still in another cluster at these $n$, but the regret is a small and falling part of $\sqrt V$.

[identity.py](../sim/regular/exact-line/identity.py): $c_n$ in (7) agrees over four grids with different origins to $2\cdot10^{-16}$.

[checks.py](../sim/regular/exact-line/checks.py): the diagonal term of Proposition 3 for a piece of width $h/16$ at a knot, times $\delta^2/h$: $1.074$ for even and $0.526$ for odd $m$ ($K=100$, $m=2000,2001$), against $\frac{c_1}2=1.098$ and $\frac{c_1}4=0.549$ for a point. And $\Psi(t,b)/\min(1,|t|+\|b\|)\ge0.070$ for the normal density on $[-2,2]$ and $\ge0.086$ for the exponential on $[0,2]$, over a mesh with $t\le60$.
