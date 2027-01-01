# Hindsight at second order: one formula for all of $H^1[0,1]$

**Lean status.** Lean proves [Theorem 1](../lean/RegularSecond/Formula/Main.lean), [Theorem 2 and Corollary (a)](../lean/RegularSecond/Values/Main.lean), [the modulus and Sobolev bounds in (b)](../lean/RegularSecond/Modulus/Main.lean), [part (c)](../lean/RegularSecond/Noise/Main.lean) and [the subsequential zero example in (d)](../lean/RegularSecond/Counter/Unit.lean) using a variant of P6. The proof of Theorem 2 in Lean is the simpler one in 6.0. This paper argument has had a second AI reading but no human review. Notation follows [regular-second-order.md](regular-second-order.md). Section 7 lists the cited results.

## 0. Setting and results

$f\in H^1[0,1]$ is a nonuniform density, $A=\int f'^2>0$, $m_0=(An/6)^{1/3}$, $D_m=L(m)-M(m)$,
$$\gamma_n=\frac{\|f\|\sqrt{m_0\log m_0}}n,\qquad V=\frac{2\|f\|^2m_0}{n^2},\qquad N_n(t)=\#\{m\ge1:M(m)\le\inf M+t\gamma_n\},$$
$$\Phi_n=\sup_{t\ge0}\Big[\sqrt{\tfrac43\,\tfrac{\log^+N_n(t)}{\log m_0}}-t\Big].$$
So
$$\frac{\gamma_n^2}{2\cdot V/3}=\tfrac34\log m_0.\tag{0}$$
$C$ denotes constants that depend on $f$ only. "Whp" means off an event of probability at most $Cn^{-1}$.

**Theorem 1.** For every nonuniform density $f\in H^1[0,1]$
$$\mathbb E\Big|\frac{\inf_mM(m)-\inf_mL(m)}{\gamma_n}-\Phi_n\Big|\to0 .$$
In particular $\Gamma_n/\gamma_n=\Phi_n+o(1)$, and $(\inf M-\inf L)/\gamma_n=\Phi_n+o_p(1)$.

The separate Lean theorem [variance_unit](../lean/RegularSecond/Variance/Unit.lean) gives $\mathrm{Var}(\inf_m L(m))=O(m_0/n^2)$. Thus the realized gain divided by $\gamma_n$ differs from its expectation by $o_{L^2}(1)$. Together with Theorem 1 this also gives convergence to $\Phi_n$ in mean square.

**Corollary.**
- (a) $0\le\liminf\Gamma_n/\gamma_n\le\limsup\Gamma_n/\gamma_n\le2/\sqrt3$.
- (b) If $\omega(\delta)=O(\delta^\alpha)$ for some $0<\alpha\le\frac12$, then $\limsup\Gamma_n/\gamma_n\le\sqrt{\frac43(1-\frac\alpha2)}$. For $f\in H^s$, $1<s\le\frac32$, this is $\sqrt{\frac23(3-s)}$.
- (c) Under (S), $\Gamma_n/\gamma_n\to1$.
- (d) For the density of P6, $\Gamma_{n_j}/\gamma_{n_j}\to0$.

**Theorem 2.** There is one density $f\in H^1[0,1]$ with $f\ge\frac12$ for which the set of limit points of $\Gamma_n/\gamma_n$ is exactly $[0,2/\sqrt3]$.

So the constant $2/\sqrt3$ is sharp in $H^1$.

## 1. The risk

Exactly, with $E(m)=\|f-f_m\|^2$ and $m\sum p_i^2=\|f_m\|^2=\|f\|^2-E(m)$,
$$M(m)=\frac{m-\|f_m\|^2}n+E(m).\tag{1}$$

**(1a)** $m^2E(m)\to A/12$. This is P1: on a bin write $f-f_m=\bar u(x-c)+\rho$ with $\bar u$ the mean slope. By Poincaré $\|\rho\|\le\omega(1/m)/(\pi m)$, so
$$\Big|E(m)-\frac A{12m^2}\Big|\le\frac C{m^2}\big(\omega(1/m)+\omega(1/m)^2\big),\tag{2}$$
and $\omega(\delta)\to0$ by continuity of translations in $L^2$.

**(1b)** $E(m)\ge c/m^2$ for all $m\ge1$, $c>0$. Indeed $E(m)>0$, as a continuous function that is constant on each bin is constant. For large $m$ use (1a).

With $g(u)=u+\frac1{2u^2}$, whose only minimum on $(0,\infty)$ is $g(1)=\frac32$, (1a) gives
$$M(um_0)=\frac{m_0}n\big(g(u)+o(1)\big)\quad\text{uniformly for }u\text{ in compact subsets of }(0,\infty).\tag{3}$$
By (1b) and $M(m)\ge(m-\|f\|^2)/n$, for every $\epsilon>0$ there are $c_\epsilon>0$ and $\epsilon'>0$ with, for large $n$,
$$M(m)\ge\inf M+c_\epsilon\frac{m_0}n\ \ \text{if }|m/m_0-1|>\epsilon,\qquad M(m)\ge2\inf M\ \ \text{if }m\notin[\epsilon'm_0,m_0/\epsilon'].\tag{4}$$

**(1c) Large $t$ is irrelevant.** If $M(m)\le\inf M+t\gamma_n$ then $m\le Cm_0(1+t)$. So $\log^+N_n(t)\le\log m_0+\log(C(1+t))$, and the bracket in $\Phi_n$ is negative for $t\ge2$ and large $n$. At $t=0$ it is $\ge0$, since $\inf M$ is attained. So $\Phi_n$ is the supremum over $[0,2]$, and $0\le\Phi_n\le2/\sqrt3+o(1)$.

## 2. Gaussian noise, for all $m\ge1$

Let $X_i=(P_n-P)(I_i)$ for the bins $I_i$ of the grid $m$. Then $D_m=m\sum X_i^2-\mathbb E[\cdot]$. Let $W$ be white noise on $[0,1]$ with intensity $f$, so $W(I)\sim N(0,P(I))$, independent for disjoint $I$. Put
$$G_m=\frac mn\sum_i\big(W(I_i)^2-P(I_i)\big).$$

**Lemma 1.** On a suitable probability space, whp:
- (i) $|D_m-G_m|\le C\log^3n/n$ and $|G_m|\le C(\sqrt{m\log n}+\log n)/n$ for all $m\le n^{1/3}\log n$.
- (ii) For each fixed $\epsilon>0$ and $n\ge n(\epsilon)$, $L(m)>\inf M$ for all $m\ge1$ with $|m/m_0-1|>\epsilon$.

Also
$$\mathrm{Var}D_m\le\frac{2m\|f\|^2}{n^2}+\frac{4\|f\|_\infty^2}{n^3}\ \text{ for all }m.$$

*Proof.* *(i), and a cruder bound for larger $m$.* By KMT there is a Brownian bridge $B$ with $\sup|F_n-F-n^{-1/2}B(F)|\le C\log n/n$ whp. Let $Y_i=n^{-1/2}\Delta_iB(F)$. So $|X_i-Y_i|\le C\log n/n$. By Gaussian tails and a union bound, whp $|Y_i|\le C\sqrt{\log n/(nm)}$ for all $i\le m\le n$. Hence for $m\le n/\log^4n$
$$\Big|m\sum X_i^2-m\sum Y_i^2\Big|\le Cm^2\frac{\log n}n\Big(\sqrt{\frac{\log n}{nm}}+\frac{\log n}n\Big)\le C\frac mn\Big(\sqrt{\frac{m\log^3n}n}+\frac{m\log^2n}n\Big).$$
For $m\le n^{1/3}\log n$ this is $\le C\log^3n/n$. For $m\le n/\log^4n$ it is $\le C\frac mn(\log n)^{-1/2}$. The two sums have the same mean $\frac mn\sum p_i(1-p_i)$. Write $B(F)$ increments as $W(I_i)-p_iW([0,1])$. Then
$$m\sum Y_i^2=\frac1n\Big[m\sum W(I_i)^2-2W([0,1])\int f_m\,dW+W([0,1])^2\|f_m\|^2\Big].$$
As $\mathrm{Var}\int f_mdW\le\|f\|_\infty^2$, the last two terms are $O(\log n/n)$ whp for all $m\le n$ at once. This also bounds the difference of the means. So
$$|D_m-G_m|\le C\log^3n/n\ (m\le n^{1/3}\log n),\qquad|D_m-G_m|\le\frac{C}{\sqrt{\log n}}\frac mn+\frac{C\log n}n\ (m\le n/\log^4n).$$
$G_m=w^\top A_mw-\mathrm{tr}A_m$ with $w$ standard normal. $A_m$ is block diagonal with one block of rank one per bin, so
$$2\|A_m\|_{HS}^2=\mathrm{Var}G_m=\frac{2m}{n^2}\|f_m\|^2,\qquad\|A_m\|_{op}\le\frac{\|f\|_\infty}n.\tag{5}$$
The Laurent-Massart inequality at level $3\log n$ gives $|G_m|\le C(\sqrt{m\log n}+\log n)/n$ for all $m\le n$ whp. This proves (i).

*(ii), $m\le n^{1/3}\log n$.* By (i) $|D_m|\le C(\sqrt{m\log n}+\log^3n)/n$. For $m\le m_0/\epsilon'$ this is $o(m_0/n)$, and (4) suffices. For $m\ge m_0/\epsilon'$ it is $o(m/n)$. There $M(m)\ge2\inf M$ and $M(m)\ge m/(2n)$, so $L(m)\ge M(m)(1-o(1))>\inf M$.

*(ii), $n^{1/3}\log n\le m\le n/\log^4n$.* Here $|D_m|=o(m/n)$, so $L(m)\ge\frac m{2n}\ge\frac12n^{-2/3}\log n>\inf M$.

*(ii), $m\ge n/\log^4n$.* Let $k=\lceil\sqrt n\rceil$ and $\varphi=\hat f_k-f_k$. By the bounds above, whp $\|\varphi\|^2=\frac{k-\|f_k\|^2}n+D_k\ge\frac k{2n}$, and $\|\varphi\|_\infty=k\max|X_i|\le C\sqrt{k\log n/n}$. As $\varphi$ is constant on the bins of the grid $k$, $(P_n-P)\varphi=\|\varphi\|^2$. So, with $\varphi_m$ the bin averages of $\varphi$ on the grid $m$,
$$\langle\hat f_m-f_m,\varphi\rangle=(P_n-P)\varphi_m=\|\varphi\|^2+(P_n-P)(\varphi_m-\varphi).$$
$\varphi_m-\varphi$ vanishes except on the at most $k$ bins of the grid $m$ that contain a jump of $\varphi$. Such a bin has length at most $\log^4n/n$, so it is covered by two intervals of a fixed mesh of $O(n)$ intervals of that length. By Chernoff's bound and a union over the mesh, whp $P_n(I)+P(I)\le C\log^4n/n$ for all these bins and all $m\ge n/\log^4n$ at once. So
$$|(P_n-P)(\varphi_m-\varphi)|\le k\cdot2\|\varphi\|_\infty\cdot\frac{C\log^4n}n\le C\frac kn\sqrt{\frac kn}\,\log^5n=o(\|\varphi\|^2).$$
By Cauchy-Schwarz $\|\hat f_m-f_m\|\ge(1-o(1))\|\varphi\|$. Hence $L(m)\ge\|\hat f_m-f_m\|^2\ge\frac14n^{-1/2}>\inf M$.

*Variance.* With $k_m(x,y)=\sum_i(1_{I_i}(x)-p_i)(1_{I_i}(y)-p_i)$, $D_m=\frac m{n^2}\big[\sum_{a\ne b}k_m(X_a,X_b)+\sum_a(k_m(X_a,X_a)-\mathbb E)\big]$. The two parts are uncorrelated. The first has variance $2n(n-1)\mathbb Ek_m(X,X')^2\le2n^2\sum p_i^2$ in the bracket. In the second $k_m(x,x)=1-2p_{i(x)}+\sum p_j^2$ has variance at most $4\max p_i^2\le4\|f\|_\infty^2/m^2$. $\square$

**The window.** By (4) and Lemma 1(ii), diagonally in $\epsilon$, there are $\epsilon_n\to0$, $\epsilon_n\ge m_0^{-1/4}$, such that for $\mathcal W=\{m:|m-m_0|\le\epsilon_nm_0\}$
$$\{m:M(m)\le\inf M+3\gamma_n\}\subset\mathcal W,\qquad P\big(\exists m\notin\mathcal W:L(m)\le\inf M\big)\to0.\tag{6}$$
$\mathcal W$ is deterministic and $|\mathcal W|\le m_0$ for large $n$.

## 3. Covariances on $\mathcal W$

**Lemma 2.** Let $T_n=\lceil\log m_0\rceil$. Uniformly over $m,m'\in\mathcal W$:
$$\mathrm{Var}G_m=V(1+o(1)),\qquad\mathrm{Cov}(G_m,G_{m'})=\tfrac23V+o(V)\ \text{ if }|m-m'|\ge T_n.$$

*Proof.* The first claim is (5) and $\|f_m\|\to\|f\|$. For Gaussian variables $\mathrm{Cov}(W(I)^2,W(J)^2)=2P(I\cap J)^2$. So
$$\mathrm{Cov}(G_m,G_{m'})=\frac{2mm'}{n^2}\sum_{I,J}P(I\cap J)^2 .$$
On a bin $f$ oscillates by at most $\sqrt{A/m}$. So $0\le|I\cap J|\int_{I\cap J}f^2-P(I\cap J)^2\le|I\cap J|^2A/m$. As $\sum|I\cap J|^2\le1/m$, replacing $P(I\cap J)^2$ by $|I\cap J|\int_{I\cap J}f^2$ changes $mm'\sum$ by $O(1)=o(m_0)$. What remains is
$$m'\int_0^1f(x)^2\,m|I_m(x)\cap I_{m'}(x)|\,dx,$$
with $I_m(x)$ the bin that contains $x$. With $\phi=\{mx\}$, $\phi'=\{m'x\}$ and $m/m'\to1$,
$$m|I_m(x)\cap I_{m'}(x)|=\min(\phi,\phi')+\min(1-\phi,1-\phi')+o(1)=1-|\phi-\phi'|+o(1).$$
The function $1-|\phi-\phi'|$ is Riemann integrable on the torus. So for each $\epsilon$ it lies between two trigonometric polynomials whose integrals differ by at most $\epsilon$. A mode $e^{2\pi i(am+bm')x}$, $(a,b)\ne0$, has $|am+bm'|\ge m-|b||m'-m|$ if $a+b\ne0$, and $|am+bm'|=|a||m-m'|\ge T_n$ if $a+b=0$. Both tend to infinity uniformly. By the Riemann-Lebesgue lemma for $f^2\in L^1$ the integral tends to $\|f\|^2\iint(1-|\phi-\phi'|)=\frac23\|f\|^2$, uniformly. $\square$

**The common part.** Let $\bar G$ be the average of $G_m$ over $\mathcal W$ and $\tilde G_m=G_m-\bar G$. Then $\mathbb E\bar G=0$ and $\mathrm{Var}\bar G\le(1+o(1))V$. So
$$\mathbb E|\bar G|=O(\sqrt V)=O(\gamma_n/\sqrt{\log m_0})=o(\gamma_n).\tag{7}$$
For fixed $m$ a share $O(T_n/(\epsilon_nm_0))=o(1)$ of the $m'\in\mathcal W$ has $|m-m'|<T_n$. So $\mathrm{Cov}(G_m,\bar G)=\frac23V+o(V)$ uniformly, and $\mathrm{Var}\bar G=\frac23V+o(V)$. Uniformly on $\mathcal W$,
$$\mathrm{Var}\tilde G_m=\tfrac V3(1+o(1)),\qquad\mathrm{Cov}(\tilde G_m,\tilde G_{m'})=o(V)\ \text{ if }|m-m'|\ge T_n.\tag{8}$$
$\mathcal W$ is finite, so all $\tilde G_m$ are forms $w^\top\tilde A_mw-\mathrm{tr}\tilde A_m$ in one finite standard normal vector $w$ (one coordinate for each cell of positive mass of the common refinement). By (5) $\|\tilde A_m\|_{op}\le2\|f\|_\infty/n\le Cm_0^{-1/2}\sqrt{V/3}$.

## 4. Quadratic Gaussian forms

For $X=w^\top\mathcal Aw-\mathrm{tr}\mathcal A$ with variance $v$, $\|\mathcal A\|_{op}\le q$ and $|\theta|q\le\frac14$, let $\Lambda(\theta)=\log\mathbb Ee^{\theta X}=\sum_\lambda[-\frac12\log(1-2\theta\lambda)-\theta\lambda]$. Differentiating, with absolute constants in $O$,
$$\Lambda=\tfrac{\theta^2}2v(1+O(\theta q)),\quad\Lambda'=\theta v(1+O(\theta q)),\quad\Lambda''=v(1+O(\theta q)).\tag{9}$$

**Lemma 3.** For each $n$ let $X_1,\dots,X_N$ be such forms in the same $w$, with $N\to\infty$, $q\le N^{-c}$ for a fixed $c>0$, $\mathrm{Var}X_i=1+o(1)$ and $\mathrm{Cov}(X_i,X_j)\le o(1)$ for $i\ne j$, uniformly. Then $\max X_i\ge(1-o_p(1))\sqrt{2\log N}$.

*Proof.* This is Lemma 1 of [regular-ranking.md](regular-ranking.md), which is also proved [in Lean](../lean/RegularSecond/Maxima/Main.lean). We repeat it. Let $x\asymp\sqrt{\log N}$. So $xq\to0$.

*One variable.* Fix $\epsilon>0$ and put $\theta=(1+\epsilon)x$. Under the law with density $e^{\theta X_i-\Lambda_i(\theta)}$ the mean of $X_i$ is $\theta+o(x)$ and its variance $1+o(1)$. By Chebyshev $|X_i-\theta|\le\epsilon x$ has tilted probability $\ge\frac12$ for large $N$, and then $X_i\ge x$. So $P(X_i\ge x)\ge\frac12e^{\Lambda_i(\theta)-\theta(\theta+\epsilon x)}$. Let $\epsilon\to0$ slowly: $P(X_i\ge x)\ge e^{-\frac{x^2}2(1+o(1))}$. The Chernoff bound gives the same as an upper bound.

*Two variables.* $X_i+X_j$ has variance at most $2+o(1)$ and operator norm at most $2q$. By (9) with $\theta=x$, $P(X_i\ge x,X_j\ge x)\le P(X_i+X_j\ge2x)\le e^{-2x^2+x^2(1+o(1))}=e^{-x^2(1-o(1))}$.

*Second moment.* Fix $\epsilon\in(0,1)$, $x=(1-\epsilon)\sqrt{2\log N}$, $\nu=\#\{i:X_i\ge x\}$. Then $\mathbb E\nu=N^{1-(1-\epsilon)^2+o(1)}\ge1$ and $\mathbb E\nu^2\le\mathbb E\nu+N^{2-2(1-\epsilon)^2+o(1)}\le N^{o(1)}(\mathbb E\nu)^2$. For $S=\{\max X_i\ge x\}$, Cauchy-Schwarz gives $P(S)\ge(\mathbb E\nu)^2/\mathbb E\nu^2\ge N^{-\kappa_N}$ with $\kappa_N\to0$.

*Enlargement.* By Maurey's inequality $\mathbb Ee^{d(w,S)^2/4}\le1/P(S)$. With $\varrho^2=4(\kappa_N\log N+\log\log N)$, $\varrho=o(\sqrt{\log N})$ and $P(d(w,S)\ge\varrho)\le1/\log N$. Next, $\mathbb E|2\mathcal A_iw|^2=2\mathrm{Var}X_i\le2+o(1)$ and $w\mapsto|2\mathcal A_iw|$ is $2q$-Lipschitz. So $P(\exists i:|2\mathcal A_iw|>3)\le Ne^{-c'/q^2}\to0$. Off these events there is $a\in S$ with $|a-w|\le\varrho$ and an $i$ with $X_i(a)\ge x$, and
$$X_i(w)=X_i(a)-2\mathcal A_iw\cdot(a-w)-(a-w)^\top\mathcal A_i(a-w)\ge x-3\varrho-q\varrho^2=x-o(\sqrt{\log N}).$$
Let $\epsilon\to0$. $\square$

## 5. Proof of Theorem 1

Put $Z_n=(\inf M-\inf L)/\gamma_n$.

**Upper bound in probability.** Fix $\delta\in(0,\frac12)$ with $3/\delta$ an integer. Let $t_k=k\delta$ for $0\le k\le3/\delta$, $a_k=\log^+N_n(t_k)/\log m_0$, and for $k\ge1$
$$S_k=\{m:t_{k-1}\gamma_n\le M(m)-\inf M\le t_k\gamma_n\}\subset\mathcal W,\qquad|S_k|\le N_n(t_k)=m_0^{a_k},\quad a_k\le1.$$
By (8), (9), Chernoff and (0), uniformly in $m\in\mathcal W$ and in $x$ in a fixed compact set,
$$P(-\tilde G_m\ge x\gamma_n)\le m_0^{-\frac34x^2+o(1)}.\tag{10}$$
With $x=\sqrt{\frac43a_k}+\delta$ we have $\frac34x^2\ge a_k+\frac34\delta^2$. So
$$P\Big(\max_{S_k}(-\tilde G_m)\ge\big(\sqrt{\tfrac43a_k}+\delta\big)\gamma_n\Big)\le m_0^{-\frac34\delta^2+o(1)}\to0 .$$
There are $3/\delta$ values of $k$. Nothing is assumed about how $S_k$ or $a_k$ depend on $n$. In the same way $P(\max_{\mathcal W}(-\tilde G_m)\ge(\frac2{\sqrt3}+\delta)\gamma_n)\to0$.

By Lemma 1(i) and (7), $D_m=\tilde G_m+o_p(\gamma_n)$ uniformly on $\mathcal W$. So with probability tending to $1$: for $m\in S_k$
$$\frac{L(m)-\inf M}{\gamma_n}\ge t_{k-1}-\sqrt{\tfrac43a_k}-2\delta=-\Big(\sqrt{\tfrac43a_k}-t_k\Big)-3\delta\ge-\Phi_n-3\delta,$$
for $m\in\mathcal W$ outside all $S_k$ the left side is at least $3-\frac2{\sqrt3}-2\delta>0$, and for $m\notin\mathcal W$ it is positive by (6). So $Z_n\le\Phi_n+3\delta$ with probability tending to $1$.

**Lower bound in probability.** Fix $\delta\in(0,1)$. By (1c) choose a deterministic $t_n\in[0,2]$ with $\sqrt{\frac43b_n}-t_n\ge\Phi_n-\delta$, where $b_n=\log^+N_n(t_n)/\log m_0$. It suffices to treat separately the $n$ with $b_n\le\delta$ and those with $b_n>\delta$.

*$b_n\le\delta$.* Then $\Phi_n\le\sqrt{\frac43\delta}+\delta$. For the minimizer $m^*$ of $M$, $Z_n\ge-D_{m^*}/\gamma_n=o_p(1)$ by the variance bound of Lemma 1. So $Z_n\ge\Phi_n-\sqrt{\frac43\delta}-\delta-o_p(1)$.

*$b_n>\delta$.* The level set $S=\{m:M(m)\le\inf M+t_n\gamma_n\}\subset\mathcal W$ has $m_0^{b_n}$ elements. List them in increasing order and keep every $T_n$-th. Whatever the shape of $S$, the kept set $S'$ has gaps at least $T_n$ and
$$N:=|S'|\ge|S|/T_n=m_0^{b_n-o(1)}\ge m_0^{\delta/2}\to\infty .$$
By (8) Lemma 3 applies to $-\tilde G_m/\sqrt{V/3}$, $m\in S'$, with $q\le Cm_0^{-1/2}\le N^{-1/3}$ for large $n$. By (0) $\sqrt{V/3}\sqrt{2\log N}=\gamma_n\sqrt{\frac43\log N/\log m_0}$. So
$$\max_{S'}(-\tilde G_m)\ge\Big(\sqrt{\tfrac43b_n}-o_p(1)\Big)\gamma_n .$$
On $S'$, $M\le\inf M+t_n\gamma_n$. Hence $Z_n\ge\sqrt{\frac43b_n}-t_n-o_p(1)\ge\Phi_n-\delta-o_p(1)$.

Let $\delta\to0$. So $Z_n-\Phi_n\to0$ in probability.

**Expectation.** By Lemma 1, whp $L(m)>\inf M$ for $|m/m_0-1|>\frac12$ and $|D_m|\le C\gamma_n$ for $|m/m_0-1|\le\frac12$. So $Z_n\le C$ off an event of probability $Cn^{-1}$. On that event $Z_n\le\inf M/\gamma_n\le C\sqrt{m_0}$, as $L\ge0$. This contributes $O(n^{-5/6})$ to $\mathbb EZ_n^+$. Also $Z_n^-\le|D_{m^*}|/\gamma_n$ has mean $O(1/\sqrt{\log m_0})$. As $\Phi_n$ is bounded, $Z_n-\Phi_n$ is uniformly integrable, and $\mathbb E|Z_n-\Phi_n|\to0$. $\square$

*Simplifications in the [Lean proof](../lean/RegularSecond/Formula/Main.lean).*
- *All $m$ outside the window.* For $m_0/2\le m\le Bn$ the lower tail $D_m\ge-C\sqrt{m\log n}/n$ holds off an event of probability $O(1/n)$. For $m>Bn$ the loss is at least a constant. So no test function is needed.
- *Window.* A fixed relative width that depends on $\epsilon$ is enough, in place of $\epsilon_n\to0$.
- *Thinning.* Take the largest residue class mod $T$ in the level set. It has at least a share $1/T$ of the elements, at distance at least $T$.
- *No second moments.* $\mathbb ED_m=0$ gives $\mathbb E|D_m|=2\mathbb ED_m^-$, so the lower tail alone controls the noise at one grid.

**Proof of the corollary.** (a) is (1c).

(b) Let $M^\circ(m)=\frac mn+\frac A{12m^2}$. By (1), (2), $M=M^\circ-\|f\|^2/n+O(m_0^{-2-\alpha})$ for $|m/m_0-1|\le\frac12$. There $M^\circ(m)-\min M^\circ\ge c(m-m_0)^2/(m_0n)\ge c'(m-m_0)^2m_0^{-4}$. If $M(m)\le\inf M+3\gamma_n$, then $(m-m_0)^2\le C(m_0^{2-\alpha}+m_0^{3/2}\sqrt{\log m_0})$. So $N_n(3)\le m_0^{1-\alpha/2+o(1)}$, which bounds $\Phi_n$. For $1<s\le3/2$, finiteness of the [intrinsic Gagliardo integral of $f'$ at order $s-1$](../lean/RegularSecond/Modulus/Basic.lean) gives $\omega(\delta)=O(\delta^{s-1})$.

(c) $\alpha=\frac12$ in (b) gives $\limsup\le1$. The error above is now $O(n^{-5/6})=o(\gamma_n)$, and $M^\circ-\min M^\circ\le C(m-m_0)^2/(m_0n)$. So for each $t>0$ all $|m-m_0|\le m_0^{3/4}$ belong to the level $t$ for large $n$. So $\liminf\Phi_n\ge1-t$ for each $t>0$.

(d) By P6, $M(N_j)$ is below every other $M(m)$ by at least $cN_j^{-2-\beta}$, $\beta<\frac12$, and $\gamma_{n_j}\asymp N_j^{-5/2}\sqrt{\log N_j}$. So $N_{n_j}(t)=1$ for $t\le2$ and large $j$, and $\Phi_{n_j}=0$. $\square$

## 6. Proof of Theorem 2

**Idea.** A wave of frequency $m_0+k$ lowers $M(m_0+k)$ by meeting the low frequencies of $f'$. We want to cancel the convexity of $M$ on $|k|\le K$, $K=m_0^a$. With a slope of bounded energy spread over all $x$ this costs too much energy when $a>\frac45$. If the slope has a peak of width about $1/K$ at $x=0$, all the waves are in phase there and share the peak. Then any $a<1$ is possible.

### 6.0 A simpler proof, the one in Lean

**Lemma (slow change).** For every nonuniform $f\in H^1[0,1]$, $\Phi_{n+1}-\Phi_n\to0$. So the limit points of $\Gamma_n/\gamma_n$ form a closed interval for every such $f$: the ratio converges, or it sweeps out an interval.

*Proof.* From $n$ to $n+1$ each risk that matters changes by $O(m_0/n^2)=o(\gamma_n)$, and $m_0$, $\log m_0$ and $\gamma_n$ change by factors $1+O(1/n)$. So the level sets change by $o(1)$ in $t$. $\square$

So it is enough to find one density for which $\Phi_n$ comes close to $0$ infinitely often and close to $2/\sqrt3$ infinitely often. Take $f=\frac78+\frac x4+\sum_i\rho_i$, where each $\rho_i'$ is tiny in $L^2$ given the earlier ones, and $\rho_i$ is of one of two kinds. Below $A$ is $\int f'^2$ before the stage, and $n=6N^3/A$ up to rounding, so that $m_0\approx N$.

- *Low: one sine wave.* $\rho=b\sin(\pi Nx)$ with $N=M^5$, $M$ even, $b=M^{-6}$. At $m=N$ the bin averages of $\rho$ have mean square $4b^2/\pi^2$, and at every other $m$ near $N$ at most $\frac{121}{50}b^2/\pi^2$. So $N$ beats all others by far more than $2\gamma_n$, and $\Phi_n\le0$.
- *High: one lens at a bin edge.* $\rho=\varphi'$ with $\varphi(y)=\kappa\,\theta(jNy-j^2)$, $N=j^s$, $\kappa^2=A/(24N^3j^4)$, $\theta$ compactly supported and $\theta(w)^2=3w^2+1+(w^3+w)/j^2$ on $[-1,1]$. A grid with $m$ near $N$ has at most one edge $i/m$ in the support, so $\|\rho\|^2-\|\rho-P_m\rho\|^2=2m\varphi(i/m)^2$. With $v=N/m$ and $w=j^2(v-1)$ the leading risk without the lens exceeds its minimum by a multiple of $(v-1)^2(v+2)/v$, and $\theta^2=j^4(v-1)^2(v+2)+v$, so the lens lowers the risk to exactly the same level for all $N\le m\le N+N/j^2$, and to no lower level elsewhere. That is about $N^{1-2/s}$ equally good grids, and $\Phi_n\to2/\sqrt3$ as $s\to\infty$. The energy $\int\rho'^2$ is of order $A/j$, so the stages can be summed. $\square$

**An older proof** ([text](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/regular-formula.md#62-construction)) gives $\sqrt{4a/3}$ for each rational $a\in(0,1)$ directly. Frequencies $N+\kappa$, $|\kappa|\lesssim N^a$, are added to a peak at $x=0$ of width about $N^{-a}$, where all of them are in phase. A fixed point iteration for their amplitudes makes the risk flat for $|m-N|\le N^a$. The simulations in section 9 use this construction. They need this exact formula.

### 6.1 An exact formula

Let $q:\mathbb Z\to\mathbb R$ be even, $q(0)=0$, $\sum a^4q(a)^2<\infty$, and
$$f=1+p,\qquad p(x)=2\sum_{a\ge1}a\,q(a)\sin(2\pi ax),\qquad A=\int p'^2=4\pi^2\sum_{a\in\mathbb Z}a^4q(a)^2 .$$
Then $\hat p(a)=-ia\,q(a)$, $\int p=0$, and $\|p\|_\infty\le\int|p'|\le\sqrt A$. The average of $e^{2\pi iax}$ over bin $i$ of the grid $m$ is $\frac{\sin(\pi a/m)}{\pi a/m}e^{2\pi ia(i+1/2)/m}$. For $a=r+lm$ the two signs $(-1)^l$ from the sine and from the exponential cancel. So the average of $p$ over bin $i$ is $-i\sum_re^{2\pi ir(i+1/2)/m}\frac{m\sin(\pi r/m)}\pi\sum_lq(r+lm)$, $r$ over residues mod $m$, and by Parseval
$$E(m)=\sum_{a}a^2q(a)^2-\sum_{r\bmod m}w_m(r)\Big(\sum_{l\in\mathbb Z}q(r+lm)\Big)^2,\qquad w_m(r)=\frac{m^2\sin^2(\pi r/m)}{\pi^2}\le r^2.\tag{11}$$
By (1), $M(m)=\text{const}+\frac mn+(1+\frac1n)E(m)$.

**Not settled.** Whether the bound $\sqrt{\frac23(3-s)}$ in $H^s$, $1<s<\frac32$, is attained. The construction above does not give it.

## 7. What is cited

- KMT for the uniform empirical process (Komlós, Major, Tusnády 1975), used through $F$, which is continuous.
- Laurent and Massart (2000): $P(|w^\top\mathcal Aw-\mathrm{tr}\mathcal A|\ge2\|\mathcal A\|_{HS}\sqrt u+2\|\mathcal A\|_{op}u)\le2e^{-u}$ for symmetric $\mathcal A$. (It is stated there for nonnegative weights. Split $\mathcal A$ into its positive and negative parts, at the cost of constants.)
- Maurey's inequality $\mathbb Ee^{d(w,S)^2/4}\le1/P(S)$ for measurable $S\subset\mathbb R^d$ and standard normal $w$ (Maurey 1991), and Gaussian concentration of Lipschitz functions.
- Chernoff bounds, the Riemann-Lebesgue lemma, Poincaré's inequality.
- Only for Corollary (d): P6. Theorem 2 gives the value $0$ without it.

(S) is used only in Corollary (c).

## 8. The line and the half-line

See [regular-formula-line.md](regular-formula-line.md).

## 9. Checks

- [check.py](../sim/regular/formula/check.py): (11) agrees with direct averaging to $10^{-17}$ for $m=3,7,16,18,24$.
- [gain_waves.py](../sim/regular/formula/gain_waves.py): Brownian counts, exact risk from (11), $N=4000$, 400 samples, the window average of the noise used as a control variate. "Model" is independent normals with variance $\frac{2m\|f\|^2}{3n^2}$ and the exact $M(m)$.

| density | $\Phi_n$ | model | simulated gain$/\gamma_n$ (s.e.) |
|---|---|---|---|
| $1+0.16\sin2\pi x$ plus a peak, no waves | 0.912 | 0.839 | 0.827 (0.005) |
| with waves, $K=100$ | 0.620 | 0.502 | 0.498 (0.005) |
| with waves, $K=300$ | 0.667 | 0.504 | 0.510 (0.006) |

The simulation agrees with the independent model to about $0.01$. $\Phi_n$ is above both, as usual for maxima at this size. These waves are not yet in the asymptotic regime: their energy is comparable to $A_{\rm low}$, so $m_0$ exceeds $N$ by 20 to 30 percent.
- [flat.py](../sim/regular/formula/flat.py): the risk of the older construction for $N=10^{12}$, $K=1000$, $Q=20$, $\Lambda=2677\gamma_n$, energy of the waves $0.12A_{\rm low}$. After $0,1,\dots,5$ steps of the iteration the largest $|M-\lambda|/\gamma_n$ on $|k|\le K$ is $240,\ 21,\ 1.9,\ 0.17,\ 0.015,\ 0.001$. On $K\le|k|\le3K$ the risk is never below $\lambda-0.02\gamma_n$, and $2215$ grids are within $3\gamma_n$ of the least risk ($2K=2000$). With $Q=50$ the gain stops near $2\gamma_n$, because the constants $C_p$ grow fast with $p$.

