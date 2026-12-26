# Hindsight at second order on $[0,1]$, $[0,\infty)$ and $\mathbb R$: one formula

**Lean status.** Theorem 1 and Corollary (c) are proved for [the unit interval](regular-formula.md), anchored integer grids on either unbounded domain, and continuous widths with fixed origin or, on $\mathbb R$, free origin ([formula_line](../lean/RegularSecond/LineFormula/Main.lean), [hindsight_line](../lean/RegularSecond/LineFormula/Hindsight.lean)). [Theorem 3](../lean/RegularSecond/LineValues/Main.lean) covers the continuous families. For varying families Lean proves [a stronger Proposition 2](../lean/RegularSecond/Variance/Family.lean) and [Corollary (b)](../lean/RegularSecond/Modulus/Menus.lean). The general Theorem 1 under (T) or (P) remains on paper.

Lean verifies [Theorem 4(a,b)](../lean/RegularSecond/LineFormula/Menus.lean) for the standard families on the line and half-line and [Theorem 4(d)](../lean/RegularSecond/Mesh/Main.lean) for both continuous searches. For arbitrary nested subfamilies the expected comparison in (a) assumes the gain formulas. The deterministic inequality needs neither formula. [Theorem 4(c)](../lean/RegularSecond/Split/Main.lean) holds with one compactly supported density for both examples.

This extends [regular-formula.md](regular-formula.md) to the domains of [regular-second-order-line.md](regular-second-order-line.md) (Q1 to Q10). The paper argument has had a second AI reading but no human review. Sections 10 and 11 list dependencies and open questions.

## 0. Setting and results

$\Omega$ is $[0,1]$, $[0,\infty)$ or $\mathbb R$, and $f\in H^1(\Omega)$ is a nonuniform density, extended by $0$. A *grid* $G=(\mu,\beta)$, $\mu>0$, $\beta\in[0,1)$, has the bins $[\frac{k+\beta}\mu,\frac{k+1+\beta}\mu)$, $k\in\mathbb Z$, so $h=1/\mu$. It is *allowed* if each boundary point of $\Omega$ is an edge. So allowed means

- on $[0,1]$: $\mu\in\mathbb N$, $\beta=0$. On $[0,\infty)$: $\beta=0$. On $\mathbb R$: every grid.

$\hat f_G$ is the histogram, $f_G$ the bin averages of $f$, $L(G)=\|\hat f_G-f\|_2^2$, $M=\mathbb EL$, $D=L-M$, $E(G)=\|f-f_G\|^2$, $A=\int_\Omega f'^2$, $m_0=(An/6)^{1/3}$,
$$\gamma_n=\frac{\|f\|\sqrt{m_0\log m_0}}n,\qquad V=\frac{2\|f\|^2m_0}{n^2},\qquad\frac{\gamma_n^2}{2\cdot V/3}=\tfrac34\log m_0.\tag{0}$$

**Families.** $\mathcal G_n$ is a set of allowed grids with $\inf_{\mathcal G_n}M\le(1+o(1))\inf M$, the last infimum being over all allowed grids. Examples: all allowed grids; on $\mathbb R$ all grids with origin $0$; the integer menu $\{\beta=0,\mu\in\mathbb N\}$. We assume that $\inf_{\mathcal G_n}L$ is measurable (true for countable families, and for the first two examples by Q3 and [Lean](../lean/RegularSecond/Goals.lean)). Put
$$N_n(t)=\#\Big\{m\in\mathbb Z:\ \text{some }G\in\mathcal G_n\text{ with }\mu\in[m,m+1)\text{ has }M(G)\le\inf_{\mathcal G_n}M+t\gamma_n\Big\},\quad\Phi_n=\sup_{t\ge0}\Big[\sqrt{\tfrac43\tfrac{\log^+N_n(t)}{\log m_0}}-t\Big],$$
$$Z_n=\frac{\inf_{\mathcal G_n}M-\inf_{\mathcal G_n}L}{\gamma_n},\qquad\Gamma_n=\gamma_n\mathbb EZ_n .$$
On $[0,1]$ this $N_n(t)$ is exactly the count in [regular-formula.md](regular-formula.md).

**It is the covering number.** Let $c_n(t)$ be the least number of closed unit intervals that cover $\{\mu:(\mu,\beta)\text{ in the level set}\}$. Then $c_n\le N_n\le2c_n$, because a cell $[m,m+1)$ lies in one unit interval and a unit interval meets at most two cells. As $|\sqrt x-\sqrt y|\le\sqrt{|x-y|}$, using $c_n$ in $\Phi_n$ changes $\Phi_n$ by at most $\sqrt{\frac43\log2/\log m_0}\to0$. Counting pairs (cell, one of $K$ arcs of origins) changes it by at most $\sqrt{\frac43\log K/\log m_0}\to0$.

**Conditions.** (T): $\int(\log^+|x|)^{1/4}f\,dx<\infty$. It is empty on $[0,1]$. (P): for each $K$ the number of $G\in\mathcal G_n$ with $K^{-1}\le\mu/m_0\le K$ is at most $n^{C_K}$. It holds on $[0,1]$ and for the integer menu.

**Theorem 1.** Let $f\in H^1(\Omega)$ be a nonuniform density and $\mathcal G_n$ a family as above.
- (a) *Lower bound, no tail condition.* $(\Phi_n-Z_n)^+\to0$ in $L^1$. So $\liminf(\Gamma_n/\gamma_n-\Phi_n)\ge0$.
- (b) If (T) or (P) holds, then $\mathbb E|Z_n-\Phi_n|\to0$. So $\Gamma_n/\gamma_n=\Phi_n+o(1)$, and $Z_n=\Phi_n+o_p(1)$.

**Proposition 2 (without tails).** For every nonuniform density $f\in H^1(\Omega)$ and every family, $\mathrm{Var}(\inf_{\mathcal G_n}L)\le C\gamma_n^2$. So $Z_n=\Gamma_n/\gamma_n+O_p(1)$. For the densities of Q9, which satisfy $\int(\log^+|x|)^\theta f<\infty$ with a given $\theta<\frac14$, $Z_n\to\infty$ in probability while $\Phi_n\le2/\sqrt3+o(1)$. So the order $\frac14$ is also sharp for the formula in probability.

**Stronger bound in Lean.** For nonempty deterministic families of positive widths varying with $n$, it suffices that the least loss be measurable up to null sets and the least risk be $O(m_0/n)$. For [the unit interval](../lean/RegularSecond/Variance/Unit.lean) and [both unbounded domains](../lean/RegularSecond/Variance/Line.lean), Lean gives
$$\mathrm{Var}(\inf_{\mathcal G_n}L)=O(m_0/n^2),\qquad Z_n-\Gamma_n/\gamma_n\longrightarrow0\quad\text{in }L^2.$$

[Sharpness in probability](../lean/RegularSecond/Variance/Sharp.lean) holds for each $0<\theta<1/4$ in $H^1$ and $0<\theta<1/6$ in $H^{3/2}$. For each such exponent the same example works for continuous widths on both unbounded domains, including free origin on $\mathbb R$.

**Corollary.**
- (a) $0\le\Phi_n\le2/\sqrt3+o(1)$, always.
- (b) If $\omega(\delta)=O(\delta^\alpha)$, $0<\alpha\le\frac12$, for the $L^2(\Omega)$ modulus of $f'$, then $\limsup\Phi_n\le\sqrt{\frac43(1-\frac\alpha2)}$.
- (c) Under (S), that is $\alpha=\frac12$, $\Phi_n\to1$ for every family that contains the grids $\beta=0$, $\mu\in\mathbb N$, $|\mu-m_0|\le m_0^{3/4}$. So fixed origin, free origin and the integer menu all have the value $1$.
- (d) (Slow change.) If $\mathcal G_n=\mathcal G$ does not depend on $n$, then $\Phi_{n+1}-\Phi_n\to0$. So the limit points of $\Phi_n$ form a closed interval, and so do those of $\Gamma_n/\gamma_n$ under (T) or (P).

For (b) the [Lean bound on $\Phi_n$](../lean/RegularSecond/Modulus/Menus.lean) uses the first-order risk condition above and no tail assumption. For the standard families [the same upper bound on $\limsup\Gamma_n/\gamma_n$](../lean/RegularSecond/Modulus/Main.lean) uses (T) for continuous widths only. In $H^s$, $1<s\le3/2$, take $\alpha=s-1$ to obtain $\sqrt{\frac23(3-s)}$.

**Theorem 3.** (i) There is one compactly supported density $f\in H^1(\mathbb R)$ for which the set of limit points of $\Gamma_n/\gamma_n$ is $[0,2/\sqrt3]$, both over all grids and over all grids with origin $0$. (ii) There is a compactly supported density in $H^1[0,\infty)$ with $f(0)>0$ and the same property. So $2/\sqrt3$ is sharp on all three domains, for continuous widths and for both kinds of origin.

**Theorem 4 (menus).** Let $\mathcal G\subset\mathcal G'$ be families, $\Phi,\Phi'$ their values and $d_n=(\inf_{\mathcal G}M-\inf_{\mathcal G'}M)/\gamma_n\ge0$.
- (a) $\Phi_n\le\Phi_n'+d_n$. Under (T), $\mathbb E\inf_{\mathcal G}L-\mathbb E\inf_{\mathcal G'}L=(d_n+\Phi_n'-\Phi_n+o(1))\gamma_n$.
- (b) *Integer menu, (S).* Then $d_n\to0$ and $\Phi_n,\Phi'_n\to1$. Under (T) hindsight over the menu is worth as much as over all allowed grids, up to $o(\gamma_n)$.
- (c) *Integer menu, $H^1$.* This fails without (S), in both directions. On $\mathbb R$ (free or fixed origin) and on $[0,\infty)$ there are $f$ and $n_i\to\infty$ with $\Phi^{\rm menu}_{n_i}\to1$, $\Phi^{\rm all}_{n_i}\to0$, $d_{n_i}\to\infty$. With origin $0$ there are also $f$ and $n_i$ with $\Phi^{\rm menu}_{n_i}\to0$, $\Phi^{\rm all}_{n_i}\to1$, $d_{n_i}\to\infty$. Both densities satisfy (T).
- (d) *A menu that always suffices for compact support.* Let $f$ have compact support in $\Omega$, $\Omega\ne[0,1]$, and let $\mathcal F_n$ be the grids with $n^{1/6}\mu\in\mathbb N$ and $n^{1/6}\beta\in\mathbb Z$ (with $\beta=0$ if the origin is fixed). Then $d_n=O((\log n)^{-1/2})$, $\Phi_n=\Phi_n'+o(1)$, and $\mathbb E\inf_{\mathcal F_n}L-\mathbb E\inf_{\rm all}L=o(\gamma_n)$.

In (c) the menu is worse than all grids by much more than $\gamma_n$, for the best fixed grid as for the best grid in hindsight.

In (d) the width search is countably infinite. Lean bounds both $d_n$ and $|\Phi_n-\Phi_n'|$ by [$O(1/\sqrt{\log m_0})$](../lean/RegularSecond/Mesh/Value.lean) and proves the [expected loss comparison](../lean/RegularSecond/Mesh/Main.lean) without (S).

*Conventions.* $C,c>0$ depend on $f$ only, $C_R$ also on $R$. "Whp" means off an event of probability at most $C_Kn^{-K}$, for any $K$ fixed in advance. F marks items of [regular-formula.md](regular-formula.md): (F9) is its bound on log Laplace transforms, F-Lemma 3 its lower bound for maxima of quadratic Gaussian forms.

## 1. The risk

For every allowed grid
$$M(G)=\frac\mu n+E(G)-\frac{\|f_G\|^2}n,\qquad\|f_G\|^2=\|f\|^2-E(G)\le\min(\|f\|^2,\mu).\tag{1}$$

**(1a)** $E(G)=\frac{Ah^2}{12}+O\big(h^2(\|f'\|\omega(h)+\omega(h)^2)\big)$, uniformly in $\beta$ (Q1), and $\omega(h)\to0$.

**(1b)** $E(G)\ge c\min(h^2,1)$ for all allowed $G$. By (1a) this holds for $h\le h_1$. On $h_1\le h\le h_2$ the set of allowed $(h,\beta)$, $\beta\in[0,1]$, is compact, $E$ is continuous on it, and $E(G)=0$ would make the continuous function $f|_\Omega$ constant on each bin, so constant. As $h\to\infty$, $\|f_G\|^2\le\frac1h\sum p_j^2\le\frac1h\to0$, so $E\to\|f\|^2$.

With $g(u)=u+\frac1{2u^2}$, $\min g=g(1)=\frac32$, uniformly for $u$ in compact subsets of $(0,\infty)$ and in $\beta$,
$$M(um_0,\beta)=\frac{m_0}n(g(u)+o(1)),\qquad\inf_{\mathcal G_n}M=\frac{m_0}n\big(\tfrac32+o(1)\big).\tag{2}$$
(1b) and (1) give $M(G)\ge2\inf M$ unless $K^{-1}\le\mu/m_0\le K$, for some $K$, and $\mu\le n(\inf M+t\gamma_n+\|f\|^2/n)\le Cm_0(1+t)$ on level sets.

**(1c)** So $N_n(t)\le Cm_0(1+t)$. Hence the bracket in $\Phi_n$ is negative for $t\ge2$ and large $n$, it is $\ge0$ at $t=0$, and $0\le\Phi_n\le\frac2{\sqrt3}+o(1)$. This is Corollary (a).

**(1d)** $\mathrm{Var}D(G)\le\frac{2\mu\|f\|^2}{n^2}+\frac{4\|f\|_\infty^2}{n^3}$. This is the last display of Lemma 1 in [regular-formula.md](regular-formula.md). Its proof uses only $p_j\le h\|f\|_\infty$ and $\sum p_j^2\le h\|f\|^2$.

Exactly, with $N_j$ the counts, $\lambda_j=np_j$ and any set $B$ of bins,
$$L(G)=E(G)+\frac1{n^2h}\sum_j(N_j-\lambda_j)^2,\qquad D_B(G)=\frac1{n^2h}\sum_{j\in B}\big[(N_j-\lambda_j)^2-\lambda_j(1-p_j)\big],\qquad-D_B(G)\le\frac{P(B)}{nh}.\tag{3}$$

## 2. Noise near the origin

Fix $R\in\mathbb N$, $R\ge2$. *Near* bins are those contained in $[-R,R)$, the others are *far*. $D=D^{\rm near}+D^{\rm far}$. Let $W$ be white noise on $\Omega$ with intensity $f$, and
$$\mathcal W_R(G)=\frac\mu n\sum_{I\text{ near}}\big(W(I)^2-P(I)\big),\qquad V_R=\frac{2m_0}{n^2}\int_{-R}^Rf^2 .$$

**Lemma 1.** Let $K>1$. On a suitable probability space, whp, for all allowed $G$ with $K^{-1}\le\mu/m_0\le K$ at once:
- (i) $|D^{\rm near}(G)-\mathcal W_R(G)|\le C_R\log^2n/n$ and $|\mathcal W_R(G)|\le C_R\sqrt{m_0\log n}/n$.
- (ii) If also $G'=(\mu',\beta')$ is such a grid and $|\mu-\mu'|+|\beta-\beta'|\le\epsilon\le1$, then $|\mathcal W_R(G)-\mathcal W_R(G')|\le C_R\big(\sqrt{\epsilon m_0\log n}+\log n\big)/n$.

*Proof.* By KMT, used through the continuous $F$, there is a Brownian bridge $B$ with $\sup_x|F_n-F-n^{-1/2}B(F)|\le C\log n/n$ whp. Write its increments as $B(F)(I)=W(I)-P(I)W(\Omega)$. As $f$ is bounded, whp $|W(I)|\le C_R\sqrt{\log n/m_0}$ for all intervals $I\subset[-R-1,R+1]$ of length at most $K/m_0$, and $|W(\Omega)|\le C\sqrt{\log n}$. A grid has at most $C_Rm_0$ near bins. So with $X_j=(P_n-P)(I_j)$, $Y_j=n^{-1/2}B(F)(I_j)$,
$$\mu\sum_{\rm near}|X_j^2-Y_j^2|\le C_Rm_0^2\,\frac{\log n}n\Big(\sqrt{\frac{\log n}{nm_0}}+\frac{\log n}n\Big)\le\frac{C_R\log^{3/2}n}n .$$
Next, $\mu\sum_{\rm near}Y_j^2=\frac1n\big[\mu\sum W(I_j)^2-2W(\Omega)J(G)+W(\Omega)^2\mu\sum p_j^2\big]$ with $J(G)=\mu\sum_{\rm near}p_jW(I_j)$. The last term is $O(\log n/n)$. $J(G)$ is centered Gaussian with variance at most $\|f\|_\infty^2$.

*From a mesh to all grids.* Take a mesh of $n^{C}$ allowed grids such that each $G$ has a mesh grid whose edges in $[-R-1,R+1]$ are within $n^{-9}$ of its own. Whp $|W(I)|\le n^{-4}$ for all intervals $I\subset[-R-1,R+1]$ of length at most $n^{-9}$. So passing to the mesh grid changes $J$ and $n\mathcal W_R$ by at most $C_Rn^{-2}$, plus the terms of the at most two bins that enter or leave $[-R,R)$. These are $O(\sqrt{\log n/m_0})$ for $J$ and $O(\log n)$ for $n\mathcal W_R$. On the mesh $|J|\le C\sqrt{\log n}$ whp. The centering of $D^{\rm near}$ and that of $\mathcal W_R$ differ by $\frac\mu n\sum p_j^2=O(1/n)$. This gives the first half of (i).

On the mesh $\mathcal W_R(G)=w^\top\mathcal Aw-\mathrm{tr}\mathcal A$ for a standard normal vector $w$, with one block of rank one per bin, so $\|\mathcal A\|_{op}\le\|f\|_\infty/n$ and $2\|\mathcal A\|_{HS}^2=\mathrm{Var}\,\mathcal W_R(G)\le Cm_0/n^2$. The Laurent-Massart inequality at level $C\log n$ gives the second half.

(ii) $\mathcal W_R(G)$ is $\frac1n$ times the double Wiener integral of $k_G(x,y)=\mu1\{x,y\text{ in one near bin}\}$ with respect to $W$. So $\mathrm{Var}(\mathcal W_R(G)-\mathcal W_R(G'))=\frac2{n^2}\iint(k_G-k_{G'})^2f\otimes f$. The edges with the same index satisfy
$$\Big|\frac{k+\beta}\mu-\frac{k+\beta'}{\mu'}\Big|\le\frac{|k+\beta||\mu'-\mu|+\mu|\beta-\beta'|}{\mu\mu'}\le\frac{C_R\epsilon}{m_0}.\tag{4}$$
There are $C_Rm_0$ edges, and moving one by $\eta$ changes the set $\{x,y\text{ in one bin}\}$ by area $\le C\eta/m_0$. So $\iint(k_G-k_{G'})^2f\otimes f\le C_R(m_0^2\cdot m_0\cdot\frac\epsilon{m_0^2}+1)$, the $1$ for bins that enter or leave and for $\mu\ne\mu'$. The difference is again a form with $\|\cdot\|_{op}\le C/n$. Laurent-Massart on the pairs of mesh grids, and the step from the mesh to all grids as before, give (ii). $\square$

**Lemma 2 (covariances).** Let $\epsilon_n\to0$ and $T_n=\lceil\log m_0\rceil$. Uniformly over allowed grids with $|\mu/m_0-1|,|\mu'/m_0-1|\le\epsilon_n$ and any $\beta,\beta'$,
$$\mathrm{Var}\,\mathcal W_R(G)=V_R+o(V),\qquad\mathrm{Cov}(\mathcal W_R(G),\mathcal W_R(G'))=\tfrac23V_R+o(V)\ \text{ if }|\mu-\mu'|\ge T_n .$$

*Proof.* $\mathrm{Cov}=\frac{2\mu\mu'}{n^2}\sum_{I,I'\,{\rm near}}P(I\cap I')^2$. As in Lemma 2 of [regular-formula.md](regular-formula.md), with oscillation $\sqrt{Ah}$ of $f$ on a bin (bins do not cross $\partial\Omega$), this is
$$\frac{2m_0}{n^2}\Big[\int_{-R}^Rf(x)^2\big(1-|\{\mu x-\beta\}-\{\mu'x-\beta'\}|\big)dx+o(1)\Big],$$
the bins at $\pm R$ costing $O(1/m_0)$ in the bracket. For $G=G'$ this is the first claim. Otherwise bound $1-|\phi-\phi'|$ above and below by trigonometric polynomials on the torus. A mode $(a,b)\ne0$ becomes $e^{2\pi i(a\mu+b\mu')x}$ times a constant of modulus one that contains $\beta,\beta'$. Its frequency is at least $\frac12m_0$ in modulus if $a+b\ne0$ and at least $T_n$ if $a+b=0$. The Riemann-Lebesgue lemma for $f^21_{[-R,R]}\in L^1$ gives $\iint(1-|\phi-\phi'|)=\frac23$ in the limit, uniformly. $\square$

**Common part.** Let $\bar{\mathcal W}$ be the average of $\mathcal W_R(m,0)$ over the integers $m$ with $|m/m_0-1|\le\epsilon_n$, $\epsilon_n\ge m_0^{-1/4}$, and $\tilde{\mathcal W}(G)=\mathcal W_R(G)-\bar{\mathcal W}$. It is one random variable for all families. As in (7), (8) of [regular-formula.md](regular-formula.md), $\mathbb E|\bar{\mathcal W}|\le C\sqrt V=o(\gamma_n)$ and, uniformly on $|\mu/m_0-1|\le\epsilon_n$,
$$\mathrm{Var}\tilde{\mathcal W}(G)=\tfrac13V_R+o(V),\qquad\mathrm{Cov}(\tilde{\mathcal W}(G),\tilde{\mathcal W}(G'))=o(V)\ \text{ if }|\mu-\mu'|\ge T_n,\tag{5}$$
and the matrices of $\tilde{\mathcal W}(G)$ have operator norm at most $C/n\le Cm_0^{-1/2}\sqrt V$.

## 3. Noise far out: a one-sided bound

For $i\in\mathbb Z$ let $J_i=[i,i+2]$, $P_i=\int_{J_i}f$, $\varphi_i=\max_{J_i}f$, $e_i=\int_{J_i\cap\Omega}(f^2+f'^2)$, $x_i=\sqrt{\varphi_iP_i}$, $\ell_i=\log(|i|+2)$, $z_i=\ell_i^{1/4}P_i+e_i$. A bin *belongs to* $i$ if its left edge is in $[i,i+1)$. For $h\le1$ it lies in $J_i$. So the bins of $i$ have $\sum p_j\le P_i$, $\sum p_j^2\le hx_i^2$ and $p_j\le h\varphi_i$. Under (T) $\sum z_i<\infty$. All far bins belong to $|i|\ge R-1$ once $h\le1$.

**(6)** *For $J_i\subset\Omega$: $\varphi_i^3\le8P_ie_i$. So $\varphi_i^2\le Ce_i$ and $\ell_ix_i^6\le8z_i^5$.* Let $f(x_0)=\varphi$. As $|f(x)-f(x_0)|\le\sqrt{e|x-x_0|}$, $f\ge\varphi/2$ on the points of $J_i$ within $r=\min(\frac{\varphi^2}{4e},1)$ of $x_0$, a set of length at least $r$. If $r=1$ then $e\ge\int_{J_i} f^2\ge\varphi^2/4$, so $r=\frac{\varphi^2}{4e}$ in both cases, and $P\ge\frac{r\varphi}2=\frac{\varphi^3}{8e}$. As $P\le\sqrt{2e}$, $\varphi^3\le Ce^{3/2}$. Finally $\ell x^6=\ell P^3\varphi^3\le8(\ell^{1/4}P)^4e$. $\square$

**Lemma 3 (one block).** Let $c_1\le hn^{1/3}\le c_2$. Let $U\subset\mathbb Z$, let $D_U$ be the noise of the bins that belong to $U$, $X^2=\sum_Ux_i^2$, $P=\sum_UP_i$, $\varphi=\max_U\varphi_i$, and $s\ge\log n$.
- (i) For a deterministic list of at most $e^s$ grids, off an event of probability $Ce^{-s}$, $-D_U(G)\le C\sqrt s\big[\frac{\sqrt{m_0}}nX+n^{-7/6}\sqrt P\big]$ on the list.
- (ii) Let $s\le Cn^{2/3}$ and let $U$ lie in an interval of length $e^s$, anywhere. Off an event of probability $Ce^{-s}$, for all $G$ at once,
$$-D_U(G)\le C\sqrt s\Big[\frac{\sqrt{m_0}}nX+n^{-7/6}\sqrt P\Big]+\frac C{n^{5/3}}\big(n^{1/3}\sqrt{\varphi s}+s\big).$$

*Proof.* (i) By (3) $-D_U\le\frac1{n^2h}\sum_U(\lambda_j-Y_j)$, $Y_j=(N_j-\lambda_j)^2$. Let first the $N_j$ be independent Poisson. Then $\mathbb EY_j=\lambda_j$, $\mathbb EY_j^2=3\lambda_j^2+\lambda_j$, and for independent $Y_j\ge0$, $P(\sum(\mathbb EY_j-Y_j)\ge t)\le\exp(-t^2/(2\sum\mathbb EY_j^2))$. Here $\sum\lambda_j^2\le n^2hX^2$ and $\sum\lambda_j\le nP$. If $U$ is infinite, take finite parts and pass to the limit. Conditioning a Poisson sample on its size $n$ multiplies probabilities by at most $C\sqrt n$. So use the tail at level $3s$, which gives $t=C\sqrt s(n\sqrt hX+\sqrt{nP})$, and sum over the list.

(ii) The bins of $U$ depend only on $h$ and the first edge $a$ in the interval, and their edges are $a+kh$, $0\le k\le Ce^sn^{1/3}$. Cut the set of $(h,a)$ by the lines $a+kh=i$, $i$ an integer in the interval, and into squares of side $e^{-C_1s}$. These are at most $Ce^{(C_1+3)s}$ lines, so at most $Ce^{(2C_1+6)s}$ faces. On a face it is constant to which $i$ each bin belongs, and the edges vary by at most $\eta=e^{-(C_1-3)s}$. Fix one grid $G_0$ in each face. The expected number of observations within $\eta$ of an edge of $G_0$ is at most $e^{-(C_1-8)s}$, so four or more occur with probability at most $e^{-4(C_1-8)s}$. For $C_1$ large, off an event of probability $e^{-s}$ no face has more than three. By Bernstein also $|N_j-\lambda_j|\le C(\sqrt{\lambda_js}+s)$ for all bins of all $G_0$.

Compare $G$ with the $G_0$ of its face. The counts change by $\delta_j$ in $N_j-\lambda_j$ with $\sum|\delta_j|\le7$, so $\sum(N_j-\lambda_j)^2$ changes by at most $\sum|\delta_j|(2|N_j-\lambda_j|+|\delta_j|)\le C(\sqrt{n^{2/3}\varphi s}+s)$. The changes of $\lambda_j$, $p_j$ and $h$ alone are smaller than any fixed power of $n^{-1}$ after summation, for $C_1$ large. Divide by $n^2h$ and use (i) for the $G_0$, at level $Cs$. $\square$

**Lemma 4.** Let $c_1\le hn^{1/3}\le c_2$. There are $\epsilon_R\to0$ as $R\to\infty$, such that for $n\ge n(R)$, whp, $-D^{\rm far}(G)\le\epsilon_R\gamma_n$
- (i) for all $G$ on a deterministic list of at most $n^C$ grids,
- (ii) under (T), for all allowed $G$ at once.

*Proof.* The straddling bins, those that meet $[-R,R)$ and its complement, belong to units $|i|\ge R-1$ and are included below. For $R\ge2$ and these units $J_i\subset\Omega$ whenever $\Omega\ne[0,1]$ and $J_i$ meets $\Omega$. On $[0,1]$ there is nothing to prove. (i) is Lemma 3(i) with $s=C\log n$, $X^2\le\|f\|_\infty\sum_{|i|\ge R-1}P_i$.

(ii) *Very far.* Units with $\ell_i>n^{2/3}$ have total mass at most $n^{-1/6}\sum_{|i|\ge R-1}\ell_i^{1/4}P_i$. By (3) they contribute at most $\epsilon_Rn^{-5/6}$ to $-D$. From now on $R-1\le|i|$ and $\ell_i\le n^{2/3}$.

*Large units:* $\ell_ix_i\ge1$. By (6) $x_i^5\le\ell_ix_i^6\le8z_i^5$, so $x_i\le2z_i$. Also $x_i\ge n^{-2/3}$, so their number $\nu$ is at most $Cn^{2/3}$. Use Lemma 3(ii) for each by itself with $s=C\log n$ and sum:
$$C\sqrt{\log n}\Big[\frac{\sqrt{m_0}}n\sum2z_i+n^{-7/6}\sum\sqrt{P_i}\Big]+\frac C{n^{5/3}}\Big(n^{1/3}\sqrt{\log n}\sum\sqrt{\varphi_i}+\nu\log n\Big).$$
Here $\sum\sqrt{P_i}\le\sqrt{\nu\sum P_i}\le Cn^{1/3}(\sum P_i)^{1/2}$ and $\sum\sqrt{\varphi_i}\le\nu^{3/4}(\sum\varphi_i^2)^{1/4}\le Cn^{1/2}(\sum e_i)^{1/4}$. All sums are over $|i|\ge R-1$, so the total is at most $\epsilon_R\gamma_n+Cn^{-1}\log n$.

*Small units:* $\ell_ix_i<1$. Then $(\ell_ix_i^2)^5=\ell_ix_i^6(\ell_ix_i)^4\le8z_i^5$, so $\ell_ix_i^2\le2z_i$. Let $s_0=C\log n$, $s_k=2^ks_0$. Block $0$ has $\ell_i\le s_0$, block $k\ge1$ has $s_{k-1}<\ell_i\le s_k$. There are at most $C\log n$ blocks. Use Lemma 3(ii) for block $k$ with $s=C s_k$. The first terms sum to at most
$$C\frac{\sqrt{m_0}}n\Big[\sqrt{\log n}\Big(\sum x_i^2\Big)^{1/2}+\sum_{k\ge1}\Big(\sum_{\text{block }k}2\ell_ix_i^2\Big)^{1/2}\Big]\le C\frac{\sqrt{m_0\log n}}n\Big[\Big(\sum x_i^2\Big)^{1/2}+\Big(\sum z_i\Big)^{1/2}\Big]\le\epsilon_R\gamma_n ,$$
by Cauchy-Schwarz over the blocks. The other terms are geometric in $k$ and largest at $s_k\asymp n^{2/3}$, where they are $O(n^{-7/6}n^{1/3})=O(n^{-5/6})$ and $O(n^{-1})$. $\square$

This replaces the shells, the Hölder exponents and the ranking of pieces in Q3. The rule "large if $\ell x\ge1$" is taken from the [Lean proof](../lean/RegularSecond/Upper/Threshold.lean) of the threshold.

## 4. Localization, without a tail condition

**Lemma 5.** For each $\epsilon>0$ there is $c_\epsilon>0$ such that whp, for large $n$, $L(G)\ge\inf M+c_\epsilon\frac{m_0}n$ for all allowed $G$ with $|\mu/m_0-1|>\epsilon$.

*Proof.* Let $H=c_1n^{-1/3}$. By (3) $-D^{\rm far}\le\eta/(nh)$ with $\eta=P(|X|\ge R-1)$, for every $h\le1$.
- *$h\ge c_2n^{-1/3}$.* $L\ge E\ge c\min(h^2,1)\ge2\inf M$ for $c_2$ large, by (3) and (1b).
- *$h<H$.* Merge $q$ successive bins so that $h'=qh\in[H,2H]$. This gives a grid $G'$ of $\mathbb R$, not necessarily allowed. The averaging over its bins is a projection and maps $\hat f_G-f_G$ to $\hat f_{G'}-f_{G'}$. So
$$L(G)\ge\|\hat f_{G'}-f_{G'}\|^2=\frac1{nh'}-\frac{\|f_{G'}\|^2}n+D(G')\ge\frac{1-\eta}{2Hn}-\frac{C_R\sqrt{m_0\log n}}n-\frac Cn$$
whp, by Lemma 1(i). (Its proof up to this point uses only that $f$ is bounded, not that the grid is allowed.) With $\eta\le\frac12$ and $c_1$ small this is at least $2\inf M$.
- *In between.* $L\ge M(G)-\frac\eta{nh}-C_R\sqrt{m_0\log n}/n$ whp by Lemma 1(i), and $M(G)\ge\inf M+2c_\epsilon\frac{m_0}n$ by (2). Take $R$ so large that $\eta/(nh)\le\frac12c_\epsilon\frac{m_0}n$. $\square$

So, taking $\epsilon=\epsilon_n\to0$ slowly and $\epsilon_n\ge m_0^{-1/4}$, for $\mathcal V=\{|\mu/m_0-1|\le\epsilon_n\}$ and large $n$
$$\{G\in\mathcal G_n:M(G)\le\inf_{\mathcal G_n}M+3\gamma_n\}\subset\mathcal V,\qquad P\big(\exists G\in\mathcal G_n\setminus\mathcal V:L(G)\le\inf_{\mathcal G_n}M\big)\to0,\tag{7}$$
because $\inf_{\mathcal G_n}M\le\inf M+o(m_0/n)$.

## 5. Proof of Theorem 1

Write $\inf M$ for $\inf_{\mathcal G_n}M$ and $\mathcal L_t$ for the level set $\{G\in\mathcal G_n:M\le\inf M+t\gamma_n\}$.

**Upper bound in probability, (T) or (P).** Fix $\delta\in(0,\frac12)$, $3/\delta\in\mathbb N$, then $R$ with $\epsilon_R\le\delta$ in Lemma 4, then $\epsilon$ with $C_R\sqrt\epsilon\|f\|^{-1}\sqrt{\log n/\log m_0}\le\delta$ in Lemma 1(ii). For $1\le k\le3/\delta$ let $t_k=k\delta$, $S_k=\mathcal L_{t_k}\setminus\{M<\inf M+t_{k-1}\gamma_n\}$ and $a_k=\log^+N_n(t_k)/\log m_0\le1+o(1)$. Split each cell $\{\mu\in[m,m+1)\}\times\{\beta\in[0,1)\}$ into $K_\epsilon$ boxes of diameter at most $\epsilon$. In each box that meets $S_k$ choose one grid of $S_k$. These grids are deterministic, and there are at most $K_\epsilon N_n(t_k)\le m_0^{a_k+o(1)}$ of them. (If $N_n(t_k)=0$ there is nothing to do.) By (5), (F9), Chernoff and (0), as $V_R\le V$, each chosen grid has $P(-\tilde{\mathcal W}(G)\ge x\gamma_n)\le m_0^{-\frac34x^2+o(1)}$, uniformly in $x$ in compact sets. With $x=\sqrt{\frac43a_k}+\delta$ the union bound costs $m_0^{-\frac34\delta^2+o(1)}\to0$. Every $G\in S_k$ is in the box of a chosen grid. So by Lemmas 1 and 4 and $\bar{\mathcal W}=o_p(\gamma_n)$, with probability tending to $1$, for all $k$ and all $G\in S_k$
$$\frac{L(G)-\inf M}{\gamma_n}\ge t_{k-1}-\sqrt{\tfrac43a_k}-4\delta\ge-\Phi_n-5\delta .$$
In the same way $-D(G)\le(\frac2{\sqrt3}+4\delta)\gamma_n$ on $\mathcal V$, so $L>\inf M$ on $\mathcal V\cap\mathcal G_n\setminus\mathcal L_3$ if $\delta\le\frac1{10}$. With (7), $Z_n\le\Phi_n+5\delta$ with probability tending to $1$.

**Lower bound in probability, no condition.** Fix $\delta\in(0,1)$ and, by (1c), $t_n\in[0,2]$ with $\sqrt{\frac43b_n}-t_n\ge\Phi_n-\delta$, $b_n=\log^+N_n(t_n)/\log m_0$. Let $G_*\in\mathcal G_n$ be deterministic with $M(G_*)\le\inf M+\gamma_n/n$.

*$n$ with $b_n\le\delta$.* $Z_n\ge-D(G_*)/\gamma_n-\frac1n=o_p(1)$ by (1d), and $\Phi_n\le\sqrt{\frac43\delta}+\delta$.

*$n$ with $b_n>\delta$.* Of the $N_n(t_n)$ cells $m$ that meet $\mathcal L_{t_n}$ keep a largest residue class mod $T_n+1$, and one grid of $\mathcal L_{t_n}$ in each kept cell. This is a list $S'\subset\mathcal V$ with gaps at least $T_n$ in $\mu$ and
$$N:=|S'|\ge\frac{N_n(t_n)}{T_n+1}=m_0^{b_n-o(1)}\to\infty .$$
Fix $R$. By (5) F-Lemma 3 applies to $-\tilde{\mathcal W}(G)/\sqrt{V_R/3}$, $G\in S'$. So $\max_{S'}(-\tilde{\mathcal W})\ge(\sqrt{\frac43b_n\varrho_R}-o_p(1))\gamma_n$ with $\varrho_R=V_R/V$. By Lemma 1(i) the same holds for $-D^{\rm near}$. Let $\hat G\in S'$ maximize $-D^{\rm near}$. Then
$$Z_n\ge\frac{\inf M-M(\hat G)-D^{\rm near}(\hat G)-D^{\rm far}(\hat G)}{\gamma_n}\ge\sqrt{\tfrac43b_n\varrho_R}-t_n-o_p(1)-\frac{D^{\rm far}(\hat G)}{\gamma_n}.$$

*The far noise at the chosen grid is only $O_p(\sqrt V)$.* No bound that is uniform over $S'$ is needed, because $\hat G$ is a function of the sample $\mathcal S$ of points in $[-R,R)$. The at most two straddling bins contribute $O(\log n/n)$ whp by Lemma 1 (its bounds on single intervals hold in $[-R-1,R+1]$). Let $Q=P(X\notin[-R,R))>0$ (if $Q=0$ there is no more to prove), and let $n'$ be the number of points outside $[-R,R)$, $\Delta=n'-nQ$. Given $\mathcal S$, these are $n'$ independent points with law $P(\cdot\,|\,X\notin[-R,R))$. For a fixed $G\in S'$ let $j$ run over the bins outside $[-R,R)$, $q_j=p_j/Q$. Then $\sum q_j\le1$, $\max q_j\le C_Rh$ and $\sum q_j^2\le C_Rh$. So
$$\Big|\mathbb E\Big[\sum\big((N_j-\lambda_j)^2-\lambda_j(1-p_j)\big)\Big|\mathcal S\Big]\Big|=\Big|\sum\big(\Delta q_j-n'q_j^2+\Delta^2q_j^2+np_j^2\big)\Big|\le|\Delta|+C_R(n+\Delta^2)h .$$
As $N_j-\lambda_j=(N_j-n'q_j)+\Delta q_j$, the conditional variance of the sum is at most twice that of $\sum(N_j-n'q_j)^2$, which is at most $2n'^2\sum q_j^2+4n'\max q_j^2$ as in (1d), plus twice $4\Delta^2n'\sum q_j^3$. That is at most $C_R(n^2h+\Delta^2nh^2)$. As $\mathbb E\Delta^2\le n$ and all bounds are free of $G$, dividing by $n^2h$ gives
$$D^{\rm far}(\hat G)=O_p\big(n^{-7/6}+n^{-1}+\sqrt{m_0}/n\big)=O_p(\sqrt V)=o_p(\gamma_n)\quad\text{for each fixed }R .$$
So $Z_n\ge\sqrt{\varrho_R}\sqrt{\frac43b_n}-t_n-o_p(1)\ge\Phi_n-\delta-(1-\sqrt{\varrho_R})\frac2{\sqrt3}-o_p(1)$. Let $R\to\infty$, so that $\varrho_R\to1$, and $\delta\to0$: $(\Phi_n-Z_n)^+\to0$ in probability.

**Expectations.** $Z_n\ge-D(G_*)/\gamma_n-\frac1n$, and $\mathbb E(D(G_*)/\gamma_n)^2=O(1/\log m_0)$. As $\Phi_n$ is bounded, $(\Phi_n-Z_n)^+$ is bounded by a constant plus $|D(G_*)|/\gamma_n$, so it is uniformly integrable. This proves (a). Under (T) or (P), by Lemma 5 with $\epsilon=\frac12$, Lemma 1(i) and Lemma 4 with $R$ fixed, $Z_n\le C$ whp. Always $Z_n\le\inf M/\gamma_n\le C\sqrt{m_0}$, since $L\ge0$. So $Z_n^+$ is uniformly integrable as well. This proves (b). $\square$

*Simplifications in the [Lean proof](../lean/RegularSecond/LineFormula/Main.lean).*
- *Far part.* One random variable $\xi_R\ge0$ with $\mathbb E\xi_R\le\epsilon_R\gamma_n$ bounds $-D^{\rm far}$ for all grids at once. This replaces events, and gives the $L^1$ statement directly.
- *Origins without a mesh.* In each box of side $n^{-6}$ in $(h,a)$ take one grid of the family itself. If no two observations are within $n^{-4}$, the loss of any other grid in the box is at most a little lower, by a deterministic inequality.
- *Light bins* in $[-R,R]$, with fewer than $m_0^{1+\rho}$ expected observations, cost $O(m_0^\rho/n)$ for every sample.
- *Free and fixed origin* are one case, since moving $a$ to $[0,h)$ changes neither loss nor risk.

## 6. Proof of Proposition 2

Let $\psi=\inf_{\mathcal G_n}L$, and $\psi^{(k)}$ the same with $X_k$ replaced by an independent copy. By Efron-Stein $\mathrm{Var}\psi\le\sum_k\mathbb E\big[(\psi^{(k)}-\psi)^+\big]^2$. Take $G\in\mathcal G_n$ with $L(G)\le\psi+n^{-9}$. By Lemma 5 whp $h\asymp n^{-1/3}$, since $\psi\le L(G_*)\le\inf M+\frac12c_{1/2}\frac{m_0}n$ whp, as shown below. By (3) replacing one point changes $L(G)$ by at most $\frac1{n^2h}(4\max_j|N_j-\lambda_j|+2)$. By KMT and the modulus of $B(F)$, whp $|N(I)-nP(I)|\le Cn^{1/3}\sqrt{\log n}$ for all intervals of length $\le Cn^{-1/3}$. So whp $(\psi^{(k)}-\psi)^+\le Cn^{-5/3}n^{1/3}\sqrt{\log n}$. Off that event $0\le\psi^{(k)}\le L^{(k)}(G_*)\le Cn^{1/3}$, which is harmless. So $\mathrm{Var}\psi\le Cn\cdot n^{-8/3}\log n\le C\gamma_n^2$.

*The fixed grid.* $|D(G_*)|\le\epsilon m_0/n$ whp for each $\epsilon>0$. For independent Poisson counts and $p\ge2$ Rosenthal's inequality gives, with $Y_j=(N_j-\lambda_j)^2$,
$$\mathbb E\Big|\sum(Y_j-\lambda_j)\Big|^p\le C_p\Big[\Big(\sum(3\lambda_j^2+\lambda_j)\Big)^{p/2}+\sum(\lambda_j^p+\lambda_j)\Big]\le C_p(n\sqrt h)^p .$$
So by Markov $|\sum(Y_j-\lambda_j)|\ge\epsilon n$ has probability at most $C_{p,\epsilon}h^{p/2}$, for every $p$, and conditioning on the sample size costs a factor $C\sqrt n$. Divide by $n^2h$.

For the densities in Q9 $\Gamma_n\ge n^{-5/6+c}$, so $\mathbb EZ_n\to\infty$ faster than any power of $\log n$ while $\mathrm{Var}Z_n\le C$. Chebyshev gives $Z_n\to\infty$ in probability. $\square$

## 7. Proof of the corollary

(a) is (1c). (b) By (1) and (1a) $M=M^\circ-\|f\|^2/n+O(m_0^{-2-\alpha})$ for $|\mu/m_0-1|\le\frac12$, $M^\circ=\frac\mu n+\frac A{12\mu^2}$, uniformly in $\beta$, and
$$\frac{c(\mu-m_0)^2}{m_0n}\le M^\circ-\min M^\circ\le\frac{C(\mu-m_0)^2}{m_0n}.\tag{8}$$
Put $\delta_n=3\gamma_n+Cm_0^{-2-\alpha}$. On $\mathcal L_3$ also $M\ge\inf_{\mathcal G_n}M$, so $M^\circ(\mu)$ lies in one interval of length $\delta_n$. As $M^\circ$ is convex in $\mu$ with $\frac{d^2M^\circ}{d\mu^2}\ge\frac c{m_0n}$, such $\mu$ lie in two intervals of length at most $C\sqrt{\delta_nm_0n}\le m_0^{1-\alpha/2+o(1)}$. Then $N_n(3)\le m_0^{1-\alpha/2+o(1)}$. (c) The upper bound is (b). The error is now $O(n^{-5/6})=o(\gamma_n)$, so by (8) for each $t>0$ and large $n$ the level set contains all $(m,0)$, $|m-m_0|\le m_0^{3/4}$. So $\liminf\Phi_n\ge1-t$.

(d) By (1) $M_n(G)-M_{n+1}(G)=\frac{\mu-\|f_G\|^2}{n(n+1)}$. This is at least $-\frac C{n^2}$, and at most $\frac{Cm_0}{n^2}$ if $M_{n+1}(G)\le\inf M_{n+1}+4\gamma_{n+1}$. So $\inf M_n\le\inf M_{n+1}+\frac{Cm_0}{n^2}$, and for $t\le3$
$$M_n(G)\le\inf M_n+t\gamma_n\ \Rightarrow\ M_{n+1}(G)\le\inf M_{n+1}+t\gamma_n+\frac{Cm_0}{n^2}\le\inf M_{n+1}+(t+s_n)\gamma_{n+1},\quad s_n\le\frac{C\sqrt{m_0}}n .$$
Here $\gamma_n/\gamma_{n+1}=1+O(1/n)$. So $N_n(t)\le N_{n+1}(t+s_n)$, and $\Phi_{n+1}\ge\Phi_n-o(1)$. In the same way $N_{n+1}(t)\le N_n(t+s_n')$. A bounded sequence with increments tending to $0$ has a closed interval as its set of limit points. $\square$

## 8. Theorem 3: one density with all values

By Corollary (a), (d) and Theorem 1 (the support is compact, so (T) holds) it is enough that, for each of the families in question, $\Phi_n$ has the limit points $0$ and $2/\sqrt3$.

### 8.0 A simpler proof, the one in Lean

The [Lean proof](../lean/RegularSecond/LineValues/Main.lean) uses one density for all three families and only two types of stage. It replaces 8.1 to 8.3.

- *Perturb where the density is constant.* Let $f_0$ be constant near $0$, and let every stage be $r=\varphi'$ with $\varphi\in C_c^\infty$, on disjoint supports that move towards $0$. For small $h$ each bin meets at most one non-constant part. So all cross terms vanish, and $E$ is the sum of the $E$ of the parts, with $\int r^2-\frac1h\sum_k(\varphi(e_{k+1})-\varphi(e_k))^2$ for a stage, $e_k$ the edges.
- *High.* Lenses at $\frac jN$ and $\frac{2j}N$, with $\epsilon=j^{-2}$, $w=j^2(\frac N\mu-1)$ and $T(w)=3w^2+\epsilon w^3+16(1+\epsilon w)$. The squared heights are $8-(T(u)-T(0))$ and $8+2(T(\frac v2)-T(0))$ near the centers. If the edges at $u$ and $v$ are $j$ apart, then $v-u=w$, and by convexity
$$8-T(u)+T(0)+8+2T(\tfrac v2)-2T(0)=2T(\tfrac v2)-T(u)\le T(v-u)=T(w),$$
with equality at $u=w$, $v=2w$. That is a grid with origin $0$. So fixed origin, free origin and the integer menu all attain the same flat level.
- *Low.* $\varphi=b\,\psi(x)\cos(\pi Nx)$ with a fixed bump $\psi$, $N=M^5$, $b=M^{-11}$. Summation by parts shows that all grids with $|\mu-N|\ge T_0$ are worse by at least $\frac12b^2N^2\int\psi^2$, with $T_0$ free of $N$. So the level sets meet at most $2T_0+2$ cells.
- *Half-line.* Take $f_0$ constant to the left of $1$ and cut the density at $0$. For origin $0$ nothing changes in $E$.

### 8.1 Stages

*Start.* On $\mathbb R$ let $f_0$ be the piecewise linear density with values $0,\frac23,0$ at $-1,1,2$. On $[0,\infty)$ let $f_0$ have values $\frac25,\frac45,0$ at $0,1,2$. So $f_0$ has slope $a>0$ on $[\frac12,1]$ and is bounded below on $\Omega\cap[-\frac14,1]$.

*Stages.* $f=f_0+\sum_{i\ge1}r_i$, $g_i=f_0+\sum_{l<i}r_l$, $B_i=\int g_i'^2$. Stage $i$ has an even integer $N=N_i$, chosen after the earlier stages and as large as needed, and $n_i=\lceil6N^3/B_i\rceil$. The stages run through the three types below, each infinitely often. Every $r_i$ is supported in $\Omega\cap[-\frac14,1]$, has $\int r_i=0$ and bounded support, and
$$\|r_i\|_2\le2^{-i}N_{i-1}^{-2},\qquad\|r_i'\|_2\le2^{-i},\qquad\|r_i\|_\infty\le2^{-i-1}\min_{\Omega\cap[-1/4,1]}f_0.\tag{9}$$
So $f\in H^1(\Omega)$ is a density with compact support. $g_i$ is Lipschitz and $g_i'$ has bounded variation, so $g_i$ satisfies (S), with constants $C_i$ that depend on the earlier stages only. "$N$ large" may depend on $C_i$, and we take $C_i\le(\log N_i)^{1/4}$.

*The risk at stage $i$.* As $B_i\to A$, $m_0(n_i)/N_i\to1$, and $\gamma_{n_i}\asymp N^{-5/2}\sqrt{\log N}$. By (2) for the fixed $f$, for large $i$ the level sets $\mathcal L_3$ lie in $|\mu/N-1|\le\frac1{100}$. Only such grids are considered. The later stages have norm at most $2N^{-2}$ in total and change $E(G)$ by at most $CN^{-1}N^{-2}$. As $\|g+r-(g+r)_G\|^2=\|g-g_G\|^2+2\langle g-g_G,r\rangle+\|r\|^2-\|r_G\|^2$, (1) and (1a) give, with $\mathcal R(\mu)=\frac\mu n+\frac{B_i}{12\mu^2}$ and $\kappa_i$ free of $G$,
$$M(G)=\kappa_i+\mathcal R(\mu)+2\langle g_i-(g_i)_G,r_i\rangle-\|(r_i)_G\|^2+O(C_iN^{-5/2}),\qquad C_iN^{-5/2}=o(\gamma_{n_i}).\tag{10}$$

### 8.2 Type L: one wave, value near $0$, for all kinds of origin

$$r_i=\frac b{2\pi N}\sin(2\pi Nx)1_{[1/2,1]}(x),\qquad b=N^{-1/4}\le2^{-i-1}a .$$
It vanishes at $\frac12$ and $1$ since $N$ is even, and has whole periods. $u=g_i'$ on $[\frac12,1]$ is $a$ plus the earlier waves, so $\frac a2\le u\le\frac{3a}2$.

**Lemma 6.** Let $g$ be Lipschitz on $\Omega$, with $u=g'$ of bounded variation on an interval $I\subset\Omega$, $w=\frac b{2\pi\nu}\sin(2\pi\nu x)1_I$ with $w=0$ at the ends of $I$. For all allowed grids with $|\mu/\nu-1|\le\frac1{10}$, with $t=\mu-\nu$,
$$2\langle g-g_G,w\rangle=-\frac b{2\pi^2\nu\mu}\int_Iu(x)\cos(2\pi(tx-\beta))\,dx+O(C_gb\nu^{-3}).$$

*Proof.* On a bin in $I$ with center $c$, $g-g_G=u(x)(x-c)+O(h\,\mathrm{var}_{\rm bin}u)$. Summed against $|w|\le b/\nu$ the error is $O(h^2b\nu^{-1}\mathrm{var}_Iu)$. The at most two bins that contain an end of $I$ contribute $O(h\cdot h\cdot b/\nu)$. And $x-c=h\,\mathrm{saw}(\mu x-\beta)$ with $\mathrm{saw}(y)=\{y\}-\frac12=-\sum_{k\ge1}\frac{\sin2\pi ky}{\pi k}$. The product of the $k$th term with $\sin(2\pi\nu x)$ is half the difference of cosines of frequencies $k\mu-\nu$ and $k\mu+\nu$. For all of them except $k=1$, $k\mu-\nu=t$, the frequency is at least $ck\nu$, and the integral against $u1_I$ is $O(C_g/(k\nu))$. With the factor $\frac1k$ these sum to $O(C_g/\nu)$. What remains is $2h\frac b{2\pi\nu}\cdot(-\frac1\pi)\cdot\frac12\int_Iu\cos(2\pi(tx-\beta))$. $\square$

Let $U=\int_{1/2}^1u\le\frac34a$. In (10) $\|(r_i)_G\|^2\le\|r_i\|^2\le b^2N^{-2}=o(bN^{-2})$. The grid $(N,0)$, which is in every family, has
$$M(N,0)\le\kappa_i+\min\mathcal R-\frac{bU}{2\pi^2N^2}+o(bN^{-2}).$$
Let $|t|\ge\frac12$, any $\beta$. As $\int_{1/2}^1(1-\cos(2\pi(tx-\beta)))dx\ge\frac12-\frac{|\sin(\pi t/2)|}{\pi|t|}\ge\frac12-\frac{\sqrt2}\pi>0.049$, the integral in Lemma 6 is at most $U-0.024a$. With $\frac N\mu\le\frac{100}{99}$, $\frac N\mu(U-0.024a)\le U-0.016a$. So
$$M(G)\ge M(N,0)+c\,a\,bN^{-2}\quad\text{for all allowed }G\text{ with }|\mu-N|\ge\tfrac12,\qquad bN^{-2}=N^{-9/4}\gg\gamma_{n_i}.$$
So the level sets $\mathcal L_t$, $t\le3$, meet at most two cells, and $0\le\Phi_{n_i}\le\sqrt{\frac43\log2/\log m_0}\to0$, for origin $0$ and for free origin. The level sets do contain intervals of $\mu$, which does not matter for the count. (9) holds for large $N$.

### 8.3 Types H$_0$ and H$_1$: lenses, value near $2/\sqrt3$

Let $j=\lceil N^{1/(i+8)}\rceil\ge5$ and $\kappa^2=\frac{B_i}{24N^3j^4}$, so $\kappa^2=\frac{1+O(N^{-3})}{4nj^4}$. Put $w=j^2(\frac N\mu-1)$ and
$$\mathcal T(w)=3w^2+\frac{w^3}{j^2}+2\Big(1+\frac w{j^2}\Big).$$
With $\sigma=\frac N\mu-1$, direct computation gives for $n=6N^3/B_i$
$$\mathcal R(\mu)-\min\mathcal R=\frac\mu{2n}(3\sigma^2+\sigma^3)=\frac\mu{2nj^4}\Big(\mathcal T(w)-\frac{2N}\mu\Big).\tag{11}$$
Rounding $n$ changes $\mathcal R$ by $O(N^{-5})$.

*Lenses.* $r_i=\phi'$ with $\phi\in C_c^\infty$ a sum of one or two *lenses* $\kappa\theta(jN(x-x_*))$, $\theta\in C_c^\infty(-1,1)$. A lens has width $2/(jN)<h$, so at most one edge $e$ of a grid lies in it. The bins to the left and right of $e$ have $\int r_i=\pm\phi(e)$. So $\|(r_i)_G\|^2=2\mu\sum_e\phi(e)^2$, provided no bin touches two lenses. The cross term in (10) is a constant minus $2\sum_e\phi(e)(g_{i,\rm left}-g_{i,\rm right})=O(\kappa C_iN^{-1})=O(C_iN^{-5/2})$. So if the edges are at $v$ in the coordinate $jN(x-x_*)$ of their lens,
$$M(G)=\kappa_i'+\mathcal R(\mu)-\frac\mu{2nj^4}\sum_{\rm lenses}\theta(v)^2+o(\gamma_{n_i})=\lambda+\frac\mu{2nj^4}\Big(\mathcal T(w)-\sum_{\rm lenses}\theta(v)^2\Big)+o(\gamma_{n_i}),\tag{12}$$
$\lambda=\kappa_i'+\min\mathcal R-\frac N{nj^4}$. Also $\|r_i'\|_2^2=\kappa^2(jN)^3\sum\|\theta''\|^2\le CB_i/j$, $\|r_i\|_2^2\le C\kappa^2jN\le CN^{-2}$ and $\|r_i\|_\infty\le C\kappa jN\le CN^{-1/2}$, if $\theta$ and its first two derivatives are bounded uniformly in $j$. So (9) holds for large $N$.

**Claim.** The lenses can be chosen so that for every grid of the family $\sum\theta(v)^2\le\mathcal T(w)$, and for each $w$ with $|w|\le\frac18$ some grid of the family with this $\mu$ has equality.

Given the claim, $\inf M=\lambda+o(\gamma_{n_i})$, and each cell with $|\mu-N|\le\frac N{9j^2}$ meets $\mathcal L_t$ for every $t\ge s_i$, some $s_i\to0$. So $N_{n_i}(s_i)\ge\frac N{9j^2}-2=m_0^{1-\frac2{i+8}-o(1)}$ and $\Phi_{n_i}\ge\sqrt{\frac43(1-\frac2{i+8})}-o(1)\to\frac2{\sqrt3}$.

**Type H$_0$, origin $0$.** One lens at $x_*=\frac jN$, $\theta=\chi\sqrt{\mathcal T}$, with $\chi$ smooth, $0\le\chi\le1$, $\chi=1$ on $[-\frac58,\frac58]$ and $0$ near and outside $\pm1$. The edge $\frac j\mu$ is at $v=jN(\frac j\mu-\frac jN)=w$. So for $|w|\le\frac18$ there is equality, and $\theta(v)^2\le\mathcal T(w)$ whenever the edge in the lens has index $j$. Let its index be $k\ne j$. Then $\frac N\mu=\frac{j+v/j}k$ with $|v|\le1$, which gives $|\frac N\mu-1|\ge\frac1{2j}$, so $|w|\ge\frac j2$. As $|\sigma|\le\frac1{99}$, $\mathcal T(w)\ge2.9w^2+1.9\ge20$, while $\theta^2\le\max_{[-1,1]}\mathcal T\le5.2$. $\square$

**Type H$_1$, free origin on $\mathbb R$.** One lens would not do: every grid could put an edge at its highest point. We use a second lens that holds the origin in place, and shape the two together. Lens $1$ is at $x_1=0$, lens $2$ at $x_2=\frac jN$, with
$$\theta_1(u)^2=\eta(u)^2(1-u^2),\qquad\theta_2(v)^2=\chi(v)^2S(v),\qquad S(v)=\min_{|y|\le1}\big[\mathcal T(y)-1+(v-y)^2\big].$$
$\eta$ is smooth, $1$ on $[-\frac12,\frac12]$ and $0$ outside $(-\frac34,\frac34)$, $0\le\eta\le1$, and $\chi$ is as before.

*$S$ is smooth.* $y\mapsto\mathcal T(y)-1+(v-y)^2$ has second derivative $8+\frac{6y}{j^2}>7$, and derivative zero where $v=y+\frac12\mathcal T'(y)=4y+\frac{3y^2}{2j^2}+\frac1{j^2}$. For $|v|\le1$ the solution $y(v)$ is in $(-1,1)$, and is smooth with derivatives bounded uniformly in $j\ge5$. $S\ge\min\mathcal T-1\ge\frac12$, so $\theta_2$ is as required. Taking $y=\frac v4$, $S(v)\le\frac34v^2+1+\frac{0.52}{j^2}\le1.8$ for $|v|\le1$.

*Upper bound.* Let $\mathcal T=\mathcal T(w)$ for the given grid, $|\sigma|\le\frac1{99}$. If edges of index difference $k$ are at $u$ in lens $1$ and $v$ in lens $2$, then $\frac N\mu=\frac{j+(v-u)/j}k$ with $|v-u|\le2$. If $k\ne j$ this gives $|\frac N\mu-1|\ge\frac1{2j}$ for $j\ge5$, so $|w|\ge\frac j2>1$. If $k=j$, then $v-u=w$.
- $|w|\ge1$: $\mathcal T\ge2.9+1.9>1+1.8\ge\theta_1^2+\theta_2^2$.
- $|w|\le1$ and no edge in lens $1$: $\mathcal T\ge2(1-\frac1{25})>1.8\ge\theta_2^2$. The same if there is none in lens $2$.
- $|w|\le1$, edges in both. Then $v=u+w$, and taking $y=w$ in $S$, $\theta_1(u)^2+\theta_2(v)^2\le1-u^2+\mathcal T(w)-1+u^2=\mathcal T(w)$.

*Equality.* Let $|w|\le\frac18$, $v=w+\frac12\mathcal T'(w)$ and $u=\frac12\mathcal T'(w)=3w+\frac{3w^2}{2j^2}+\frac1{j^2}$. Then $|u|\le\frac12$ and $|v|\le\frac58$, so $\eta=\chi=1$, the minimum in $S(v)$ is at $y=w$, and $\theta_1^2+\theta_2^2=\mathcal T(w)$. The grid with this $\mu$ and an edge at $\frac u{jN}$ has its $j$th next edge at $v$ in lens $2$. $\square$

The supports are in $[-\frac14,\frac14]$, and no bin touches both lenses, since $\frac jN-\frac2{jN}>2h$. On $\mathbb R$ use the types L, H$_0$, H$_1$, on $[0,\infty)$ the types L, H$_0$. At a stage of type H$_0$ nothing is claimed for free origin, and conversely. This proves Theorem 3. (On $[0,1]$, L and H$_0$ with $f_0=\frac23(1+x)$ give Theorem 2 of [regular-formula.md](regular-formula.md) again.) $\square$

## 9. Proof of Theorem 4

**(a)** $\mathcal L_t(\mathcal G)\subset\mathcal L_{t+d_n}(\mathcal G')$, so $N_n(t)\le N_n'(t+d_n)$ and $\Phi_n\le\Phi_n'+d_n$. The second claim is Theorem 1(b) for both families. **(b)** is Corollary (c), and $d_n\to0$ by (8) and the error $O(n^{-5/6})$ in (1a).

**(d)** Let $|\mu/m_0-1|\le\frac12$, $f=0$ outside $[-K,K]$. By (4) some $G'\in\mathcal F_n$ has edges within $\eta=C_Kn^{-1/6}h$ of those of $G$ of the same index, in $[-K-1,K+1]$. (An edge at $0$ is not moved if $\beta=0$.) Then
$$E(G')\le E(G)+C\eta hA .\tag{13}$$
Indeed $E(G')\le\|f-s\|^2$ for the step function $s$ on $G'$ that has on the $k$th bin the value of $f_G$ on the $k$th bin of $G$. It differs from $f_G$ only on intervals of length $\le\eta$ at the edges, where $(f-s)^2\le2h\int f'^2$ over the two neighbouring bins. So $E(G')-E(G)=O(n^{-1/6}h^2)=O(n^{-5/6})$ and $M(G')\le M(G)+O(n^{-5/6})$, that is $s_n\gamma_n$ with $s_n=O((\log n)^{-1/2})$. So $d_n\le s_n$, and as $|\mu-\mu'|\le1$, $N'_n(t)\le3N_n(t+s_n)$. Hence $\Phi'_n\le\Phi_n+o(1)$. The converse is (a). $\square$

**(c) The Lean construction.** [Split.separation](../lean/RegularSecond/Split/Main.lean) strengthens the two examples below. One density supported in $[0,4]$ works on both domains. Along one sequence of sample sizes the integer value tends to $1$ and both continuous values tend to $0$. Along another, the integer value tends to $0$ and the fixed-origin continuous value tends to $1$. In each comparison both $d_n$ and the expected hindsight loss difference divided by $\gamma_n$ tend to $+\infty$.

Start with a smooth density constant near $1,2,3$. A stage places [two tapered waves](../lean/RegularSecond/Split/Wave.lean) near $2$ and $3+z/N$ with $z=1/2$ or $0$. Their projections reinforce each other at $\mu=N+z$. At the opposite fractional part, the two squared cosines add to one up to a small error. For $z=1/2$ this leaves many competitive integer widths. For $z=0$ a [localized perturbation](../lean/RegularSecond/Split/Lens.lean) near $1+1/(2N)$ favors half-integers while remaining invisible to the anchored integers. The [cell bounds](../lean/RegularSecond/Split/Profiles.lean) give $N^{3/4+o(1)}$ competitive cells on one search and at most $N^{o(1)}$ on the other. The stages alternate. Each leaves smaller flat neighborhoods for later stages and a [bias tolerance](../lean/RegularSecond/Split/Step.lean) that preserves its comparison in the limit.

**(c) Separate paper constructions.** *Base.* Let $\Omega=\mathbb R$ or $[0,\infty)$, $a_i=2^{-i-3}$, and let $\Lambda_i$, $i\ge0$, be the tent on $[4i,4i+4]$ with slopes $\pm a_i$. $f_0=\sum_{i\ge0}\Lambda_i$ is a density since $\sum4a_i=1$. Its tails are exponential in $|x|$. Jumps of $f_0'$ are at most $2a_i$ at $4i,4i+2,4i+4$, so $\omega(\delta)^2\le C\delta\sum a_i^2$ and (S) holds. Stages $i\ge1$, $N_i$, $n_i$, $g_i$, $B_i$ and (10) are as in 8.1, with (9) read as: $\|r_i\|_2\le2^{-i}N_{i-1}^{-2}$, $\|r_i'\|_2\le2^{-i}$, and $|r_i|\le\frac12f_0$ on disjoint supports. As $a_i$ is fixed before $N_i$, constants $C_i$ may contain $1/a_i$. Below $I_i$ is an interval that starts at $4i$, inside the rising half of $\Lambda_i$, so $g_i'=a_i$ is constant on it. A wave with slope amplitude $b\le\frac12a_i$ that vanishes at $4i$ has $|r_i|\le b(x-4i)\le\frac12f_0$.

*Example A: value $1$ on the menu, $0$ over all grids.* $r_i=\frac b{2\pi\nu}\sin(2\pi\nu x)1_{I_i}$, $\nu=N+\frac12$, $I_i=[4i,4i+2]$, $b=N^{-1/4}$. It vanishes at the ends of $I_i$, has $2N+1$ periods, and $\|r_i'\|^2=b^2$.
- *All grids, any origin.* By Lemma 6 the term $-\frac{ba_i}{2\pi^2\nu\mu}\int_{I_i}\cos(2\pi(tx-\beta))dx$, $t=\mu-\nu$, is $-\frac{ba_i}{\pi^2\nu^2}$ at $(\nu,0)$. For $|t|\ge\frac12$ the integral is at most $\frac1{\pi|t|}\le\frac2\pi$ in place of $2$. So as in 8.2 $(\nu,0)$ beats all grids with $|\mu-\nu|\ge\frac12$ by at least $c\,a_ibN^{-2}\gg\gamma_{n_i}$, and $\Phi^{\rm all}_{n_i}\to0$.
- *Menu.* Let $\mu\in\mathbb N$, $\beta=0$. The ends of $I_i$ are edges, $g_i-(g_i)_G=a_ih\,\mathrm{saw}(\mu x)$ on $I_i$, and $\int_{I_i}\sin(2\pi k\mu x)\sin(2\pi\nu x)dx=0$ for all $k$, because $k\mu\pm\nu$ are half-odd integers and $I_i$ has length $2$. So $\langle g_i-(g_i)_G,r_i\rangle=0$ exactly. The bin averages of $r_i$ are at most $\frac b{2\pi\nu}\big|\frac{\sin(\pi\nu/\mu)}{\pi\nu/\mu}\big|\le\frac{Cb|\mu-\nu|}{N^2}$, so $\|(r_i)_G\|^2\le Cb^2(\mu-\nu)^2N^{-4}$. By (10) and (8), as $b\to0$, $M=\kappa_i+\min\mathcal R+(1+o(1))(\mathcal R(\mu)-\min\mathcal R)+O(b^2N^{-4})+O(C_iN^{-5/2})$. So, as in Corollary (c), $N^{\rm menu}_{n_i}(t)=m_0^{3/4+o(1)}$ for each fixed $t\in(0,3]$, and $\Phi^{\rm menu}_{n_i}\to1$. Also $d_{n_i}\ge c\,a_ibN^{-2}/\gamma_{n_i}\to\infty$.

*Example B: value $0$ on the menu, $1$ over all widths, origin $0$.* $r_i=w_i+\phi_i'$ with $w_i=\frac b{2\pi N}\sin(2\pi Nx)1_{I_i}$, $I_i=[4i,4i+1]$, $b=N^{-2/5}$, and one flat lens near $1$,
$$\phi_i(x)=\sqrt{\varepsilon/n_i}\;\theta\big(N(x-1)-\tfrac12\big),\quad\varepsilon=N^{-1/10},\quad\theta\in C_c^\infty(-\tfrac14,\tfrac14),\ 0\le\theta\le1,\ \theta=1\text{ on }[-\tfrac18,\tfrac18].$$
The lenses of different stages have disjoint supports if $N_i$ grows fast, and near $1$ $f_0\ge\frac18$. $\|\phi_i''\|^2=C\varepsilon N^3/n_i\le C\varepsilon B_i\to0$. As in 8.3 the lens adds $-\frac{2\mu\varepsilon}n\theta(\tau)^2+O(C_iN^{-5/2})$ to $M$, $\tau=N(e-1)-\frac12$ for the edge $e$ in its support, if any.
- *Menu.* For $\mu\in\mathbb N$ the edges next to $1$ are $1$ and $1\pm\frac1\mu$, so $\tau=-\frac12$, or $|\tau|>\frac14$, and the lens is not seen. By Lemma 6 with $u=a_i$ the wave adds $-\frac{ba_i}{2\pi^2N^2}$ at $\mu=N$ and $O(C_ibN^{-3})$ at all other integers, since $\int_{I_i}\cos(2\pi tx)dx=0$ for integers $t\ne0$. As $\|(w_i)_G\|^2\le Cb^2((\mu-N)^2+N)N^{-4}$, whose first part is $o(\mathcal R(\mu)-\min\mathcal R)$ and whose second is $o(\gamma_{n_i})$, $N$ beats all other integers by $c\,a_ibN^{-2}\gg\gamma_{n_i}$. So $\Phi^{\rm menu}_{n_i}\to0$.
- *All widths, origin $0$.* Put $\mathcal R_\varepsilon(\mu)=\frac{(1-2\varepsilon)\mu}n+\frac{B_i}{12\mu^2}$, with minimum at $\mu_1=N(1-2\varepsilon)^{-1/3}(1+O(N^{-3}))$, so $\mu_1-N\ge\frac23\varepsilon N$. For every grid
$$M(G)\ge\kappa_i+\mathcal R_\varepsilon(\mu)-\frac{Cb}{N^2(1+|\mu-N|)}-\frac{Cb^2((\mu-N)^2+N)}{N^4}-o(\gamma_{n_i}),$$
with equality up to the wave terms and $o(\gamma_{n_i})$ when $|\tau|\le\frac18$. For $|\mu-\mu_1|\ge\frac13\varepsilon N$ the excess $\mathcal R_\varepsilon(\mu)-\min\mathcal R_\varepsilon\ge c(\mu-\mu_1)^2N^{-4}$ is at least $c\varepsilon^2N^{-2}=cN^{-11/5}$. It dominates $bN^{-2}=N^{-12/5}$, and also the second wave term, since $(\mu-N)^2\le C(\mu-\mu_1)^2$ there and $b\to0$. For $|\mu-\mu_1|<\frac13\varepsilon N$, $|\mu-N|\ge\frac13\varepsilon N$ and the wave terms are at most $CbN^{-3}\varepsilon^{-1}+Cb^2\varepsilon^2N^{-2}=O(N^{-33/10}+N^{-3})=o(\gamma_{n_i})$. The edge $\frac k\mu$ has $\tau=0$ at $\mu=k/(1+\frac1{2N})$, with gaps less than $1$, so every cell near $N$ contains a $\mu$ with $\tau=0$. So $\inf M=\kappa_i+\min\mathcal R_\varepsilon+o(\gamma_{n_i})$, and by (8) for $\mathcal R_\varepsilon$ the level sets $\mathcal L_t$ have $m_0^{3/4+o(1)}$ cells for each fixed $t\in(0,3]$. So $\Phi^{\rm all}_{n_i}\to1$. And $d_{n_i}\gamma_{n_i}\ge\min\mathcal R-\min\mathcal R_\varepsilon-CbN^{-2}-o(\gamma_{n_i})\ge c\varepsilon N^{-2}\gg\gamma_{n_i}$. $\square$

## 10. What is cited

- KMT for the uniform empirical process, through $F$. Laurent and Massart (2000). Chernoff, Bernstein, the Riemann-Lebesgue lemma. The lower tail of sums of independent nonnegative variables, $\exp(-t^2/(2\sum\mathbb EY_j^2))$.
- From [regular-formula.md](regular-formula.md): Lemma 3 there (maxima of quadratic Gaussian forms, in Lean), with Maurey's inequality behind it, and the variance bound (1d).
- From [regular-second-order-line.md](regular-second-order-line.md): Q1, the measurability in Q3, and Q9 in Proposition 2 (in Lean as [threshold_sharp](../lean/RegularSecond/Sharp/Moment.lean)).
- Only in Proposition 2: the inequalities of Efron-Stein and Rosenthal.

Not used: Giné-Latała-Zinn, comparison theorems for Gaussian maxima, Hölder and shells for the tail.

## 11. What is open

- The value of $\Gamma_n/\gamma_n$ when (T) fails. Theorem 1(a) gives $\Phi_n$ as a lower bound. The far pieces add to it, and no formula is given.
- Whether (T) can be weakened for a family between (P) and all grids, for instance origin $0$ with $e^{(\log n)^2}$ widths.
- Theorem 4(c), second example, for free origin.
- A menu of polynomial size as in 4(d) for densities with unbounded support. (13) needs edges that stay close on the whole support.
- Whether $\sqrt{\frac23(3-s)}$ is attained in $H^s$, $1<s<\frac32$.
- A referee. In Lean, what the status line names as on paper only.

## 12. Checks

Scripts in [formula-line](../sim/regular/formula-line/). Densities are piecewise linear, plus one wave where stated. On $[0,\infty)$ $f(0)=\frac2{13}>0$.

- [lens.py](../sim/regular/formula-line/lens.py), the two lenses in 8.3. Profile: $\sup_u[\theta_1(u)^2+\theta_2(u+w)^2]-\mathcal T(w)$ is $0$ up to $2\cdot10^{-8}$ (mesh error) on $|w|\le\frac18$ and never positive on $-\frac{j^2}2\le w\le j^2$, for $j=3,5,10$. Exact risk on $\mathbb R$, $N=10^4$, $j=3$, least over the origin: it varies by $0.004\gamma_n$ over $N-137\le\mu\le N+141$, and is larger everywhere else (by $0.05$ to $0.09$ at $w=\pm0.4$, by $0.2$ to $0.27$ at $\pm0.6$, by $0.84$ and more from $|w|=1$ on). The best offset $u$ follows $3w+\frac1{j^2}$. The common level is $\lambda+0.11\gamma_n$, the constant part of the error in (12). One lens with origin $0$: varies by $0.003\gamma_n$ on the same range.
- [far.py](../sim/regular/formula-line/far.py), the far noise beyond $R=1$ in Section 5, exponential and Laplace, $m_0=30,100,300$: its mean is at most $0.02\sqrt V$ and its standard deviation $0.367$ to $0.372$ of $\sqrt V$, against $(\int_{|x|>R}f^2/\int f^2)^{1/2}=0.368$.
- [gain.py](../sim/regular/formula-line/gain.py) (five minutes), multinomial counts, each family against its own best fixed grid. "Depth" is the depth of the well of the wave in units of $\gamma_n$. "Model" is the mean of the largest of independent $N(0,V/3)$, one per cell, minus the exact excess risk. 200 samples for $m_0=60$, 48 for $m_0=300$.

| domain, wave | $m_0$ | depth | family | $\Phi_n$ | model | simulated gain$/\gamma_n$ (s.e.) |
|---|---|---|---|---|---|---|
| $\mathbb R$, none | 300 | | free origin | 0.863 | 0.760 | 1.227 (0.057) |
| | | | origin $0$ | 0.860 | 0.763 | 0.883 (0.042) |
| | | | integer menu | 0.859 | 0.762 | 0.787 (0.050) |
| $\mathbb R$, frequency $m_0$ | 60 | 0.50 | free origin | 0.447 | 0.387 | 0.709 (0.030) |
| | | | integer menu | 0.344 | 0.300 | 0.253 (0.022) |
| | 300 | 0.94 | free origin | 0.343 | 0.199 | 0.366 (0.044) |
| | | | origin $0$ | 0.343 | 0.195 | 0.292 (0.041) |
| | | | integer menu | 0 | 0.086 | 0.112 (0.029) |
| $[0,\infty)$, none | 300 | | origin $0$ | 0.840 | 0.739 | 1.106 (0.055) |
| | | | integer menu | 0.839 | 0.742 | 0.755 (0.054) |
| $[0,\infty)$, frequency $m_0+\frac12$ | 300 | 0.42 | origin $0$ | 0.434 | 0.374 | 0.592 (0.051) |
| | | | integer menu | 0.838 | 0.740 | 0.797 (0.060) |
| $[0,\infty)$, frequency $m_0$ | 300 | 0.42 | origin $0$ | 0.433 | 0.391 | 0.658 (0.045) |
| | | | integer menu | 0.425 | 0.363 | 0.372 (0.043) |

The integer menu agrees with the model. Continuous widths and free origin gain more at these sizes, because a cell holds more than one effective choice. That is a constant factor inside the logarithm, worth $O(1/\sqrt{\log m_0})$, so it goes away slowly. $\Phi_n$ is an asymptotic value and not a good approximation at such $m_0$. The table shows that the gain follows $N_n$ in all families. It does not pin down the limit.
- [menu.py](../sim/regular/formula-line/menu.py), Theorem 4(c), exact risk on $[0,\infty)$ with origin $0$ (A on $[1,3]$; B with the wave on $[2,3]$ and $\varepsilon=0.06$).

| example | $N$ | $\Phi^{\rm all}$ | $\Phi^{\rm menu}$ | $d_n$ |
|---|---|---|---|---|
| no wave | 8000 | 0.888 | 0.888 | 0.001 |
| A | 1000 | 0.136 | 0.861 | 0.73 |
| A | 8000 | 0 | 0.888 | 1.81 |
| B | 1000 | 0.880 | 0.704 | 3.48 |
| B | 8000 | 0.903 | 0.406 | 13.1 |

In B the wave is still shallow at these $N$. The limits $0$ and $1$ are proved, not seen.

## 13. Remarks on the older notes

- Section 6.0 of [regular-formula.md](regular-formula.md) added the stages $\rho_i$ to $f'$ instead of $f$. This is corrected.
- Section 8 of [regular-formula.md](regular-formula.md) asks for cover points inside the level set. One grid of the level set in each small box does this, and nothing has to be shown about the shape of the level set.
- Q2 (Giné-Latała-Zinn) is not needed for the lower bound in Q7: the grid is chosen from the points in $[-R,R)$, and the far noise at a grid chosen without looking at the far points is $O_p(\sqrt V)$.
- Q3 can be replaced by Lemma 4 above.
