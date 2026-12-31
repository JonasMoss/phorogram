# Uneven menus: equal spacing is asymptotically best among all menus

**Status.** Theorem 1 on a mesh and the lower bound of Corollary 3 are in **Lean** ([`menu_gap`](../lean/MenuSharp/Gap.lean), [`menu_sharp`](../lean/MenuSharp/Main.lean)), by the finite proof in [section 11](#11-theorem-1-in-lean). **Paper**: Theorem 1 for real points and Brownian motion, Corollary 2, Corollary 4 for the limiting curve, and the proof in sections 3 to 7. The paper proof was written by an AI agent (Claude) and [refereed](../reviews/uneven-menus-referee.md) by a second agent, who found no error. No human has read any of this. The paper proof is complete, given the results quoted in section 2. Three of them are in Lean (`slopes_agree`, `plain_cells`, `lawC_eq_zeta` with `phi_limit`). Three are on paper and were refereed by another agent: Theorem 2 of [equal-spacing.md](equal-spacing.md), Lemmas 10 and 11 of [limit-constants.md](limit-constants.md), and, for the histograms only, Theorem 2 of [score-knots.md](score-knots.md). The uniqueness of the ground state and section 9 of limit-constants.md are not used. Section 8 has small numerical tests.

$W$ is a Brownian motion. A finite partition $K$ costs $F(K)=\sum(\frac{L^3}{12}+\frac{(\Delta W)^2}L)$. For a finite set $t=\{t_0<\dots<t_m\}$ let $V(t)$ be the least cost of a chain in $t$ from $t_0$ to $t_m$. As in [score-knots.md](score-knots.md), 2.2, $\varphi_*(r)$ is the infimum of $\mathbb EV(t)/(t_m-t_0)$ over all $t$ with $m\le r(t_m-t_0)$. $\varphi(r)$ is the same for equal gaps $\frac1r$, and $C=\inf\varphi$ is the constant for free knots. $c>0$ is the limit of $\sqrt r(\varphi(r)-C)$ (`phi_limit`).

## 1. Results

**Theorem 1.** $\displaystyle\liminf_{r\to\infty}\sqrt r\,(\varphi_*(r)-C)\ge c$. Since $\varphi_*\le\varphi$, the limit exists and is $c$.

So equal spacing is asymptotically best among all menus that are fixed before the path is seen. Theorem 1 does not say that $\varphi_*(r)=\varphi(r)$ for any $r$.

**Corollary 2 (the best menus are nearly equally spaced).** Let $r_j\to\infty$, and let $t^j$ be patterns of length $\ell_j$ with $m_j\le r_j\ell_j$ cells and $\sqrt{r_j}(\mathbb EV(t^j)/\ell_j-C)\to c$. Then for every $\eta>0$ all but $o(r_j\ell_j)$ of the gaps of $t^j$ lie in $[\frac{1-\eta}{r_j},\frac{1+\eta}{r_j}]$, and $m_j/(r_j\ell_j)\to1$. So these gaps cover all but $o(\ell_j)$ of the length. (Lean has $m_j/(r_j\ell_j)\to1$ on a mesh, [`menu_count`](../lean/SmallClaims/MenuCount.lean). The gaps are on paper only.)

**Corollary 3 (histograms).** Let $f\in H^1[0,1]$ be a density that is not uniform, $T=n^{1/3}$, $O=C\int(f|f'|)^{2/3}$ and $J=\int f^{1/3}|f'|^{2/3}$. For $\lambda>0$ let $E_n(\lambda)$ be the infimum of $n^{2/3}\,\mathbb E\min\{\int(H-f)^2:H$ a histogram of the sample with knots in $S\}$ over all deterministic sets $S$ of at most $\lambda T$ knots. Then
$$\liminf_{\lambda\to\infty}\ \sqrt\lambda\,\Bigl(\liminf_{n\to\infty}E_n(\lambda)-O\Bigr)\ \ge\ cJ^{3/2}.$$
The menus of density $(1-\lambda^{-1/2})\rho_s+\lambda^{-1/2}$ with $\rho_s=f^{1/3}|f'|^{2/3}/J$ and $\lfloor\lambda T\rfloor-1$ cells attain this (`placed_risk` for $n\to\infty$, then `menu_score_attains`). So the score weight is asymptotically best among all menus, not only among those with a density. The order of the limits is $n$ first, then $\lambda$.

**Lean** for the lower bound ([`menu_sharp`](../lean/MenuSharp/Main.lean)): *for every density $f\in H^1[0,1]$ and $\varepsilon>0$, for all large $\lambda$ and then all large $n$, every set $S\subset[0,1]$ of at most $\lambda T$ knots has $n^{2/3}\,\mathbb E\min\ge O+(cJ^{3/2}-\varepsilon)\lambda^{-1/2}$.* The points $0$ and $1$ are always allowed and need not be counted. The proof uses Theorem 1 on a mesh ([`menu_gap`](../lean/MenuSharp/Gap.lean)): *for every $c'<c$ there are $R,L,\eta>0$ such that for all $r\ge R$ and every set of at most $r\ell$ allowed knots, the mean least cost of a normal walk of length $\ell\ge L$ with steps of variance at most $\eta/r$ is at least $(C+c'/\sqrt r)\ell$.* The step to histograms ([`menu_lower_of_gap`](../lean/MenuLower/Sharp.lean)) puts a price on each allowed knot. The best price loses nothing, since the bound $c/\sqrt r$ is convex in $r$.

**Corollary 4 (the constant).** Let $\beta$ be the mean of $\sum|\kappa_p|$ per unit length over the kinks of the limiting curve of section 4. Then $\beta$ is `kinkLim`, and $c=2\gamma\beta$ with $\gamma=-\zeta(\frac12)/\sqrt{2\pi}$.

## 2. What is quoted

* **(Q1)** `phi_limit`, `lawC_eq_zeta` (Lean): $c=2\gamma\beta_L$ with $\beta_L$ = `kinkLim`, the density of the kinks for a penalty on short bins that tends to zero last. Also $\varphi(r)\to C$, and $\mathbb E\inf F\ge C\ell$ on $[0,\ell]$ over all partitions. Lean has the last bound on every mesh (`best_mean_ge`). For real knots add them to the mesh and let the mesh tend to zero ([score-knots.md](score-knots.md), 2.2).
* **(Q2)** `slopes_agree` (Lean). *For all $\vartheta,A>0$ and $r_1\in(0,1]$ there are $x,\delta_0,L>0$ with the following property. Let $\delta\le\delta_0$, $\ell\ge L$, and let $H\delta\in[\frac{r_1}2,r_1]$. Let $\pi,\pi'$ be two partitions of $[0,\ell]$ with knots in $\delta\mathbb Z$ that are functions of the increments of the path on the mesh $\delta\mathbb Z$, with mean cost at most $A\ell$ and at most $x\ell$ above the mean of the least cost on the mesh. Then $\mathbb E\sum_k|m_k(\pi)-m_k(\pi')|\le\vartheta\ell$.* Here $m_k$ is the mean slope of the chord curve on the $k$th cell of length $H\delta$. This is uniform in $\delta$, $\ell$ and the partitions.
* **(Q3)** `plain_cells` (Lean). *For $\varepsilon>0$ there is $r_0$ such that for $r_1\le r_0$, small $\delta$ and $\ell\ge L(\delta)$ the plain optimal chain on the mesh has $\frac1\ell\mathbb E\sum_k|m_{k+1}-m_k|\ge\beta_L-\varepsilon$, with cells of length $r_1$.*
* **(Q4)** [equal-spacing.md](equal-spacing.md), Theorem 2 with section 3. *Let $P$ be periodic with mean gap $\bar g$, let $R$ be the two-sided Bessel(3) process from $0$, and $\psi_P(s)=\mathbb E\min_{q\in P}R(q-s)$. The mean of $\psi_P$ over a period is at least $\gamma\sqrt{\bar g}$.* The lower bound (1) there for the difference is used for Corollary 2 only.
* **(Q5)** [limit-constants.md](limit-constants.md), Lemma 10. *Almost surely for all $p\in\mathbb R$ and $K,\delta>0$: if $W(t)\le W(p)+K|t-p|$ for $|t-p|\le\delta$, then $W(t)\le W(p)-|t-p|^{0.6}$ for $t$ near $p$. The same for $-W$.* It is a statement about $W$ only.
* **(Q6)** The proof of Lemma 11 there. It uses only the properties (a) to (c) of Lemma 1 below, and one-sided limits of the slope.

(Q5) and (Q6) do not use uniqueness. I read both proofs again for this note and recomputed the exponents and the two square terms.

## 3. Stationary chains and their limits

**Set-up.** Let $\ell\in\mathbb N$, $\delta=2^{-n}$, and let $K=K(W)$ be a partition of $[0,\ell]$ with knots in $\delta\mathbb Z$ that is a measurable function of the increments of $W$ on the mesh $\delta\mathbb Z\cap[0,\ell]$. (An optimal chain in a set $t\subset\delta\mathbb Z$ is such a function, also on every finer mesh.) Let $W$ be a two-sided Brownian motion and $\tau$ independent of it, uniform on $\delta\mathbb Z$ modulo $\ell$ (or on $\mathbb Z$ modulo $\ell$, where this is said). $\hat K$ consists of the blocks $[i\ell-\tau,(i+1)\ell-\tau]$, $i\in\mathbb Z$, each with the partition $K$ of its own path. The pair $(W,\hat K)$, up to the height of $W$, is invariant under shifts by $\delta\mathbb Z$ (by $\mathbb Z$). Its cost per unit length is $e(\hat K)=\mathbb EF(K)/\ell\ge C$. Let $\hat c$ be its chord curve, linear on the bins and equal to $W$ on the knots. A sequence $\hat K_j$ is *nearly optimal* if $e(\hat K_j)\to C$, $\delta_j\to0$, $\ell_j\to\infty$.

*Given that some rule improves $\hat K$ by replacing knots at disjoint places, one after the other and each time with the stated gain, with a mean gain $g$ per unit length, $e(\hat K)\ge C+g$.* This is (Q1) on a long interval $[-\tau,i\ell-\tau]$, where the places near its ends are left out. $\hfill(3.1)$

**Lemma 1 (limits).** Let $\hat K_j$ be nearly optimal. Then $(W,\hat c_j,\hat K_j)$ is tight, for locally uniform convergence and convergence of closed sets. Every limit $(W,c,K)$ in law along a subsequence has almost surely the following properties.

* (a) $K$ is closed, unbounded in both directions and Lebesgue null. $c$ is in $H^1_{loc}$, affine on the gaps of $K$, and $c=W$ on $K$.
* (b) For $p<q$ in $K$ and every finite partition $\pi$ of $[p,q]$: $\int_p^qc'^2+\sum_{g\subset(p,q)}\frac{|g|^3}{12}\le F(\pi)$, with the sum over the gaps of $K$.
* (c) If in addition $|\kappa_p|\le\frac12(L+L')$ at every inner knot of a block, then $c'$ has locally bounded variation, $\mathbb E|dc'|((0,1))\le1$, and $|dc'|((a,b))\le b-a$ for all $a<b$ in $K$.

*Proof.* This is the first half of the proof of Lemma 9 in limit-constants.md, which does not use uniqueness. *Tightness.* The mean of $\int_{-R}^R\hat c_j'^2$ is at most $2Re(\hat K_j)$. $[R,2R]$ has no knot only if $R$ lies in a bin of length at least $R$, and this has probability at most $\sum_{L\ge R}L/\ell_j\le12e(\hat K_j)R^{-2}$ in the mean. At a knot $\hat c_j=W$. *(a).* Let the convergence be almost sure (Skorokhod). $c=W$ on $K$ and $c\in H^1_{loc}$. For fixed $x$ the path $W$ has almost surely no approximate derivative at $x$, so by Fubini this holds for almost every $x$. An $H^1$ function that agrees with $W$ on a set of positive measure would give an approximate derivative at almost every point of this set. So $K$ is null. *(b).* Let $p_j\to p$, $q_j\to q$ be knots. The cost of $\hat K_j$ on $[p_j,q_j]$ has a lower limit of at least the left side, since energy is weakly lower semicontinuous and every gap is a limit of bins. If (b) failed with positive probability, there would be $\eta,R>0$ such that for large $j$, with probability at least $\eta$, two knots of $\hat K_j$ in $(-R,R)$ allow a finite partition between them that is cheaper by $\eta$. By stationarity (use centres in $4\lceil R\rceil\mathbb Z$) the mean gain per unit length is at least $\frac{\eta^2}{4\lceil R\rceil}$. This contradicts (3.1) and $e(\hat K_j)\to C$. *(c).* The $\frac12(L+L')$ of the knots in $(0,1)$ have a mean sum of at most $1$, since this sum per unit length is at most the sum of the bins. (The kink at the end of a block has no bound. So use this on the event that $(-R,R)$ contains no end of a block. Its probability tends to $1$, and Fatou's lemma gives the bound for the limit.) For knots $a_j\to a$, $b_j\to b$ the sum of $|\kappa|$ over the knots in $(a_j,b_j)$ is at most $b_j-a_j$. The variation of the derivative on an open interval is lower semicontinuous under uniform convergence. $\square$

The condition in (c) holds if $K$ is an optimal chain in *any* finite set $t$: dropping an inner knot is always allowed, so $\frac{LL'}{L+L'}\kappa^2\le\frac{LL'(L+L')}4$.

## 4. The slope is a function of the path

This is the step that replaces the uniqueness of the ground state. It decides everything: the menu may not have any influence on the place and the size of the kinks in the limit.

**Lemma 2.** For every dyadic interval $I=[a,b]$ there is an integrable function $Z_I$ of the increments of $W$ such that for *every* nearly optimal sequence
$$\mathbb E\Bigl|\frac{\hat c_j(b)-\hat c_j(a)}{b-a}-Z_I(W)\Bigr|\to0 .$$
*Proof.* It is enough to take cells $I=[k2^{-i},(k+1)2^{-i}]$. Let $\hat K_j$, $\hat K'_{j'}$ be two nearly optimal sequences, for the same $W$, with *independent* phases $\tau,\tau'$. Write $X_j=G_j(W,\tau)$ and $X'_{j'}=G'_{j'}(W,\tau')$ for the mean slopes on $I$. Let $\vartheta>0$, and take $x,\delta_0,L$ from (Q2) for $r_1=2^{-i}$, $A=C+2$. We may take $x\le1$. The common mesh is the finer one of the two. Fix $\tau,\tau'$. On $[0,\Lambda]$, $\Lambda\in\mathbb N$, let $\pi$ consist of the complete blocks of $\hat K_j$, and of unit bins (and one shorter bin) in the two cut blocks. $\pi$ is a function of the path on $[0,\Lambda]$. The cut blocks cost at most $4(\ell_j+1)$ in the mean. So for large $\Lambda$ the mean cost of $\pi$ is at most $(e(\hat K_j)+\frac x4)\Lambda$, and the least mean cost is at least $C\Lambda$. The same holds for $\pi'$. If $j,j'$ are large, (Q2) applies, for all $\tau,\tau'$ at once. Take the mean over $\tau,\tau'$, and let $\Lambda\to\infty$. (On the cut blocks replace $\pi$ by $\hat K_j$ again. The energy of a block is at most $K\ell_j$ in the mean, so by Cauchy and Schwarz this changes the sum by at most $K_i(\ell_j+\ell_{j'})$, which is $o(\Lambda)$.) By stationarity under integer shifts
$$\mathbb E|X_j-X'_{j'}|\le\vartheta\qquad(j,j'\ge j_0(\vartheta)).$$
Given $W$, $X_j$ and $X'_{j'}$ are independent. So with $Z'_{j'}=\mathbb E[X'_{j'}\mid W]$ Jensen's inequality gives $\mathbb E|X_j-Z'_{j'}|\le\vartheta$. Use this also for the pair $\hat K_j$, $\hat K_j$ with two independent phases. So the functions $Z_j$, $Z'_{j'}$ of $W$ are Cauchy in $L^1$ with one common limit $Z_I$, and $X_j\to Z_I$. $\square$

In the proof one of the phases may be uniform on $\mathbb Z$ modulo $\ell$. So such sequences have the same $Z_I$. Phases on $\delta_j\mathbb Z$ give $Z_{I+a}(W)=Z_I(W(a+\cdot)-W(a))$ for every dyadic $a$.

**The curve.** The $Z_I$ determine a function $c_0(W)$ up to a constant: in every limit $(W,c,K)$ of Lemma 1, $c(b)-c(a)=(b-a)Z_{[a,b]}(W)$ almost surely for all dyadic $a<b$. (Here and below this is used: *if $(W,Y_j)\to(W,Y)$ in law, and $W$ has the same law for all $j$, then $(g(W),W,Y_j)\to(g(W),W,Y)$ in law for every measurable $g$ with values in a Polish space.* This is Lusin's theorem.) Let $s_0=c_0'$. By Lemma 1(c) for the optimal chains on the meshes $2^{-j}$, $s_0$ has locally bounded variation with $\mathbb E|ds_0|([0,1))\le1$. Let $\mathcal K=\mathcal K(W)$ be the set of its jumps, $\kappa_p=s_0(p+)-s_0(p-)$ for $p\in\mathcal K$, and
$$\beta=\mathbb E\sum_{p\in\mathcal K\cap[0,1)}|\kappa_p|\le1 .$$
$\mathcal K$ and $\kappa$ are functions of the increments of $W$ that commute with dyadic shifts.

*Not claimed.* I do not claim that $K$ or the height of $c$ is a function of $W$. This is not needed.

**Lemma 3 (structure).** In every limit $(W,c,K)$ of Lemma 1, almost surely:

* (i) every $p\in\mathcal K$ is an isolated point of $K$. If $\kappa_p>0$, then $W(p+x)\le W(p)-|x|^{0.6}$ for small $|x|$. If $\kappa_p<0$, this holds for $-W$.
* (ii) $\beta\ge\beta_L$.

*Proof.* (i) $c$ is affine off $K$, so $p\in K$. The rest is (Q6): suppose $\kappa_p>0$ and $x=W(p+u)-W(p)>K_1|u|$ for points $u\to0$. Replace the points of $K$ within about $\frac{40x}{\kappa_p}$ of $p$ by $p+u$. This would contradict (b). So $W(t)\le W(p)+K_1|t-p|$ near $p$, and (Q5) applies. A sequence in $K$ that tends to $p$ would contradict this, since $c$ is locally Lipschitz and $c=W$ on $K$.

(ii) *$ds_0$ has no part without jumps.* Take a sequence with the property in Lemma 1(c), and let $A$ be the set of the points of $K$ that are not isolated. $A$ is closed and null. Cover $A\cap[-R,R]$ by finitely many disjoint open intervals of total length $\eta$, and let $[a,b]$ be the hull of the part of $A$ in one of them. By Lemma 1(c) $|ds_0|((a,b))\le b-a$, and by (i) there is no jump at $a$ or $b$. So $|ds_0|(A\cap[-R,R])\le\eta$ for every $\eta>0$. Off $K$ the measure $ds_0$ is zero, and the isolated points are countable. So $|ds_0|=\sum_{p\in\mathcal K}|\kappa_p|\delta_p$.

*Comparison.* Let $\varepsilon>0$ and $r_1=2^{-i}\le r_0$ in (Q3). Take the plain optimal chains on meshes $\delta_j=2^{-j}$ and lengths $\ell_j\ge L(\delta_j)$, with phases on $\mathbb Z$, so that the cells of (Q3) are the dyadic cells. With $Z_k$ for the $k$th cell of length $r_1$, (Q3) and Lemma 2 give
$$\beta_L-\varepsilon\le\lim_j\mathbb E\sum_{k<2^i}|m_{k+1}-m_k|=\mathbb E\sum_{k<2^i}|Z_{k+1}-Z_k|\le\mathbb E|ds_0|((0,1+r_1))\le(1+r_1)\beta .$$
The second inequality holds since $Z_{k+1}-Z_k$ is the integral of $ds_0$ against a tent function, and these tent functions add up to at most $1$. The last one uses that $\mathcal K$ is stationary. Let $r_1\to0$, then $\varepsilon\to0$. $\square$

This is the direction that is needed: the kinks found here are at least $\beta_L$, the constant in $c=2\gamma\beta_L$. The other direction, $\beta\le\beta_L$, comes out at the end.

## 5. The path at a kink

For $\zeta>0$ call $p$ a *$\zeta$-maximum* if $W(p+x)<W(p)$ for $0<|x|\le\zeta$. Let $D_p(x)=W(p)-W(p+x)$, $|x|\le\zeta$. Let $X=X^\zeta$ consist of two independent Brownian meanders of length $\zeta$, one for each direction.

**Lemma 4.** For measurable $\Phi\ge0$ and Borel sets $B$: $\ \mathbb E\sum_{p\in B\ \zeta\text{-max}}\Phi(p,D_p)=\int_B\frac{dp}{\pi\zeta}\,\mathbb E\Phi(p,X)$.

*Proof.* Let $B=[u,u+h)$ with $h<\zeta$. A $\zeta$-maximum in $B$ is the place $\theta$ of the maximum over $I'=[u+h-\zeta,u+\zeta]$. The place $\theta$ has distances $\alpha,\alpha'\in[\zeta-h,\zeta]$ from the ends of $I'$ and the density $\frac1{\pi\sqrt{\alpha\alpha'}}$. Given $\theta$, the depths on both sides are independent meanders of lengths $\alpha,\alpha'$ (Denisov). A meander of length $\alpha$, continued as a Brownian motion, stays positive up to the time $\zeta$ with probability $\sqrt{\alpha/\zeta}$, and then it is a meander of length $\zeta$. The product is $\frac1{\pi\zeta}$. $\square$

**Lemma 5 (the kink and the missed height decouple).** Let $h_p\in[0,B_0]$ be a function of the increments of $W$ and of $p$ that commutes with dyadic shifts and is $0$ unless $p$ is a $\zeta$-maximum. Put $b=\mathbb E\sum_{p\in[0,1)}h_p$.

* (a) There is a measure $\mathfrak m$ on paths, of mass $b$ and with $\mathfrak m\le\frac{B_0}{\pi\zeta}\,\mathrm{law}(X)$, such that $\mathbb E\sum_{p\in B}h_p\Phi(p,D_p)=\int_Bdp\int\Phi(p,\cdot)\,d\mathfrak m$ for all $\Phi\ge0$.
* (b) For fixed $H$, as $r\to\infty$,
$$\sup_{|\Phi|\le1}\Bigl|\int\Phi\bigl((\sqrt r\,D(x/r))_{|x|\le H}\bigr)\mathfrak m(dD)-b\,\mathbb E\Phi\bigl((R(x))_{|x|\le H}\bigr)\Bigr|\to0 .$$

*Proof.* (a) The measure $(B,\Phi)\mapsto\mathbb E\sum_{p\in B}h_p\Phi(D_p)$ is locally finite and invariant under dyadic shifts in $p$, so under all shifts. So it is the product of Lebesgue measure and a measure $\mathfrak m$. The bound is Lemma 4.

(b) Let $w\in[0,\frac{B_0}{\pi\zeta}]$ be the density of $\mathfrak m$ with respect to the law of $X$. Let $\mathcal A_\eta$ be generated by $X(x)$, $|x|\ge\eta$. Since $X$ is continuous with $X(0)=0$, the $\mathcal A_\eta$ generate $\sigma(X)$ as $\eta\to0$. So $w$ is approximated in $L^1$ by bounded $\mathcal A_\eta$-measurable $w_\eta$. Given $\mathcal A_\eta$, $X$ on $(-\eta,\eta)$ consists of two independent Bessel(3) bridges from $0$ to $X(\pm\eta)$, since the density of the meander with respect to Bessel(3) is a function of the end value. On $[0,\frac Hr]$ the density of such a bridge to $y>0$ with respect to Bessel(3) is $p_{\eta-H/r}(R(\frac Hr),y)/p_\eta(0,y)$, with $p$ the transition density. It tends to $1$ in $L^1$ for every $y$. So the total variation distance tends to $0$ for every end value, and in the mean. The scaling $\sqrt rR(\cdot/r)\sim R$ is exact. $\square$

The convergence in (b) is in total variation. So it is uniform over all menus and all places of $p$ in the menu. *This is why no regularity of the menu is needed.* The function $h_p$ must not depend on $r$ or on the menu. Lemma 2 makes this possible.

*Far points.* For one side $X_1$ of $X$ and $y>0$: given the path up to the time $u<\zeta$, the probability that $X_1$ is below $y$ somewhere on $[u,\zeta]$ is at most $\min(1,y/X_1(u))$ (equal-spacing.md, proof of Lemma 3). The density of the meander on $[0,u]$ with respect to Bessel(3) is at most $\sqrt{\zeta/(\zeta-u)}$, and $\mathbb ER(u)^{-1}=\sqrt{2/(\pi u)}$. With $u=\frac Hr$, $y=\frac T{\sqrt r}$ and two sides
$$\limsup_{r\to\infty}\mathbb P\Bigl(\min_{H/r\le|x|\le\zeta}\sqrt r\,X(x)<T\Bigr)\le2T\sqrt{\frac2{\pi H}} .\tag{5.1}$$

## 6. The gain at a kink

**Lemma 6.** Let $\pi$ be a finite partition, $\zeta\le1$, and let $k_1\le\dots\le k_m$, $m\ge1$, be its knots in $(p-\zeta,p+\zeta)$. Let $A$ be the knot before $k_1$ and $B$ the knot after $k_m$. Suppose $p-A$ and $B-p$ are in $[\frac b2,\frac2b]$, with $4\zeta<b\le1$, and the slopes $s_l$ from $A$ to $p$ and $s_r$ from $p$ to $B$ are at most $\frac2b$ in absolute value, with $s_r>s_l$. Let $W(p+x)\le W(p)-|x|^{0.6}$ for $|x|\le\zeta$. If $k_1,\dots,k_m$ are replaced by $p$, the cost falls by at least
$$2\bigl(s_r-s_l-K_b\zeta^{0.4}\bigr)\max(y,y'),\qquad y=W(p)-W(k_1),\quad y'=W(p)-W(k_m).$$

*Proof.* Let $d=\max_i|k_i-p|$. It is attained at $k_1$ or $k_m$. By $\frac{z^2}L\ge2sz-s^2L$ the squares of $[A,k_1]$ and $[k_m,B]$ are at least $s_l^2(p-A)-2s_ly-s_l^2d$ and $s_r^2(B-p)+2s_ry'-s_r^2d$. The cluster costs at least $\frac{(y-y')^2}{2d}$ if $m\ge2$, and $y=y'$ if $m=1$. The cubes change by at most $K_bd$. So the gain is at least
$$2s_ry'-2s_ly+\frac{(y-y')^2}{2d}-K_bd\ \ge\ 2(s_r-s_l)y-K_bd,$$
because $2|s_r||y'-y|\le\frac{(y-y')^2}{2d}+2s_r^2d$. The same holds with $y'$ in place of $y$, by the same step with $s_l$. Finally $d^{0.6}\le\max(y,y')$, so $d\le\zeta^{0.4}\max(y,y')$. $\square$

This is Lemma 14 of limit-constants.md, with all conditions written for the partition and the path alone. No condition on the size of the cluster is needed, and the inner knots $k_2,\dots$ may be anywhere in $(p-\zeta,p+\zeta)$.

## 7. Proof of Theorem 1

**The chains.** Let $r_j\to\infty$ with $\sqrt{r_j}(\varphi_*(r_j)-C)\to\liminf$. We may assume that this limit is finite. Choose patterns $t^j$ of length $\ell_j$ with $m_j\le r_j\ell_j$ and $\mathbb EV(t^j)\le(\varphi_*(r_j)+\frac1{r_j})\ell_j$. For a fixed number of points $\mathbb EV(t)$ is continuous in $t$, since $V$ is a minimum of finitely many continuous functions, with an integrable bound. So we may round $\ell_j$ up to a dyadic number close to it, and the other points to dyadic numbers. Then repeat the pattern until the length is an integer. The mean cost and the number of cells per unit length do not grow. So let $\ell_j$ be an integer, $\ell_j\ge j$, and $t^j\subset2^{-n_j}\mathbb Z$ with $n_j\ge j$, $\{0,\ell_j\}\subset t^j$. Let $K_j$ be the optimal chain in $t^j$ (with a measurable rule for ties) and $\hat K_j$ the stationary chain, with phase $\tau$. Let $\hat M_j=\bigcup_i(t^j+i\ell_j-\tau)$ be the menu. It is independent of $W$. Since $\varphi_*\le\varphi$ and $\varphi(r)\to C$, $\hat K_j$ is nearly optimal, and it has the property in Lemma 1(c). Pass to a subsequence along which $(W,\hat c_j,\hat K_j)$ converges in law to some $(W,c,K)$.

**The kinks.** Let $\varepsilon\in(0,1]$ and $\mathcal K_\varepsilon=\{p\in\mathcal K:\varepsilon\le|\kappa_p|\le\frac1\varepsilon\}$. It has at most $\frac1\varepsilon$ points per unit length in the mean. For $\zeta\le1$ let $\mathcal K_{\varepsilon,\zeta}$ be the set of the $p\in\mathcal K_\varepsilon$ with

* (T1) $W(p+x)\le W(p)-|x|^{0.6}$ for $|x|\le\zeta$ if $\kappa_p>0$, and the same for $-W$ if $\kappa_p<0$, and there is no other point of $\mathcal K_\varepsilon$ within $2\zeta$ of $p$.

This depends on $W$ only. Let $\beta_{\varepsilon,\zeta}=\mathbb E\sum_{p\in\mathcal K_{\varepsilon,\zeta}\cap[0,1)}|\kappa_p|$. By Lemma 3(i) $\beta_{\varepsilon,\zeta}\uparrow\beta_\varepsilon$ as $\zeta\to0$, and $\beta_\varepsilon\uparrow\beta$ as $\varepsilon\to0$.

Let $b\le1$, $4\zeta<b$ and $\zeta'>0$. Call $p\in\mathcal K_{\varepsilon,\zeta}$ *tame* for a locally finite set $\hat K$ if

* (T2) $\hat K$ has a point in $(p-\zeta,p+\zeta)$. Let $A$ be its last point in $(-\infty,p-\zeta]$ and $B$ its first one in $[p+\zeta,\infty)$. For all $A'\in[A-\zeta,A+\zeta]$ and $B'\in[B-\zeta,B+\zeta]$ the numbers $p-A'$, $B'-p$ are in $[\frac b2,\frac2b]$, and the slopes $s_l,s_r$ of the chords of $W$ from $A'$ to $p$ and from $p$ to $B'$ satisfy $|s_l|,|s_r|\le\frac2b$ and $|(s_r-s_l)-\kappa_p|\le\zeta'$.

**Few kinks are not tame.** *Let $e_j$ be the mean number of the $p\in\mathcal K_\varepsilon\cap[0,1)$ that are not in $\mathcal K_{\varepsilon,\zeta}$ or not tame for $\hat K_j$. Then $\limsup_je_j\le e(b,\zeta)$ with $\lim_{b\to0}\limsup_{\zeta\to0}e(b,\zeta)=0$, for fixed $\varepsilon,\zeta'$.* *Proof.* Let $g(W)$ be the finite list of the points of $\mathcal K_\varepsilon\cap[0,1)$ with their $\kappa_p$ and the information whether (T1) holds. By the remark in section 4 $(g(W),W,\hat K_j)$ converges in law to $(g(W),W,K)$. Let this convergence be almost sure. Let $p$ be in the limit list. By Lemma 3(i) it is an isolated point of $K$. Let $p^\pm$ be its neighbours in $K$. The slopes of $c$ there are $s_0(p\pm)$, and $c=W$ on $K$, so these are the slopes of the chords of $W$ from $p^-$ to $p$ and from $p$ to $p^+$. If $2\zeta<\min(p-p^-,p^+-p)$, then for the points $p_j\to p$ of the $j$th list the numbers $A_j,B_j$ tend to $p^-,p^+$, and $\hat K_j$ has a point near $p_j$. So $p_j$ is tame for large $j$, if (T2) holds with room to spare for $p^\pm$ in place of $A,B$. For small $\zeta$, depending on the path, this is so if $b<p-p^-,\,p^+-p<\frac1b$ and $|s_0(p\pm)|<\frac1b$, since $W$ is continuous at $p^\pm$. (T1) also holds for small $\zeta$. The number of points in the list is integrable and has the same law for all $j$. So all limits may be taken inside the mean. $\square$

**The sum of the gains.** Replace, for all tame $p$ one after the other, the knots of $\hat K_j$ in $(p-\zeta,p+\zeta)$ by $p$. By (T1) these intervals are disjoint. When $p$ is treated, its neighbours $A,B$ may have been replaced, but then they moved by less than $\zeta$. So (T2) still gives the conditions of Lemma 6, for $W$ or for $-W$. The knots of $\hat K_j$ are in $\hat M_j$. So $\max(y,y')\ge a_p$ with
$$a_p=\min\{|W(q)-W(p)|:q\in\hat M_j,\ |q-p|\le\zeta\}.$$
Let $\zeta'<\varepsilon$, let $\zeta$ be small in terms of $b$ so that $\theta=\zeta'+K_b\zeta^{0.4}<\varepsilon$, and let $T>0$. By (3.1), since $|\kappa_p|\ge\varepsilon$,
$$\sqrt{r_j}(e(\hat K_j)-C)\ge2\Bigl(1-\frac\theta\varepsilon\Bigr)\Bigl[\mathbb E\sum_{p\in\mathcal K_{\varepsilon,\zeta}\cap[0,1)}|\kappa_p|\min(T,\sqrt{r_j}\,a_p)-\frac T\varepsilon e_j\Bigr].\tag{7.1}$$

**The main term.** Take first $\kappa_p>0$, and $h_p=\kappa_p1\{p\in\mathcal K_{\varepsilon,\zeta},\kappa_p>0\}\in[0,\frac1\varepsilon]$. By (T1) such $p$ are $\zeta$-maxima. The other sign is the same with $-W$. Fix $G\ge1$ and $H$. Let $\bar M_j$ be the set $r_jt^j\cup(G\mathbb Z\cap[0,r_j\ell_j))$, extended with the period $N_j=r_j\ell_j$. More points only lower $a_p$. Points at a distance between $\frac H{r_j}$ and $\zeta$ from $p$ are replaced by the event in (5.1). So for $x=r_j(p+\tau)$
$$\min(T,\sqrt{r_j}a_p)\ge\min\Bigl(T,\min_{q\in\bar M_j,|q-x|\le H}\sqrt{r_j}D_p\bigl(\tfrac{q-x}{r_j}\bigr)\Bigr)-T\,1\Bigl\{\min_{H/r_j\le|u|\le\zeta}\sqrt{r_j}D_p(u)<T\Bigr\}.$$
Use Lemma 5 for fixed $\tau$, and then the mean over $\tau$. $\tau$ is uniform on a mesh of which $1$ is a multiple, so for $p$ uniform on $[0,1)$ the number $p+\tau$ is uniform modulo $\ell_j$. Let $\beta^+_{\varepsilon,\zeta}$ be the part of $\beta_{\varepsilon,\zeta}$ with $\kappa_p>0$. The mean of the sum of $h_p\min(T,\sqrt{r_j}a_p)$ over $p\in[0,1)$ is at least
$$\beta^+_{\varepsilon,\zeta}\,\frac1{N_j}\int_0^{N_j}\mathbb E\min\Bigl(T,\min_{q\in\bar M_j}R(q-x)\Bigr)dx-o(1)-\frac{T}{\varepsilon\pi\zeta}\Bigl(2T\sqrt{\tfrac2{\pi H}}+o(1)\Bigr).$$
The first $o(1)$ is uniform in the menu, since the function of the scaled path is bounded by $T$ and Lemma 5(b) is uniform over all such functions. Dropping $|q-x|\le H$ lowers the first term. *Truncation.* $\bar M_j$ has gaps at most $G$, so $Y=\min_{q\in\bar M_j}R(q-x)$ has $\mathbb EY^2\le\frac32G$ and $\mathbb E(Y-T)^+\le\frac{3G}{2T}$. *Theorem 2 of equal-spacing.md.* $\bar M_j$ has at most $m_j+\frac{N_j}G+1\le N_j(1+\frac1G+\frac1{N_j})$ points per period. So
$$\frac1{N_j}\int_0^{N_j}\psi_{\bar M_j}(x)\,dx\ \ge\ \gamma\Bigl(1+\frac1G+\frac1{N_j}\Bigr)^{-1/2}.$$
Here gaps, clusters and different local densities of the menu are all included. No Jensen inequality over windows is needed, since it is inside this theorem.

**The limits.** Add the two signs, put this into (7.1), and let $j\to\infty$:
$$\lim_j\sqrt{r_j}(e(\hat K_j)-C)\ge2\Bigl(1-\frac\theta\varepsilon\Bigr)\Bigl[\beta_{\varepsilon,\zeta}\Bigl(\gamma\bigl(1+\tfrac1G\bigr)^{-1/2}-\frac{3G}{2T}\Bigr)-\frac{4T^2}{\varepsilon\pi\zeta}\sqrt{\frac2{\pi H}}-\frac T\varepsilon e(b,\zeta)\Bigr].\tag{7.2}$$
The left side depends on none of $H,\zeta,\zeta',b,T,G,\varepsilon$. Take the limits in this order.

| | Limit | What goes away or converges |
|--:|---|---|
| 1 | $H\to\infty$ | far points, for fixed $\zeta,T,\varepsilon$ |
| 2 | $\zeta\to0$ | $\beta_{\varepsilon,\zeta}\to\beta_\varepsilon$, $K_b\zeta^{0.4}\to0$, $e(b,\zeta)\to e(b)$ |
| 3 | $b\to0$ | $\frac T\varepsilon e(b)\to0$, for fixed $T,\varepsilon,\zeta'$ |
| 4 | $\zeta'\to0$ | $\theta\to0$ |
| 5 | $T\to\infty$ | truncation, for fixed $G$ |
| 6 | $G\to\infty$ | $\gamma(1+\frac1G)^{-1/2}\to\gamma$ |
| 7 | $\varepsilon\to0$ | $\beta_\varepsilon\to\beta$ |

The result is $2\gamma\beta\ge2\gamma\beta_L=c$, by Lemma 3(ii) and (Q1). On the left $e(\hat K_j)\le\varphi_*(r_j)+\frac1{r_j}$. $\square$

*Proof of Corollary 4.* Use the proof for equal gaps, or $\varphi_*\le\varphi$: $c\ge\liminf\sqrt r(\varphi_*(r)-C)\ge2\gamma\beta\ge2\gamma\beta_L=c$. So $\beta=\beta_L$. $\square$

*Proof of Corollary 2.* Round and repeat the patterns as above. This may be done with relative changes of the gaps that tend to $0$, and with a change of the mean cost that is $o(r_j^{-1/2}\ell_j)$. Keep $D_j=\frac1{N_j}\int_0^{N_j}\psi_{\bar M_j}$ in (7.2) in place of its lower bound. All limits except $G$ give $c\ge2\beta\limsup_jD_j$ for every $G$ (use subsequences). As $c=2\gamma\beta$, $\limsup_jD_j\le\gamma$. Let $\bar g_j$ be the mean gap of $\bar M_j$ and $g_i$ its gaps. By (1) of equal-spacing.md, restricted to $\xi\in[1,2]$,
$$D_j\ge\gamma\sqrt{\bar g_j}+\kappa_\eta\,\frac{\#\{i:|g_i-1|>\eta\}}{\#\{i\}}\qquad\text{if }|\bar g_j-1|\le c_\eta .$$
Indeed $\tau(x)=\tanh\frac x2$ is strictly concave, so it lies below its tangent at $\bar x$ by at least a constant if $|g_i-1|>\eta$. Since $\bar g_j\ge(1+\frac1G+o(1))^{-1}$ and $\gamma\sqrt{\bar g_j}\le D_j$, for large $G$ the condition on $\bar g_j$ holds for large $j$, and the share of the gaps with $|g_i-1|>\eta$ is at most $\frac{K_\eta}G+o(1)$. The added points $G\mathbb Z$ are at most $\frac{N_j}G+1$ and touch at most twice as many gaps. Let $G\to\infty$. So all but $o(N_j)$ gaps of $r_jt^j$ are within $\eta$ of $1$, and $\bar g_j\to1$ gives $m_j\ge(1-o(1))N_j$. $\square$

*Proof of Corollary 3.* For fixed $\lambda$ Theorem 2 of score-knots.md, for sets $S_n$ that attain $E_n(\lambda)$ up to $\frac1n$, gives $\liminf_nE_n(\lambda)\ge R_*(\lambda)$. Here $R_*(\lambda)$ is the infimum of $\int(f|f'|)^{2/3}\varphi_*(s/\theta_f)\,dx$ over $s>0$ with $\int s\le\lambda$, and $\theta_f=(f'^2/f)^{1/3}$. Let $0<c'<c$. By Theorem 1 there is $r_0$ with $\varphi_*(r)-C\ge c'r^{-1/2}$ for $r\ge r_0$. For $r<r_0$, $\varphi_*(r)-C\ge\varphi_*(r_0)-C>0$, since $\varphi_*$ does not increase. So there is $M$ with $\varphi_*(r)-C\ge c'(r+M)^{-1/2}$ for all $r>0$. Let $D_m=\{f'\ne0,\ \theta_f\le m\}$ and $J_m=\int_{D_m}f^{1/3}|f'|^{2/3}$. On $D_m$ the integrand of $R_*(\lambda)-O$ is at least $c'f^{1/2}|f'|(s+M\theta_f)^{-1/2}$. By Hölder's inequality with the exponents $\frac32$ and $3$
$$J_m\le\Bigl(\int_{D_m}f^{1/2}|f'|(s+M\theta_f)^{-1/2}\Bigr)^{2/3}(\lambda+Mm)^{1/3},\qquad\text{so}\quad R_*(\lambda)-O\ge c'J_m^{3/2}(\lambda+Mm)^{-1/2}.$$
Let $\lambda\to\infty$, then $m\to\infty$, then $c'\to c$. $\square$ The same holds for a choice from the sample among $e^{o(T)}$ fixed menus, since Theorem 2 of score-knots.md allows this.

## 8. Tests

Scripts and outputs are in [sim/uneven](../sim/uneven/README.txt). They test single steps. They do not test the limit $c$, which is far away at every $r$ that can be simulated.

*Lemma 6.* With the explicit remainder $2\max(s_l^2,s_r^2)d+(s_l^2+s_r^2)d+\frac{(\alpha+d)^2+(\alpha'+d)^2}4d$, where $\alpha=p-A$ and $\alpha'=B-p$, the inequality held in $200000$ random cases.

*Lemma 4.* For $\zeta=\frac1{16},\frac14,1$ a walk of length $1024$ with steps of variance $\frac1{4096}$ had $5.19\,(0.07)$, $1.275\,(0.035)$, $0.322\,(0.018)$ $\zeta$-maxima per unit length. $\frac1{\pi\zeta}$ is $5.09$, $1.273$, $0.318$. The two depths at the distance $\zeta$ had the law of the meander and were uncorrelated, within the errors.

*The missed height for uneven menus.* The free optimum on the mesh $\frac1{4096}$, $60$ paths of length $20$, knots with both bins at least $0.1$ and $|\kappa_p|\ge0.1$. The menus have $r=64$ points per unit length. The predicted value is $\gamma\sqrt{r/4096}=0.073$ less than the mean of $\psi$, because the knots are on the mesh.

| Menu (gaps times $r$) | mean of $\psi$ | predicted | $\sqrt r\sum\lvert\kappa_p\rvert a_p/\sum\lvert\kappa_p\rvert$ | $\sqrt r$ times the cost above the mesh | ratio to equal gaps |
|---|--:|--:|--:|--:|--:|
| equal | 0.583 | 0.510 | 0.504 (0.027) | 0.193 (0.006) | 1 |
| $\frac12,\frac32$ | 0.611 | 0.539 | 0.530 (0.023) | 0.204 (0.007) | 1.06 (0.03) |
| $0.1,1.9$ | 0.710 | 0.637 | 0.661 (0.031) | 0.246 (0.008) | 1.27 (0.03) |
| $\frac14,\frac14,\frac14,\frac14,4$ | 0.824 | 0.751 | 0.825 (0.045) | 0.290 (0.009) | 1.50 (0.05) |
| random points | 0.707 | 0.634 | 0.677 (0.034) | 0.243 (0.009) | 1.26 (0.04) |
| density $1.6r$ and $0.4r$ in turn | 0.691 | 0.618 | 0.598 (0.032) | 0.239 (0.007) | 1.24 (0.03) |

The fourth column agrees with the third within $1.7$ standard errors. The values without the weight $|\kappa_p|$ are the same within the errors, as Lemma 5 says. The last column is above $1$ for every uneven menu. (In the fourth row a few knots have no menu point within $\zeta=0.1$. Their height was set to $\frac4{\sqrt r}$.) For random points the mean of $\psi$ is $\frac1{\sqrt2}$: the steps are then Laplace variables, and Spitzer's identity gives $\mathbb E\max_{k\le n}S_k=\frac1{\sqrt2}\sum_{k=1}^n\binom{2k}k4^{-k}=\sqrt{2n/\pi}-\frac1{\sqrt2}+o(1)$.

## 9. Where I tried to break it

* **Does the menu choose among several optima?** This was the danger. If two nearly optimal curves had different slopes, $K_j$ could take the one whose kinks are near menu points. Lemma 2 excludes it, because (Q2) compares *any* two partitions with small excess, uniformly in the mesh and in the menu.
* **Weak limits of products.** The proof of Lemma 2 does not pass to a limit in $\mathbb E[X_jX'_j\mid W]$, where weak convergence would not be enough. It uses conditional independence at finite $j,j'$ and Jensen.
* **Is the constant circular, or too small?** $\beta$ is defined by the limiting curve, $\beta_L$ by Lean. $\beta\ge\beta_L$ is proved from below by (Q3), which is for chains *without* a penalty. Kinks at short bins cannot get lost: the variation of the limiting slope has no part without jumps (Lemma 3(ii)), so all of `kinkLim` sits at isolated kinks.
* **Uniformity over menus.** The menu enters in three places only: $\hat K_j$ is nearly optimal; $a_p$ is a minimum over menu points; and Lemma 5(b) is uniform in total variation. (Q4) holds for every periodic pattern without any error term.
* **Kinks that are not tame** are bounded by their number times $\frac T\varepsilon$, where $T$ and $\varepsilon$ are fixed before $b,\zeta$. Their number has a limit that does not depend on the menu, apart from the choice of the subsequence.
* **Dependence of the kink on the path near the knot.** It is there for every $r$. In the limit only the path at distance of order $\frac1r$ counts, and the density $w$ of the kinks is approximated by functions of the path outside $(-\eta,\eta)$. There is no rate in this.
* **Average number of points.** Only $m_j\le r_j\ell_j$ over the whole pattern is used. A menu with empty stretches is allowed. If it is so bad that its cost is not near $C$, there is nothing to prove.
* **The end points of the blocks** are knots of $\hat K_j$, one in $\ell_j\to\infty$ units of length.

**The weakest points.** (1) Everything rests on the exact form of (Q2) and (Q3): uniform in $\delta\le\delta_0$, for partitions that are any measurable functions of the path. I read the statements in `Slopes.lean` and `ConstPlain.lean`, not their proofs. (2) Lemma 3(i) and with it (Q5), (Q6), which are on paper. (3) The passage to the limit in "few kinks are not tame".

**A referee should first check** Lemma 2 (the two independent phases, and that (Q2) applies to $\pi$ and $\pi'$ on their common mesh), then Lemma 3(ii), then the order of the limits after (7.2).

## 10. Open

* Whether $\varphi_*(r)=\varphi(r)$ for finite $r$, and any rate for $\sqrt r(\varphi(r)-\varphi_*(r))\to0$. The proof is by compactness and gives none.
* $\lambda\to\infty$ together with $n$ in Corollary 3. The limits are iterated.
* Menus that depend on the sample in a stronger way than a choice among $e^{o(T)}$ fixed ones, or than Corollary 2.1 of score-knots.md allows.

## 11. Theorem 1 in Lean

[`menu_gap`](../lean/MenuSharp/Gap.lean) is Theorem 1 for a normal walk with small steps, with one $R$, $L$ and $\eta$ for all menus. Its proof is finite. It uses neither Brownian motion nor stationary limits, so it needs none of (Q3), (Q5) and (Q6). It was written by an AI agent. No human has read it.

*Set-up.* The menu lives on a fine mesh $d$. The reference curve is the penalized chain [`chain`](../lean/PhiFinite/WindowDefs.lean) on the coarse mesh $\delta=kd$, where $k$ is chosen so that $r\delta\approx\sigma_0$ for a small constant $\sigma_0$. A point is added to the menu in every $G$ coarse cells, and the menu is repeated periodically. For each shift $\sigma$ of the menu along the fine mesh let $K_\sigma$ be the best partition with knots in the shifted menu. If the claim fails, all $K_\sigma$ are nearly optimal on average.

1. *Slopes.* By [`slopes_agree`](../lean/PhiFinite/Slopes.lean) $K_\sigma$ has nearly the slopes of the reference curve on short cells ([`ref_slopes`](../lean/MenuSharp/RefSlopes.lean)). So few knots of the reference curve are bad for $K_\sigma$ ([`bad_count`](../lean/MenuSharp/BadKnots.lean), [`bad_mean`](../lean/MenuSharp/BadMean.lean)).
2. *Two bounds.* The slopes must agree up to a very small $\eta_1$. The path near a knot only has to stay within a larger $\eta$ of the curve. With one constant for both, the conditions contradict each other: the change of the curve over a cell must exceed $2\eta$, and the path must not move by more than $\eta$ there.
3. *Gain at a knot.* At a good knot $p$ with kink $\kappa$, replacing the knots of $K_\sigma$ near $p$ by the highest (or lowest) point of the path near $p$ saves about $2|\kappa|$ times the height that the menu misses, up to small terms ([`gain_at`](../lean/MenuSharp/GainAt.lean), [`path_gain`](../lean/MenuSharp/PathGain.lean)). This replaces Lemmas 1 to 3 and 6. The sum over all windows is [`path_sum`](../lean/MenuSharp/PathSum.lean).
4. *Far points.* The path seldom comes back to the height of its peak at a distance of many steps ([`far_prob`](../lean/MenuSharp/FarProb.lean)). This is a union over finitely many distances and replaces (Q5) and (5.1).
5. *Local law.* For a window the level [`lev`](../lean/PhiFinite/LevelDefs.lean) depends only on the path outside. Seen from its highest point, the path in the window is a pair of independent walks that stay below $0$ ([`peak_prob`](../lean/MenuSharp/Argmax.lean)). For every weight of the two ends the mean of a bounded monotone function of the first steps is at least its value for long free walks, up to a small error ([`two_lower`](../lean/MenuSharp/Two.lean)). The four functions theorem gives this, with no coupling. The highest point is seldom near an end of its window ([`ends_mean`](../lean/MenuSharp/WindowEnds.lean)). This replaces Lemmas 4 and 5.
6. *Equal spacing.* The fine steps inside a coarse cell are kept as independent noise. By [`equal_spacing`](../lean/EqualSpacing.lean) the missed height, averaged over the shifts, is at least $\sqrt\delta\,\gamma(\sqrt{\bar g}-1)-$ a small term, where $\bar g$ is the mean gap in coarse cells ([`pattern_loss`](../lean/MenuSharp/Reference.lean)). The $-1$ comes from the coarse mesh. It costs a factor $1-\sqrt{\sigma_0}$.
7. *Sum.* [`KinkLower`](../lean/PhiFinite/SumsDefs.lean) turns the integral over the levels into `kinkLim`, and $c=2\gamma\,$`kinkLim` ([`lawC_eq`](../lean/PhiFinite/ConstDensity.lean)). This gives [`menu_mean`](../lean/MenuSharp/MenuMean.lean). Then $\sigma_0\to0$ with $G\sigma_0\to\infty$ gives every $c'<c$.

*Order of the constants* in [`menu_mean`](../lean/MenuSharp/MenuMean.lean): the cap $T$ of the missed height, the loss $x$ in the kinks, the penalty $e$, the largest kink $U$, the shortest bin $\rho$, the smallest kink $s$, the steepest slope $Y$, the height $h$ of the levels, the constants of the wedge, the number of steps to a far point, $\eta$, $\eta_1$, the number $N$ of cells in a window, $\delta$, and last the length.

*Check:* `lake env lean oracle/lean/MenuSharp/Check.lean`. It has the example $f=\frac12+x$ and the axioms.
