# The loss with a budget of $\lambda n^{1/3}$ bins

$f\in H^1[0,1]$ is a density that is not uniform. $T=n^{1/3}$ and $L(H)=\int_0^1(H-f)^2$. Histograms have finitely many real knots in $[0,1]$ and empirical bin masses. $|B|$ is the number of bins of the partition $B$, empty bins included, and $L(B)$ is the loss of its histogram. $L_*$ is the infimum of $L$ over all histograms of the sample, and $L_K$ the infimum over histograms with at most $K$ bins.

In Lean already: $n^{2/3}EL_*\to C\int(f|f'|)^{2/3}$ ([SharpRisk](../lean/SharpRisk)), and $L_{K_n}/L_*\to1$ if and only if $K_n/T\to\infty$ ([threshold.md](threshold.md)). This note computes the loss at $K=\lfloor\lambda T\rfloor$.

**Status.** Parts (1) to (5) and Proposition 8 in part (6) are verified in Lean ([Budget](../lean/Budget.lean), check with `lake env lean oracle/lean/BudgetCheck.lean`). The proof on paper was read by a second agent. No human has read it. The Lean proofs follow it with some changes, listed in Section 9.

| Part | Status |
|---|---|
| (1) priced limit | **in Lean** (`priced_tendsto`) |
| (2) budget limit | **in Lean** (`budget_tendsto`). No corner case exists for $t>0$, see Lemma 3 (`priceG_hasDeriv`) |
| (3) small prices | **in Lean**, both sides (`priceP_order`) |
| (4) order $\lambda^{-5}$ | **in Lean** (`budget_order`, `budget_slow`, and `budgetQ_of_pos`, `budgetQ_of_variation`, `budgetQ_of_pieces`, `exists_budgetQ_top` for $Q$). The lower bound holds for $\lambda\ge\lambda_0(f)$ only |
| (5) $\lambda\to0$ | **in Lean** (`budget_small`) |
| (6) allocation | the exact density of bins is **in Lean** (`bins_place`). Its order is proved on paper. The simple shape $m\propto|f'|^{2/3}f^{-1/6}$ for large $\lambda$ is **in Lean** if $Q<\infty$ (`few_bins`, on paper in [limit-constants.md](limit-constants.md), Corollary B) |
| $s^{-5/6}(P(s)-C)$ converges | **in Lean** (`exists_priceLaw`), [proof on paper](limit-constants.md), [refereed](../reviews/limit-constants-referee.md) by a second agent |

**Changes to the conjectures.**

* The mixture of two prices at a corner is not needed. $G^*$ is differentiable at every $t>0$, for every $f\in H^1$, although $P$ may have corners. So one price is enough.
* The lower bound in (4) cannot start at a universal $\lambda$ with this proof. It starts at $\lambda_0(f)$, where most of $Q$ comes from points with $f\ge t$. The upper bound holds for all $\lambda>0$.
* As $f\to0$ with $f'$ fixed, the integrand of $G^*(t)$ tends to $\frac14(6t)^{2/3}|f'|^{2/3}$ and not to $0$. The value $0$ at $f=0$ is harmless, because $f'=0$ almost everywhere on $\{f=0\}$.

## 1. The model constant and the theorem

**The function $P$.** For a cost $c(i,j)$, $i<j$, let $\mathrm{opt}(c,m)$ be the least cost of a chain $0=i_0<\dots<i_k=m$. Let $g_0,g_1,\dots$ be independent standard normal variables. For $a,b,t\ge0$ and $\delta>0$ put
$$c^t_{a,b,\delta}(i,j)=\frac{a^2((j-i)\delta)^3}{12}+\frac{b\,(g_i+\dots+g_{j-1})^2}{j-i}+t,\qquad R_t(a,b,\delta,m)=E\,\mathrm{opt}(c^t_{a,b,\delta},m),$$
$$P(s)=\inf_{m\ge1,\ \delta>0}\frac{R_s(1,1,\delta,m)}{m\delta},\qquad s\ge0.$$
For $t=0$ this is `modelRisk` and $P(0)=C$ is `sharpC`.

**Theorem.** Put $h_t(x)=(f|f'|)^{2/3}P(t/f)$ where $f>0$, and $h_t(x)=0$ where $f=0$ or $f'=0$. Put
$$G^*(t)=\int_0^1h_t\,dx,\qquad G(\lambda)=\sup_{t\ge0}\big(G^*(t)-\lambda t\big),\qquad Q=\int_{\{f>0,\ f'\ne0\}}|f'|^{2/3}f^{-1/6}\,dx\le\infty .$$

1. For every $t\ge0$, $\ \inf_B(nL(B)+t|B|)/T\to G^*(t)$ in the mean, and for every $\varepsilon>0$ the difference exceeds $\varepsilon$ with probability at most $C(f,t,\varepsilon)/n^2$.
2. For every $\lambda>0$, $\ n^{2/3}L_{\lfloor\lambda T\rfloor}\to G(\lambda)$ in the same two senses.
3. There are universal $0<c\le C'$ with $cs^{5/6}\le P(s)-C\le C's^{5/6}$ for $0<s\le1$. The upper bound holds for all $s>0$.
4. $G(\infty):=C\int(f|f'|)^{2/3}$ is the limit of $n^{2/3}EL_*$. With universal $c,C'>0$: $\ G(\lambda)-G(\infty)\le C'Q^6\lambda^{-5}$ for all $\lambda>0$. If $Q<\infty$, then $G(\lambda)-G(\infty)\ge cQ^6\lambda^{-5}$ for $\lambda\ge\lambda_0(f)$. If $Q=\infty$, then $\lambda^5(G(\lambda)-G(\infty))\to\infty$. The case $Q=\infty$ occurs in $H^1$.
5. With $I_1=\int|f'|^{2/3}$: $\ I_1^3/(12\lambda^2)\le G(\lambda)\le I_1^3/(12\lambda^2)+C(f)$ for all $\lambda>0$. So $\lambda^2G(\lambda)\to I_1^3/12$ as $\lambda\to0$.
6. Near-optimal histograms with budget $\lambda T$ have about $T\int_u^vm_\lambda$ bins in $[u,v]$, where $m_\lambda=(f'^2/f)^{1/3}P'(t/f)$ and $t$ maximizes $G^*(t)-\lambda t$. Section 7 has the precise statement and the formula for large $\lambda$.

**Notation.** $\Phi_t=\inf_B(nL(B)+t|B|)$, so $\Phi_0=nL_*$. *Sure* means that the exceptional set has probability at most $C/n^2$. $F$ is the distribution function of $f$. The *gap* of a partition with histogram $H$ is
$$g_B(x)=n\Big(P_n[0,x)-\int_0^xH\Big).$$
It is $0$ at every knot. It jumps by $+1$ at an observation and is continuous and nonincreasing elsewhere. So it takes every value that it passes downward.

## 2. Facts about $P$ and $G^*$

**Lemma 1.** *(a)* $P$ is concave, nondecreasing and continuous on $[0,\infty)$.
*(b)* $\frac14(6s)^{2/3}\le P(s)\le\frac14(6s)^{2/3}+(6s)^{-1/3}$ for $s>0$. So $P(s)\le P(1)+C's^{2/3}$ for all $s$.
*(c)* If $a,b>0$ then $R_t(a,b,\delta,m)\ge(ab)^{2/3}P(t/b)\,m\delta$. For fixed $a,b,t$ and $\varepsilon>0$ there are $\delta_0,\ell_0$ such that $R_t(a,b,\delta,m)\le((ab)^{2/3}P(t/b)+\varepsilon)m\delta$ whenever $\delta\le\delta_0$ and $m\delta\ge\ell_0$.
*(d)* $P(s)$ is the least mean cost per unit length over long intervals of $\sum(\ell^3/12+(\Delta W)^2/\ell+s)$ with free real knots.

*Proof.* (a) For fixed $g,\delta,m$ the number $\mathrm{opt}(c^s,m)$ is a minimum of finitely many affine nondecreasing functions of $s$. Means and infima keep concavity and monotonicity. So $P$ is concave and nondecreasing, and it is finite. A finite concave function is continuous on $(0,\infty)$. At $0$ it is an infimum of continuous functions, so $\limsup_{s\to0}P(s)\le P(0)$. Monotonicity gives the other inequality.

(b) A bin of length $\ell$ costs at least $\ell^3/12+s$, and $\ell^2/12+s/\ell$ has its minimum $\frac14(6s)^{2/3}$ at $\ell^3=6s$. For the upper bound take $m=1$ and $\delta=(6s)^{1/3}$. Then $R_s/\delta=\delta^2/12+(1+s)/\delta$.

(c) Let $\kappa=(b/a^2)^{1/3}$. In lengths divided by $\kappa$ the cost is $b$ times the cost with $a=b=1$ and price $t/b$. So $R_t(a,b,\delta,m)=b\,R_{t/b}(1,1,\delta/\kappa,m)$. This is at least $bP(t/b)m\delta/\kappa$, and $b/\kappa=(ab)^{2/3}$. For the upper bound use the proof for $t=0$ (`modelRisk_near`). It uses only subadditivity in $m$, that a finer mesh with the same end points has a smaller optimum, $R(m,r\delta)\le r^3R(m,\delta)$ for $r\ge1$, and that one bin over a remainder has bounded mean cost. The constant $t$ per bin changes none of these. In the third rule it helps, since $t\le r^3t$.

(d) Fix a length $\ell$. The mesh optimum is at least the free optimum on each path. As $\delta\to0$ the mesh optimum tends to the free optimum, because the cost of a finite partition is continuous in its knots. One bin gives an integrable majorant. So the means converge. The free means are subadditive in $\ell$, so their limit per length is the infimum over $\ell$. That infimum is the infimum over $\ell$ and $\delta$ of the mesh means. $\square$

**Lemma 2.** $G^*$ is finite, concave, nondecreasing and continuous on $[0,\infty)$, and $G^*(t)\le C(f)(1+t^{2/3})$.

*Proof.* By Lemma 1(b), $h_t\le P(1)(f|f'|)^{2/3}+C't^{2/3}|f'|^{2/3}$. This is integrable. Concavity and monotonicity pass to the integral, and continuity follows by dominated convergence. $\square$

**Lemma 3 (no corners).** $G^*$ is differentiable at every $t>0$, with
$$G^{*\prime}(t)=\int_{\{f>0\}}\theta\,P'(t/f)\,dx,\qquad\theta=(f'^2/f)^{1/3}.$$

*Proof.* Where $f>0$, the one-sided derivatives of $t\mapsto h_t(x)$ are $(f|f'|)^{2/3}f^{-1}P'(t/f\,\pm)=\theta P'(t/f\,\pm)$. By concavity the difference quotients of $h_{\cdot}(x)$ at points of $[t/2,2t]$ lie between $0$ and $h_{t/2}(x)/(t/2)$, which is integrable. So the one-sided derivatives of $G^*$ are the integrals of the one-sided derivatives. $P$ is concave, so $P'(s-)=P'(s+)$ except for $s$ in a countable set $S$. The two integrals can differ only on $\bigcup_{s\in S}\{f=t/s\}$. On a level set $\{f=c\}$ we have $f'=0$ at every point that is not isolated in the set and where $f$ is differentiable. Isolated points are countable. So (`level_slope`) $f'=0$ almost everywhere on this countable union, and $\theta=0$ there. $\square$

## 3. The priced limit (1)

**Mean, upper bound.** Take the proof of the upper bound in [sharp-risk-lean.md](sharp-risk-lean.md), Lemmas 12 to 15. Divide $[0,1]$ into $N\approx T/\ell$ blocks. Allow the knots of a mesh with $m$ cells in each block, and force knots at the block ends. The value of a block is $\mathrm{opt}(\mathrm{blockCost}+t,m)$.

* For almost every $x$ the mean value of the block that contains $x$ tends to $R_t(|f'(x)|,f(x),\ell/m,m)$. The central limit theorem for the $m$ cell counts gives this as for $t=0$. The optimum with price is still a continuous function of the counts, and it lies below the cost of one bin plus $t$.
* The mean cost of one bin plus $t$ is the majorant. Its average over the blocks converges to the integral of its limit. So Pratt's lemma applies as before.

Hence $\limsup E\Phi_t/T\le\ell^{-1}\int R_t(|f'|,f,\ell/m,m)\,dx$. Let first $m\to\infty$ and then $\ell\to\infty$. By Lemma 1(c) the integrand tends to $h_t$ where $ff'\ne0$. Where $f'=0$ one bin costs $f+t$, and this divided by $\ell$ tends to $0$. For integers $\ell$ and mesh widths $1/k$, subadditivity with one bin per unit of length gives the majorant $f'^2/12+f+t$ for all $\ell$ and $k$. So the integrals converge too.

**Mean, lower bound.** Take the comparison of [sharp-risk-lean.md](sharp-risk-lean.md), Lemma 7 (`compare`). From a partition $B$ it builds a chain in each block. Every inner step of the chain ends at its own knot of $B$. At most four further steps per block belong to the two ends. So with $V_J^t$ the value of block $J$ with price $t$,
$$\sum_JV_J^t\le(1+3\varepsilon)\big(nL(B)+t|B|\big)+\text{the old errors}+4tN .$$
Here $4tN/T\to4t/\ell$, which is small for large $\ell$. By Lemma 1(c) and Fatou's lemma the mean of the left side, divided by $T$, has lower limit at least $\int h_t$. So $\liminf E\Phi_t/T\ge G^*(t)$.

**Concentration.** This part is in Lean. `pin_concentrate` gives numbers $c_n$ such that the sum $S_t$ of the pinned block values with price $t$ is within $\varepsilon T$ of $c_n$, Sure. `pin_paste` gives $\Phi_t\le S_t$. `pin_cut` gives $S_t\le nL(B)+t|B|+r_n$ for all $B$ on a regular event, Sure, with $r_n/T\to0$. So $|\Phi_t-c_n|\le2\varepsilon T$, Sure. Always $0\le\Phi_t\le n\int(f-1)^2+t$, so the exceptional events change the mean by $O(1/n)$. Hence $c_n/T\to G^*(t)$, and (1) follows. $\square$

**Local form.** Let $[u,v]\subset[0,1]$, and let $S_t(u,v)$ be the sum of the pinned values over the blocks inside $[u,v]$. Then $S_t(u,v)/T\to\int_u^vh_t$, in the mean and Sure. *Proof.* The upper bound for the mean is local. The three upper bounds for $[0,u]$, $[u,v]$ and $[v,1]$ add up to the limit of the total, since the two blocks that contain $u$ and $v$ have value $o(T)$. So each upper bound is attained. Concentration is as before. $\square$

## 4. The budget limit (2)

**Lower bound.** If $|B|\le\lambda T$, then $nL(B)\ge\Phi_t-t\lambda T$. So $n^{2/3}L_{\lfloor\lambda T\rfloor}\ge\Phi_t/T-\lambda t$ for every $t$. By Lemma 2, $G^*(t)-\lambda t\to-\infty$ as $t\to\infty$, so the supremum in $G(\lambda)$ is attained at some finite $t_*$. Use (1) at $t_*$.

**Upper bound.** Let $0<\varepsilon<\lambda$ and let $B$ satisfy $nL(B)+t_*|B|\le\Phi_{t_*}+1$. For every $t\ge0$,
$$\Phi_t\le nL(B)+t|B|\le\Phi_{t_*}+1+(t-t_*)|B| .\tag{4.1}$$

*Case $t_*>0$.* By Lemma 3, $G^{*\prime}(t_*)=\lambda$. Take $\eta>0$ so small that the difference quotients of $G^*$ between $t_*$ and $t_*\pm\eta$ are within $\varepsilon/2$ of $\lambda$. Use (4.1) with $t=t_*\pm\eta$, and (1) at the three prices $t_*,t_*\pm\eta$ with error $\varepsilon\eta/8$. This gives $(\lambda-\varepsilon)T\le|B|\le(\lambda+\varepsilon)T$ for large $n$, Sure. Hence
$$nL(B)\le\Phi_{t_*}+1-t_*|B|\le\big(G^*(t_*)-\lambda t_*+\varepsilon'\big)T,\qquad\varepsilon'=\varepsilon(1+t_*)+\varepsilon .$$

*Case $t_*=0$.* (This does not occur, see the end of Section 5. The proof does not need that.) Then $G^*(t)-G^*(0)\le\lambda t$ for all $t>0$. Take a small $\eta>0$ and a $B$ with $nL(B)+\eta|B|\le\Phi_\eta+1$. By (4.1) with $\eta$ in place of $t_*$ and with $t=0$, $\eta|B|\le\Phi_\eta-\Phi_0+1\le(\lambda+\varepsilon)\eta T$, Sure. And $nL(B)\le\Phi_\eta+1\le(G^*(0)+\lambda\eta+\varepsilon)T$.

So in both cases $n^{2/3}L_{\lfloor(\lambda+\varepsilon)T\rfloor}\le G(\lambda)+\varepsilon'$ for large $n$, Sure. $G$ is a supremum of affine functions and finite on $(0,\infty)$, so it is convex and continuous there. Apply the bound to $\lambda-\varepsilon$ in place of $\lambda$ and let $\varepsilon\to0$.

**Mean.** $0\le L_{\lfloor\lambda T\rfloor}\le\int(f-1)^2$ as soon as $\lambda T\ge1$. So the exceptional events do not matter. $\square$

### For any loss and any count

The upper bound uses nothing about bins. This is the proof of [Theorem B of the entry](../entries/oracle-loss.md#from-a-price-to-a-budget) ([`budget_of_prices`](../lean/Budget/Duality.lean)), in its notation: a loss $a(i)$, a count $N(i)$, $G(t)$ the limit of the infimum of $a+tN$, a limit $\kappa\to\nu$ on the count, and $t_l$ the best price for the budget $l$. A second AI agent checked it. No human has read it.

*Proof.* Below: $a\ge(a+tN)-t\kappa$ if $N\le\kappa$, for the best $t$. Above: take $l<\nu$ near $\nu$ and a nearly best candidate at the price $t_l$. It is not better than the optimum at the prices $t_l\pm\eta$. Since $G$ has slope $l$ at $t_l$, this forces $N\approx l<\kappa$, so $a\approx G(t_l)-lt_l$. If $t_l=0$, use a small price in place of $t_l$ and compare with the price $0$. $\square$

*$G$ must have no corner.* For two candidates with $(a,N)=(0,2)$ and $(1,0)$, $G(t)=\min(2t,1)$. With the budget $1$ the least loss is $1$, but the supremum is $\frac12$ ([`corner`](../lean/Budget/Duality.lean)).

*Where it is used.* The finite form, [`three_prices`](../lean/Budget/Duality.lean), is the step in Lean for a limited number of bins, of bins with a weight in the loss, of runs, and of [bins with allowed partitions](../lean/Intrinsic/Budget.lean). The limits at a fixed price, $\int\theta f\,P(t/f)$ and $\int\theta f\,U(t/f)$, are inputs with separate proofs. A weight for which $G$ has corners, such as $v=1/f$, needs an [extra step](placement.md#5-other-weights-in-the-loss).

## 5. Small prices (3)

Both bounds are proved in the sample with the linear density $f_0=\frac12+x$, and (1) carries them to $P$. Let $I=\int f_0^{2/3}$. Since $f_0'=1$ and $\frac12\le f_0\le\frac32$, monotonicity of $P$ gives
$$I\,\big(P(\tfrac23t)-C\big)\le G^*(t)-G^*(0)\le I\,\big(P(2t)-C\big).\tag{5.1}$$

**Cells.** Let $2^d\in[T,2T]$. For $i\ge0$ let $w=2^{-i}$, and let the cells be the dyadic intervals $(k2^{-d-i},(k+1)2^{-d-i}]$ in the variable $F(x)$. A cell has length $h\in[\frac w{2T},\frac wT]$ in $F$, and at most $2h$ and at least $\frac23h$ in $x$. The observations are uniform in the variable $F(x)$.

**Lemma 4 (visited cells, `curve_cells_all`).** There is $K$ such that for every fixed $i$ and all large $n$ there is a random variable $V\ge0$ with $EV\le KTw^{-1/2}$ and the following property, almost surely. Let $B$ be any partition with $nL(B)\le D$, where $D$ is a given measurable function of the sample with $ED\le A_0T$. Let $\beta$ be any number. Then at most $V$ cells contain a point $x$ with $g_B(x)=\beta$. ($K$ depends on $A_0$ only.)

*Proof.* Let $y=F(x)$ and $v(y)=\sqrt n\,(\int_0^xH-y)$. Then $g_B(x)=\beta$ says $\sqrt n\,(v(y)+\beta/\sqrt n)=n(P_n[0,x)-y)$. The curve $v+\beta/\sqrt n$ has the energy of $v$, which is at most a constant times $nL(B)$. `curve_cells_all` holds for all curves of bounded energy and all finite sets of such points. $\square$

For $\beta=0$ the points include all knots (`pos_knots`).

### Upper bound

Let $0<t\le1$ and $w=2^{-i}$ with $t^{1/3}\le w\le2t^{1/3}$, or $w=1$. Take $B$ with $nL(B)\le nL_*+1$. In every cell keep the first and the last knot of $B$ and delete the knots between them. Keep $0$ and $1$.

* Replacing the bins between two knots $p<q$ by one bin raises $L$ by at most $\int_p^q(f_0-\bar f_0)^2=(q-p)^3/12$. Indeed, let $H_i$ be the old heights and $\bar H$ their mean. Then $\int(\bar H-f)^2=(q-p)(\bar H-\bar f)^2+\int(f-\bar f)^2$, and by Jensen the first term is at most $\sum\int_i(H_i-f)^2$.
* So one cell adds at most $n(2w/T)^3/12\le w^3$ to $nL$. At most $V$ cells contain knots, and at most $2V+1$ bins are left.

Hence $\Phi_t\le nL_*+1+(w^3+2t)V+t$. Take means, divide by $T$ and let $n\to\infty$. With (1), $G^*(t)-G^*(0)\le K(w^3+2t)w^{-1/2}\le C't^{5/6}$. By (5.1), $P(s)-C\le C's^{5/6}$ for $0<s\le\frac23$. For larger $s$ use Lemma 1(b) and $s^{2/3}\le C's^{5/6}$. $\square$

### Lower bound

The idea: a cell that $g_B$ passes near zero, without a knot, could profit from three new knots with a fixed probability. This probability can be computed by drawing the observations in the cell again. So such cells must often contain a knot.

**Lemma 5 (split gain).** Let $p<x<q$ lie in one bin of $B$ and let $g_B(p)=g_B(q)=0$ and $g_B(x)=-nu$. Then knots at $p$, $x$, $q$ lower $nL$ by exactly
$$n(q-p)\Big(u-\frac{u^2}{(x-p)(q-x)}\Big).$$

*Proof.* Knots at zeros of $g_B$ do not change the histogram. The knot $x$ changes the height on $(p,x)$ by $-u/(x-p)$ and the height on $(x,q)$ by $+u/(q-x)$. The square terms add $u^2/(x-p)+u^2/(q-x)$. The cross term is $2u$ times the difference of the means of $f_0$ over $(p,x)$ and $(x,q)$, which is $-\frac12(q-p)$. The height $H$ cancels. $\square$

**Lemma 6 (many cells meet the tube).** There are $c_1,b_1>0$ with the following property. Let $0<a\le b_1$ and let $w$ be fixed. For large $n$, with probability at least $3/4$, every $B$ with $nL(B)\le nL_*+c_1T$ has at least $c_1aT/w$ cells that contain a point with $|g_B|\le aT$.

*Proof.* By `ups_lower` there is $c>0$ such that, with probability tending to one, every $B$ with $nL(B)\le nL_*+cT$ has at least $cT^2$ observations with $g_B\in(-1,0]$. By `unit_shift` and `grid_sum` there are $b_1>0$ and a random variable $R$ with $ER\le\delta T^2$ such that, for all these $B$ and all $|b|\le b_1$ at once, at least $cT^2-R$ observations have $g_B\in(bT-1,bT]$. The set function in `grid_sum` is the number of observations at level $0$ minus the number at level $b$. It is additive over intervals and at most the number at level $0$, as `grid_sum` requires. This is the argument of `quiet_sum`, with a difference in place of an empty level.

Choose $\delta$ small. Then with probability at least $4/5$ every level has at least $cT^2/2$ observations. Sum over the integers $bT$ between $-aT+1$ and $aT$. At least $\frac c2aT^3$ observations have $|g_B|\le aT$, for large $n$. With probability tending to one no cell has more than $2nh\le2T^2w$ observations. So at least $\frac c4aT/w$ cells are met. $\square$

**Setup.** Let $c_3>0$ be the absolute constant of step 2. Let $\eta\in(0,1]$ be chosen in step 4, depending on absolute constants only. For small $t>0$ let $w=2^{-i}$ be the smallest dyadic number with $8t\le c_3w^3$. So $w\asymp t^{1/3}$. Put $a=\sqrt{w/\eta}$, and let $t$ be so small that $a\le b_1$. Then $n\to\infty$ with $t$, $w$ fixed. The price in steps 1 to 4 is $2t$ and the partitions of interest are the ones with
$$nL(B)+2t|B|\le\Phi_{2t}+\tfrac t2.\tag{5.2}$$
They satisfy $nL(B)\le D$ with $D=nL(B_0)+2t|B_0|+t$, where $B_0$ has $\lceil T\rceil$ equal bins. So $ED\le A_0T$ and Lemma 4 applies. Put
$$M=\frac{\Phi_{2t}-\Phi_t}t+1 .$$
Every $B$ with (5.2) has $\Phi_t\le nL(B)+t|B|\le\Phi_{2t}+\frac t2-t|B|$, so $|B|\le M$. The knots in $(0,1]$ are as many as the bins. So at most $M$ cells contain a knot of $B$.

*Step 1. Values without the data of one cell.* Fix a cell $I_j$. Let $Y$ be the observations outside $I_j$ together with the number $N$ of observations in $I_j$. If $B$ has no knot in $I_j$, then the value $nL(B)+2t|B|$ and the numbers $g_B$ at the two ends of $I_j$ depend on $Y$ only. Let $\Phi^j$ be the infimum of $nL(B)+2t|B|$ over these $B$. Call $I_j$ *promising* if some $B$ without a knot in $I_j$ has value at most $\Phi^j+t$ and $|g_B|\le2aT$ at both ends of $I_j$. This is a property of $Y$. Call $I_j$ *important* if $\Phi_{2t}\le\Phi^j-t$.

A partition with (5.2) has a knot in every important cell, since otherwise its value would be at least $\Phi^j\ge\Phi_{2t}+t$. Such partitions exist, so the number of important cells is at most $M$.

*Step 2. Promising cells are often important.* There are $p_0=p_0(\eta)>0$ and $N_0$ with
$$P(I_j\text{ is important}\mid Y)\ge p_0\quad\text{if }I_j\text{ is promising and }N\in[\tfrac12nh,2nh],\ n\ge N_0.$$

Given $Y$, the $N$ observations are independent and uniform in $I_j$, in the variable $F$. Let $S(\tau)$ be the number of them in the first part $\tau$ of the cell. Let $E$ be the event
$$S(\tau)-N\tau\ \ge\ M_\eta\sqrt N\ \text{ for }\tau=\tfrac18,\tfrac58,\tfrac34,\qquad S(\tau)-N\tau\ \le\ -M_\eta\sqrt N\ \text{ for }\tau=\tfrac14,\tfrac38,\tfrac78 .$$
By the central limit theorem $P(E\mid Y)$ tends to a positive number as $N\to\infty$, the probability that a Brownian bridge has these six properties. The event $E$ does not depend on $B$. So it is enough to show: if $I_j$ is promising, $N$ is as above and $E$ holds, then $I_j$ is important.

Take $B$ as in the definition of promising, with height $H$ on the cell and $g_0,g_1$ the values of $g_B$ at its ends. Let $\ell$ be the length of $I_j$ in $x$ and let $\rho(\tau)\ell$ be the distance in $x$ from the left end to the point $\tau$. Then $nH\ell=N-(g_1-g_0)$, and at the point $\tau$
$$g_B=(1-\rho)g_0+\rho g_1+\big(S(\tau)-N\tau\big)-N(\rho-\tau).$$
Since $f_0$ is Lipschitz, $|\rho-\tau|\le Ch$. So the last term is at most $Cnh^2\le CTw^2$. The first two are at most $2aT=2\eta^{-1/2}T\sqrt w$ in size, and $\sqrt N\ge\frac12T\sqrt w$. Hence for $M_\eta=C(1+\eta^{-1/2})$ and $w\le1$ we have $g_B\ge Tw^2$ at $\tau=\frac18,\frac58,\frac34$ and $g_B\le-Tw^2$ at $\tau=\frac14,\frac38,\frac78$.

The gap takes the values that it passes downward. So it has a zero $p$ between $\tau=\frac18$ and $\frac14$, and a zero $q$ between $\frac34$ and $\frac78$. Let $y=n\ell^2/256$, which is at most $Tw^2/64$. Between $\frac38$ and $\frac58$ the gap rises from below $-y-1$ to above $0$ by jumps of size $1$. So it has a value in $[-y-1,-y]$ at some $x$ there. For large $n$ we have $x-p$ and $q-x$ at least $0.12\ell$ and $q-p\ge0.49\ell$. In Lemma 5, $u=\ell^2/256+O(1/n)$ and $(x-p)(q-x)\ge0.0144\ell^2$. So the bracket is at least $\frac12u$ for large $n$, and the gain is at least $n\ell^3/1100$. With $\ell\ge\frac23h\ge\frac w{3T}$ this is at least $c_3w^3$ with $c_3=1/30000$.

The new partition has three more bins. So its value is at most
$$\Phi^j+t+6t-c_3w^3 .$$

This is at most $\Phi^j-t$, because $8t\le c_3w^3$. So $I_j$ is important.

*Step 3. Few cells of the tube are left at a large distance.* Let $B$ satisfy (5.2). Call a cell a *tube cell* if it contains a point with $|g_B|\le aT$, and an *escape* if in addition $|g_B|>2aT$ at one of its ends. Going from a point to the right, there are two kinds of passage in an escape: between $[-aT,aT]$ and the outside of $[-2aT,2aT]$, downward or upward.

* A downward passage takes the value $\frac32aT$ or $-\frac32aT$ inside the cell. By Lemma 4 for $\beta=\pm\frac32aT$ there are at most $2V$ such cells.
* An upward passage goes over $\frac32aT$ or over $-\frac32aT$. Between two upward passages over the same level in different cells the gap passes this level downward. For the level $\frac32aT$ the first passage ends at the right end of its cell, so the downward one lies in a later cell, and not after the cell of the second passage. For the level $-\frac32aT$ the second passage starts at the left end of its cell, so the downward one lies in an earlier cell, and not before the cell of the first passage. In both cases different pairs of consecutive upward passages give different cells. So there are at most $2V+2$ such cells.

Hence there are at most $4V+2$ escapes.

*Step 4. Count.* A tube cell that is not an escape contains a knot of $B$ or is promising. Indeed, if $B$ has no knot in $I_j$ then its value is at least $\Phi^j$ and at least $\Phi_{2t}$, and at most $\Phi_{2t}+\frac t2\le\Phi^j+t$. So
$$\#\{\text{tube cells of }B\}\le M+\#\{\text{promising cells}\}+4V+2 .\tag{5.3}$$
By the upper bound in (3) and Markov's inequality, $\Phi_{2t}+\frac t2\le nL_*+c_1T$ with probability at least $3/4$, if $t$ is small and $n$ large. With Lemma 6, on an event of probability at least $\frac12$ the left side of (5.3) is at least $c_1aT/w=c_1\eta^{-1/2}Tw^{-1/2}$. Take means. By step 2 and step 1, $p_0E\#\{\text{promising}\}\le E\#\{\text{important}\}+o(1)\le EM+o(1)$, where $o(1)$ is the mean number of cells with $N\notin[\frac12nh,2nh]$. Therefore
$$\Big(\frac{c_1}{2\sqrt\eta}-4K\Big)Tw^{-1/2}\le(1+p_0^{-1})\,EM+3 .$$
Choose $\eta$ with $c_1/(2\sqrt\eta)\ge5K$. Then $EM\ge c\,Tw^{-1/2}$ for large $n$, with $c>0$ independent of $t$ and $w$. So
$$E\Phi_{2t}-E\Phi_t\ge c\,t\,w^{-1/2}T-t .$$
Divide by $T$ and use (1): $G^*(2t)-G^*(t)\ge c\,t^{5/6}$ for all small $t$. By (5.1), $P(4t)-C\ge I^{-1}(G^*(2t)-G^*(0))\ge c\,t^{5/6}$. So $P(s)-C\ge cs^{5/6}$ for $0<s\le s_0$, and for $s_0\le s\le1$ with a smaller $c$ by monotonicity. $\square$

**Consequence.** For all $s>0$ let $P'$ be either one-sided derivative. By concavity $P'(s)\le(P(s)-C)/s\le C's^{-1/6}$. There is also $c>0$ with
$$cs^{-1/6}\le P'(s)\qquad(0<s\le1).$$
Indeed, for $A>1$ with $As\le1$ we have $(A-1)sP'(s)\ge P(As)-P(s)\ge(cA^{5/6}-C')s^{5/6}$. Take $A$ large. For $s$ between $1/A$ and $1$ use that $P'$ is nonincreasing and positive. It is positive because $P$ is concave and unbounded.

Since $P'(0+)=\infty$ and $\{f'\ne0\}$ has positive measure, also $G^{*\prime}(0+)=\infty$. So the maximizers of $G^*(t)-\lambda t$ are positive, and $G(\lambda)>G(\infty)$ for every $\lambda$. This is a second proof of the threshold in [threshold.md](threshold.md), part (b).

### Which proof for Lean

**Lower bound.** Two proofs.

* *(A) New observations in a cell.* The proof above. It needs one cell at a time, one fixed event for a multinomial vector, the visited cells (`curve_cells_all`, in Lean) and the tube (`ups_lower`, `unit_shift`, `grid_sum`, in Lean).
* *(B) Windows.* This is the proof in [tolerance.md](tolerance.md). Let a block of unit length be divided into windows of length $w$. For all curves of bounded energy at once, a fixed share of the windows that meet the tube has the up and down pattern. So $\text{cost}(\pi)+s|\pi|\ge\text{opt}+\sum\min(s,cw^3)$ over these windows. The words "at once" need an entropy bound over curves (Lemma 2 there), and also a lower bound for the mass of a tube on every scale. Neither is in Lean in the needed form.

(A) is shorter, because the conditional probability in step 2 is for one partition that is fixed by the data outside the cell. No union over curves is needed there. The uniform statements it needs are in Lean. I estimate about 850 lines for (A) and 1200 or more for (B).

**Upper bound.** Three proofs.

* *(A) Thin out the knots.* The proof above. About 150 lines, since `curve_cells_all` and `pos_knots` are in Lean.
* *(B) Regular knots and a union over chains.* The optimal chain satisfies the first-order conditions, so its curve is $C^{1,1}$ and can be approximated by few pieces. Then a union bound over the pieces gives the number of visited windows. This is self-contained, but about 700 to 900 lines.
* *(C) Time near the curve* (`near_time_majorant`). This bounds the time that $|g_B|$ is small, for all curves. The fluctuation in the worst cells costs a factor $\sqrt{\log(1/s)}$. So it does not give the exact power.

Choose (A) in both cases.

## 6. Large and small budgets (4), (5)

**Lemma 7.** For $A,\lambda>0$: $\ \sup_{t\ge0}(At^{5/6}-\lambda t)=\dfrac{5^5A^6}{6^6\lambda^5}$, attained at $t=(5A/6\lambda)^6$.

**Upper bound.** By (3) for all $s>0$, $h_t-h_0\le C'(f|f'|)^{2/3}(t/f)^{5/6}=C't^{5/6}|f'|^{2/3}f^{-1/6}$. So $G^*(t)-G^*(0)\le C'Qt^{5/6}$, and Lemma 7 gives $G(\lambda)-G(\infty)\le C'^6Q^6\lambda^{-5}$ for all $\lambda>0$.

**Lower bound.** Let $Q_t=\int_{\{f\ge t,\ f'\ne0\}}|f'|^{2/3}f^{-1/6}$. By (3) for $s\le1$, $G^*(t)-G^*(0)\ge c\,Q_t\,t^{5/6}$. As $t\to0$, $Q_t$ increases to $Q$.

* Let $Q<\infty$. $Q>0$ since $f$ is not uniform. Choose $t_1>0$ with $Q_t\ge\frac{11}{12}Q$ for $t\le t_1$. Put $t=(5cQ/6\lambda)^6$, which is at most $t_1$ for $\lambda\ge\lambda_0(f)$. Then $\lambda t=\frac56cQt^{5/6}$ and
$$G(\lambda)-G(\infty)\ge cQ_tt^{5/6}-\lambda t\ge\tfrac1{12}cQ\,t^{5/6}=\tfrac1{12}(5/6)^5c^6Q^6\lambda^{-5}.$$
* Let $Q=\infty$. For every $A$ there is $t_1$ with $cQ_t\ge A$ for $t\le t_1$. Take $t=(5A/6\lambda)^6$. By Lemma 7, $\lambda^5(G(\lambda)-G(\infty))\ge5^5A^6/6^6$ for large $\lambda$. $\square$

The start $\lambda_0(f)$ cannot be replaced by a universal number in this proof. For small $\lambda$ part 5 is the right order.

**When is $Q$ finite?** On $\{f>0\}$, $\ |f'|^{2/3}f^{-1/6}=(4/3)^{2/3}|(f^{3/4})'|^{2/3}$. By Hölder's or Jensen's inequality each of the following is sufficient.

* $f\ge\kappa>0$. Then $Q\le\kappa^{-1/6}\int|f'|^{2/3}$.
* $f^{3/4}$ has bounded variation. Then $Q\le(4/3)^{2/3}(\mathrm{Var}f^{3/4})^{2/3}$. This holds if $f$ has finitely many monotone pieces, whatever its zeros.
* $\int_{\{f>0,f'\ne0\}}f^{-1/4}<\infty$. Then $Q\le(\int f'^2)^{1/3}(\int f^{-1/4})^{2/3}$.

**Example with $Q=\infty$.** Let $w_k=k^{-6/5}/\zeta(6/5)$, so $\sum w_k=1$. Divide $(0,1]$ into adjacent intervals of lengths $w_1,w_2,\dots$, from right to left. On the $k$-th interval let $f$ be the tent with height $aw_k$ that is $0$ at both ends. Its slopes are $\pm2a$. Put $f(0)=0$. Then $f$ is Lipschitz, so $f\in H^1$. The integral is $\frac a2\sum w_k^2$, and $a$ is chosen so that it is $1$. One tent contributes
$$2(2a)^{2/3}\int_0^{w_k/2}(2ax)^{-1/6}dx=\tfrac{12}5(2a)^{1/2}(w_k/2)^{5/6}$$
to $Q$, and $\sum w_k^{5/6}=\mathrm{const}\cdot\sum k^{-1}=\infty$. $\square$

Lean uses a shorter example (`exists_budgetQ_top`): $f=c\,x^6(2+\sin x^{-5})$ is Lipschitz, and near $0$ the integrand of $Q$ is at least of order $\cos^2(x^{-5})/x$ up to a bounded term.

**Small budgets.** By Lemma 1(b), $h_t\ge\frac14(6t)^{2/3}|f'|^{2/3}$. So $G^*(t)\ge\frac14(6t)^{2/3}I_1$ with $I_1=\int|f'|^{2/3}$. The supremum of $\frac14(6t)^{2/3}I_1-\lambda t$ is at $t=I_1^3/(6\lambda^3)$ and equals $I_1^3/(12\lambda^2)$. For the other side, Lemma 1(b) gives for $t\ge1$
$$G^*(t)\le\tfrac14(6t)^{2/3}I_1+(6t)^{-1/3}\int f|f'|^{2/3}\le\tfrac14(6t)^{2/3}I_1+C(f).$$
For $t\le1$, $G^*(t)\le G^*(1)$. So $G(\lambda)\le I_1^3/(12\lambda^2)+C(f)$. $\square$

This is the bias of the best step function with $\lambda T$ steps. The noise only enters the constant.

## 7. Where the bins are (6)

Fix $\lambda>0$ and a maximizer $t>0$ of $G^*(t)-\lambda t$. Put
$$m_\lambda(x)=\theta(x)P'(t/f(x))\ \text{ where }f>0,\qquad\theta=(f'^2/f)^{1/3},$$
and $m_\lambda=0$ elsewhere. By Lemma 3, $m_\lambda$ is defined almost everywhere and $\int m_\lambda=\lambda$. It does not depend on the choice of $t$. If $t<t'$ are two maximizers, then $\theta P'(t/f)\ge\theta P'(t'/f)$ and both integrals are $\lambda$.

**Proposition 8 (proved).** Let $[u,v]\subset[0,1]$ and $\varepsilon>0$. There is $\delta>0$ such that, for large $n$, Sure, every $B$ with $|B|\le(\lambda+\delta)T$ and $n^{2/3}L(B)\le G(\lambda)+\delta$ has a number of bins with left end in $[u,v)$ that differs from $T\int_u^vm_\lambda$ by at most $\varepsilon T$.

*Proof.* We have $nL(B)+t|B|\le(G(\lambda)+\lambda t+\delta(1+t))T=(G^*(t)+\delta(1+t))T$. Let $N'$ be the number of bins that begin in a block that lies inside $[u,v]$. For $t'=t\pm\eta$ use the price $t'$ in these blocks and $t$ in the others. `pin_cut_block` holds for each block and any price. So the sum of these pinned values is at most $nL(B)+t|B|+(t'-t)N'+o(T)$. By the local form of (1) the sum is $T\big(G^*(t)+\int_u^v(h_{t'}-h_t)+o(1)\big)$. Hence
$$(t'-t)N'\ge T\Big(\int_u^v(h_{t'}-h_t)-\delta(1+t)-o(1)\Big).$$
Divide by $\pm\eta$. The proof of Lemma 3 holds on $[u,v]$, so the difference quotients tend to $\int_u^vm_\lambda$ as $\eta\to0$. First take $\eta$ small, then $\delta$ small compared with $\varepsilon\eta$, then $n$ large. This gives $|N'-T\int_u^vm_\lambda|\le\varepsilon T$.

The other bins with left end in $[u,v)$ begin in one of the two blocks that contain $u$ and $v$. These blocks lie inside intervals of length $2\kappa$ around $u$ and $v$ for large $n$. By the bound just proved for these two intervals there are at most $T(\int m_\lambda+2\varepsilon)$ such bins, with the integral over the two intervals. This is small for small $\kappa$. $\square$

**The size of $m_\lambda$ (proved).** By the consequence in Section 5,
$$m_\lambda\le C't^{-1/6}|f'|^{2/3}f^{-1/6}\ \text{everywhere},\qquad m_\lambda\ge ct^{-1/6}|f'|^{2/3}f^{-1/6}\ \text{where }f\ge t.$$
If $Q<\infty$ and $\lambda\ge\lambda_0(f)$, integration gives $c(Q/\lambda)^6\le t\le C'(Q/\lambda)^6$. So $m_\lambda$ lies between $c$ and $C'$ times $\lambda|f'|^{2/3}f^{-1/6}/Q$ where $f\ge t$.

**The shape.** By [limit-constants.md](limit-constants.md), Theorem P, $s^{-5/6}(P(s)-C)\to c_0$ as $s\to0$, and $Q<\infty$. $P$ is concave, so $P'(s)\sim\frac56c_0s^{-1/6}$. By dominated convergence with the bound $P'(s)\le C's^{-1/6}$, as $\lambda\to\infty$
$$\frac{m_\lambda}\lambda\to\frac{|f'|^{2/3}f^{-1/6}}Q\ \text{ in }L^1,\qquad\lambda^5\big(G(\lambda)-G(\infty)\big)\to\frac{5^5}{6^6}c_0^6\,Q^6 .$$
The convergence for $s\to0$ is proved in [limit-constants.md](limit-constants.md), with $c_0=c_P$. The heuristic reason is that near the optimum, on the scale $s^{1/3}$, only the paths near the zeros of the gap matter. They look like Brownian motion with a parabola, and the picture is the same on all small scales.

## 8. Numbers

The simulation in [sim/fewbins](../sim/fewbins/fit.txt) has the price $s$, the number $r$ of bins per unit of length and the excess $e$ of the cost without the price. So $P(s)-C=e+sr$.

| $s$ | $r$ | $e$ | $s^{-5/6}(P(s)-C)$ | $\frac65rs^{1/6}$ | $er^5$ |
|---|--:|--:|--:|--:|--:|
| 0.001 | 2.391 | 0.0004 | 0.88 | 0.91 | 0.03 |
| 0.003 | 2.065 | 0.0012 | 0.94 | 0.94 | 0.05 |
| 0.01 | 1.678 | 0.0042 | 0.97 | 0.94 | 0.06 |
| 0.03 | 1.341 | 0.0108 | 0.95 | 0.90 | 0.05 |
| 0.1 | 1.007 | 0.0313 | 0.90 | 0.82 | 0.03 |
| 1 | 0.529 | 0.2063 | 0.74 | 0.64 | 0.01 |

If $s^{-5/6}(P(s)-C)\to c_0$, columns four and five both tend to $c_0$ and $er^5\to5^5c_0^6/6^6$. The value $er^5\approx0.05$ for $1.7\le r\le2.1$ would give $c_0\approx0.95$, and columns four and five are near this value. **This plateau is not the limit.** The limit exists ([limit-constants.md](limit-constants.md)), and the estimate is $c_0=c_P\approx0.84\pm0.05$.

* *The first row has a mesh error.* The mesh is finite, so the number of bins is too small at small prices, and $e$ has only one digit. A finer program ([loctime.txt](../sim/fewbins/loctime.txt)) gives $0.957$ in place of $0.88$ at $s=0.001$, and $0.983$ to $1.002$ without the ends of the interval. So the fall from $0.97$ to $0.88$ in this table is not the approach to the limit.
* *The scaled excess is not monotone.* In the finer runs it rises to about $0.99$ near $s=10^{-3}$ and then falls slowly. The correction to the limit is positive and is $10$ to $20$ percent for $s$ between $10^{-5}$ and $10^{-2}$ (limit-constants.md, section 10).

The gain formula of Lemma 5, Lemma 7 and the supremum in part 5 were checked numerically.

## 9. Check of the proof

Points that could fail, and why they do not.

* **Order of limits.** In Section 5, $t$ and so $w$ are fixed while $n\to\infty$. The constants $c_1,K$ do not depend on $w$. `curve_cells_all` has one constant for all depths. Only then $t\to0$. $\eta$ is fixed before $t$.
* **Circularity.** The lower bound in (3) uses the upper bound in (3), for $\Phi_{2t}\le nL_*+c_1T$. The upper bound uses (1) and Lemma 4 only. (2) does not use (3).
* **The price in Section 5.** It is $2t$, so three new bins cost $6t$. One $t$ is the slack of $B$ and one $t$ is the margin that makes a cell important. This is $8t$ in total.
* **The choice of $B$ in step 2.** $B$ may depend on $Y$ but not on the observations in $I_j$ beyond their number. The event $E$ does not depend on $B$. So no measurable choice of $B$ is needed. The infima $\Phi_t$ and $\Phi^j$ must be measurable. `pinBlock_measurable` has the needed argument for $\Phi_t$.
* **Infima that are not attained.** Every step uses partitions within a fixed margin of the infimum.
* **Ties.** An exact zero of $g_B$ is at a point that is determined by $Y$ and the integer count. So it is an observation with probability zero, once $B$ is fixed. Alternatively move the knot slightly.
* **Escapes.** The gap can jump upward over a level, but only by $1$, and downward passages are exact. So only downward passages are used in Lemma 4, for the shifted level. The energy is that of the unshifted curve.
* **Zeros of $f$.** They matter only through $h_t$, by Lemma 1(b). The proof of (3) uses a density that is bounded below.
* **Constants in (5.1).** $P$ is evaluated at $t/f_0\in[\frac23t,2t]$.

The least detailed place is the mean limit in (1). It refers to the old proof and only says what changes. The place with the most new content is step 2 in Section 5. A reader should check these two first.

**Changes in the Lean proof.**

* *Step 1 in Section 5.* No $\Phi^j$ and no important cells. One near minimizer for the price $2t$ is chosen measurably from countably many partitions, and the event is that it has a knot in the cell.
* *Pattern.* Eight parts of equal length with signs $+-\cdot+-+-$. All three passages are downward, so the gap takes the values $0$, $-y$, $0$ exactly. The probability is bounded below by tilting and Chebyshev's inequality.
* *Lower bound in (3).* It uses only that $P$ is continuous at $0$, not the upper bound.
* *Upper bound in (3).* Among the partitions made by merging inside cells take one with the fewest bins.
* *Proposition 8.* Each bin gets the price of its left end. So the count on $[u,v)$ is exact and the two edge blocks need no argument.

## 10. Plan for Lean (done)

The order below gives a result after each stage. Risk is about surprises, not length.

**Stage A. The priced constant and (1).**

| | Lemma | From | Lines | Risk |
|---|---|---|--:|---|
| A1 | `priceRisk`, `priceP`; subadditive, refinement, widening, `priceP_mul_le`, near the infimum, scaling | copies of SharpRisk/Model, Constant with $+t$ | 250 | low |
| A2 | `priceP` concave, monotone, continuous at 0; the two bounds of Lemma 1(b) | new | 120 | low |
| A3 | Block limit and upper bound with price | SharpRisk/BlockLimit, Average, UpperBound | 200 | low |
| A4 | Comparison with price: chain steps against knots | SharpRisk/Compare, Ends, LowerBound | 350 | medium |
| A5 | `priced_tendsto`: mean and Sure | `pin_concentrate`, `pin_paste`, `pin_cut` | 120 | low |

If the old lemmas are generalized with a parameter $t$ instead of copied, A1, A3 and A4 become shorter, but finished files change.

**Stage B. The budget limit (2).**

| | Lemma | From | Lines | Risk |
|---|---|---|--:|---|
| B1 | $G^*$ finite, concave, continuous; growth $t^{2/3}$ | A2 | 100 | low |
| B2 | Lemma 3, `HasDerivAt` for $t>0$ | `level_slope` in GridGeneral/BestBudget has the level sets, and `budget_cont` there is a model; countably many corners of a concave function | 130 | low |
| B3 | (4.1), count of a near minimizer, both cases | A5 | 120 | low |
| B4 | `budget_tendsto`: Sure and in the mean; $G$ convex, continuous | | 120 | low |

**Stage C. Small prices, upper bound.**

| | Lemma | From | Lines | Risk |
|---|---|---|--:|---|
| C1 | Merging costs at most $(q-p)^3/12$ | histogram algebra, compare the lemmas on merges in the repository | 80 | low |
| C2 | Thin partition: two knots per cell | `Finset` of first and last knots | 120 | medium |
| C3 | $G^*(t)-G^*(0)\le Kt^{5/6}$ for $f_0$, then $P$ | `curve_cells_all`, `pos_knots`, `density_h1`, A5 | 100 | low |

After stage C one has the upper bounds of (4) and all of (5).

**Stage D. Small prices, lower bound.**

| | Lemma | From | Lines | Risk |
|---|---|---|--:|---|
| D1 | Lemma 6, all levels at once, then the sum over levels | `ups_lower`, `unit_shift`, `grid_sum`; model: Threshold/QuietSum | 180 | medium |
| D2 | Escapes, at most $4V+2$ | `curve_cells_all`, `HasEnergyOn.add_const` | 120 | medium |
| D3 | Split gain and the partition with three more knots | Lemma 5; compare SharpCount/ContactGain | 120 | medium |
| D4 | The six-point event has probability at least $p_0$, given $N$ | central limit theorem for cell counts | 120 | medium |
| D5 | Step 2: the value without the data of a cell, the conditional probability, measurability of $\Phi^j$ | new. A sample as an outside part, a number and an inside part | 200 | **high** |
| D6 | Steps 1 and 4, conclusion for $P$ | | 100 | low |

**Stage E. Consequences.** Lemma 7, both bounds of (4), the case $Q=\infty$, sufficient conditions, (5): 200 lines, low risk. The tent example: 120 lines, medium risk, since infinite sums of tents are awkward. Proposition 8: 200 lines, medium risk. It can wait.

The sum is about 3200 lines. **Proposed order: A, B, C, E (upper bounds and (5)), D, E (lower bounds).** The first contract could be A and B only. That is a complete theorem: the exact limit for every $\lambda$.

*D5 in detail.* A way to avoid conditional laws: replace the observations in $I_j$ by fresh ones. Let $X'$ be the sample in which each observation in $I_j$ is replaced by an independent uniform point of $I_j$ (in the variable $F$). Then $X'$ has the law of $X$ and the same $Y$. So $P(\text{promising},E)$ is a double integral over $X$ and the fresh points, and Fubini's theorem gives step 2 without conditional probabilities. This should be tried on paper in Lean terms first.

## 11. Fewer than $n^{1/3}$ bins

Verified in Lean: `few_knots`, `few_free` and `few_menu` in [FewKnots](../lean/FewKnots.lean). `few_knots` takes the best menu of $K_n$ cells for each $n$, not only menus given by a density. Its proof uses Fatou's lemma in place of steps 1 to 3 below. A second agent read the proof here. $I=\int|f'|^{2/3}$. A *menu* is a set of allowed knots that is fixed before the sample is seen.

**Theorem A.** Let $K_n\to\infty$ and $K_n/T\to0$. Then $K_n^2L_{K_n}\to I^3/12$ in the mean and in probability. For the menu with $K_n$ cells and a density $\rho$ that is bounded below, $K_n^2L\to\frac1{12}\int f'^2/\rho^2$. The infimum over $\rho$ is $I^3/12$, with $\rho\propto|f'|^{2/3}$. So with few knots, knots chosen after seeing the sample are no better to first order than knots fixed before.

*Proof.* Let $A_K$ be the least $\int(f-H)^2$ over all step functions $H$ with at most $K$ steps. Always $L_K\ge A_K$.

*Lower bound, $\liminf K^2A_K\ge I^3/12$.* Let $\varepsilon,\delta>0$. Take $g$ piecewise linear with $M$ pieces and $\|f'-g'\|_2\le\varepsilon$. For a partition $B$ let $b_f(B)$ be the least $\int(f-H)^2$ over step functions $H$ on $B$.

1. Let $B$ have $K$ bins. Add the nodes of $g$ and $\lceil\delta K\rceil$ equally spaced points. The new partition $B'$ has at most $K'=(1+\delta)K+M+2$ bins, all of length at most $1/(\delta K)$, and $b_f(B)\ge b_f(B')$.
2. By Poincaré's inequality on each bin, $\sqrt{b_f(B')}\ge\sqrt{b_g(B')}-\varepsilon/(\pi\delta K)$.
3. $g$ is linear on each bin of $B'$. So a bin $i$ costs $g'^2|i|^3/12=(\int_i|g'|^{2/3})^3/12$. By Hölder's inequality $b_g(B')\ge(\int|g'|^{2/3})^3/(12K'^2)$.

Let $K\to\infty$, then $\varepsilon\to0$, then $\delta\to0$. $\square$

*Menus.* The loss with one bin per cell of the menu is the squared bias plus noise. The noise has mean at most $\sum p_i/(n|I_i|)\le\sup f\cdot K/n$ if the cells have comparable lengths, and in general $\frac1n\sum_i\frac1{|I_i|}\int_{I_i}f\le K\sup f/n$. This is $o(K^{-2})$ since $K^3/n\to0$. The squared bias of the full menu, times $12K^2$, tends to $\int f'^2/\rho^2$, by the same approximation. The scaled cell lengths tend to $1/\rho$ almost everywhere, and they are at most $1/c$ if $\rho\ge c$, so dominated convergence applies. Every histogram on the menu has at least this bias. So the limit is exact. For the upper bound on $L_{K_n}$ use $\rho=(1-\eta)|f'|^{2/3}/I+\eta$. $\int f'^2/\rho^2\to I^3$ as $\eta\to0$ by dominated convergence, since $f'^2/\rho^2\le(1-\eta)^{-2}I^2|f'|^{2/3}$. $\square$

*Check.* For $f\propto1+0.9\sin5x$ and $K=400$ the ratio of the bias to its limit is $0.998$ for $\rho\propto|f'|^{2/3}$ and $1.000$ for the uniform menu.

**Between the extremes.** Let the budget be $\lambda T$ knots. The table is for the linear model with $r$ knots per natural unit of length: cost per unit length for a menu, $\varphi(r)$, and for free knots, from [the simulation](../sim/fewbins/fit.txt). Simulation, not a proof.

| $r$ | menu | free knots | ratio |
|--:|--:|--:|--:|
| 0.375 | 0.966 | 0.704 | 1.4 |
| 0.53 | 0.775 | 0.426 | 1.8 |
| 0.75 | 0.647 | 0.298 | 2.2 |
| 1.0 | 0.563 | 0.251 | 2.2 |
| 1.7 | 0.458 | 0.224 | 2.0 |
| 2.1 | 0.427 | 0.221 | 1.9 |

The ratio tends to one at both ends. For few knots both losses are the same bias. For many knots both tend to the oracle, the free ones like $r^{-5}$ and the menu like $r^{-1/2}$. Seeing the sample first matters most near one knot per natural unit.
