# Knots placed by an estimated score

**Status. Draft, paused.** Written by one agent, read by nobody else. Nothing here is in Lean except the results cited in section 1.

* **Verdict on the lower bound (point 2).** It is false for placements that may use the sample in any way. Such a placement is the oracle with at most $\lambda T$ bins. For a linear density its excess risk is of order $\lambda^{-5}$ [quoted from tolerance.md], against about $\lambda^{-1/2}$ for a fixed grid. The bound is true for placements that do not depend on the sample, and also for a choice from the sample among $e^{o(T)}$ sets of knots (Theorem 2). There it holds with a function $\varphi_*\le\varphi$ that allows unequal spacing. In simulations $\varphi_*=\varphi$. That is not proved.
* **Verdict on the estimated density (point 3).** The limit is still the one with $\varphi$, also if the knots are weighted sample quantiles and so are observations (Theorem 3 and its corollaries). The pilot needs very little. One change of the rule is needed on $[0,1]$: mix with the **uniform** density, not with equal weights, and mix the measures, not the grids. *Recommended:* quantiles of the smooth density $\hat g_+^{1/3}|\hat g'|^{2/3}$, mixed with the uniform density. It needs only $\hat g\to f$ in $W^{1,1}$ and no division.
* **Written with proof:** Theorems 2, 2', 3, 5, Lemma 4, the corollaries, and Proposition 6(a), (b). The proofs are short and need a referee, above all steps 1 and 2 of Theorem 3.
* **Sketch only:** the rule on the line, Proposition 6(c).
* **Next step:** a second reader for Theorem 3, then section 6(c), then $\varphi_*=\varphi$.

Notation: $T=n^{1/3}$, $f\in H^1[0,1]$ a density, $\psi=f'/f$, $L_S$ the least loss with knots in $S$ (always $0,1\in S$), $N(I)$ the number of observations in $I$. Lengths in *local units* are multiplied by $T$. $c(a,b,\delta)$, $C(\delta)$, $C$ are as in [grid-general.md](grid-general.md), $\varphi(r)=C(1/r)$, and
$$\kappa(x,s)=c(|f'|,f,1/s)=(f|f'|)^{2/3}\varphi\bigl(s(f'^2/f)^{-1/3}\bigr),\qquad R(\lambda,\rho)=\int_0^1\kappa(x,\lambda\rho(x))\,dx .$$
$\varphi$ is continuous, $\frac1{12r^2}\le\varphi(r)\le\frac1{12r^2}+r$, and $\varphi(r)\ge\varphi(kr)\ge C$ for integers $k\ge1$.

*Placing knots by $\rho$* means: with $F_\rho(x)=\int_0^x\rho$, the knots are the quantiles $F_\rho^{-1}(j/G)$, $0\le j\le G$. Near $x$ they are almost equally spaced with gap $1/(G\rho(x))$.

## 1. The cited limit

**Theorem 1 (Lean, `placed_risk`, `placed_uniform` in `GridGeneral/PlacedLimit.lean`, another agent).** Let $G/T\to\lambda$, $\rho_n\ge c_0>0$ deterministic densities, $\rho_n\to\rho$ in $L^1$. Then $n^{2/3}\mathbb E L_{S_n}\to R(\lambda,\rho)$ for the $\rho_n$-quantiles $S_n$. The limit is uniform over deterministic $\rho_n$ in small $L^1$ balls around $\rho$.

For a density computed from the same sample the supremum over the ball must stand **inside** the expectation. That is Theorem 3. Its proof does not use Theorem 1.

## 2. Lower bounds

**Unequal spacing.** For a finite set $t=\{t_0<\dots<t_m\}$ let $V_{a,b}(t)$ be the least value of $\sum\bigl(\frac{a^2w^3}{12}+b\frac{(\Delta W)^2}w\bigr)$ over chains in $t$ from $t_0$ to $t_m$, $W$ a Brownian motion. Let $\kappa_*(a,b,s)$ be the infimum of $\mathbb EV_{a,b}(t)/(t_m-t_0)$ over all $t$ with $m\le s(t_m-t_0)$. It scales like $c$, with a function $\varphi_*\le\varphi$. By concatenation $\varphi_*$ is convex and nonincreasing. Let
$$R_*(\lambda)=\inf_\rho\int_0^1\kappa_*(|f'|,f,\lambda\rho)\,dx,\qquad\rho\ge0,\ \int\rho=1 .$$

**Theorem 2.** Let $\mathcal F_n$ be families of finite sets, fixed in advance, with $|S|\le(\lambda+o(1))T$ for $S\in\mathcal F_n$ and $\log|\mathcal F_n|=o(T)$. Then
$$\liminf_n n^{2/3}\,\mathbb E\min_{S\in\mathcal F_n}L_S\ge R_*(\lambda).$$
So a placement that depends on the sample through $o(T)$ nats cannot beat $R_*(\lambda)$. A single sequence of sets, or sets from an independent sample (condition on it), is a special case.

*Proof.* *Step 1, blocks with free ends.* Fix $q$ and cut $[0,1]$ into blocks $Q_J$ of length $q/T$. For $S$ let $V^\circ_J(S)$ be the least cost of a chain on $Q_J$ through points of $S\cap Q_J$, where the first and the last step pay only their bias and the others also $nE^2/w$, $E=P_n-P$. For every histogram $H$ with knots in $S$, $n\int_{Q_J}(H-f)^2\ge V^\circ_J(S)$: use the knots of $H$ in $Q_J$, and that a constant on an interval has at least the bias as loss. There is no error term. The empty chain gives $0\le V_J^\circ\le Tq^2\int_{Q_J}f'^2$, which is not random.

*Step 2, one block.* Replace $n$ by a Poisson number of observations. Let $\mu>0$. For almost every $x$, with $J=J(x)$,
$$\liminf_n\inf_S\bigl(\mathbb EV^\circ_J(S)+\mu|S\cap Q_J|\bigr)\ge\inf_t\bigl(\mathbb EV^\circ_x(t)+\mu|t|\bigr),$$
where the right side is the Gaussian model with $a=|f'(x)|$, $b=f(x)$ on $[0,q]$. Only sets with at most $M(x,q,\mu)$ points matter, by the bound in step 1. Suppose the claim fails along configurations $t^n$ of at most $M$ points. By compactness they converge, perhaps with points that collide. The centred counts at these points converge jointly in law to $\sqrt bW$ by Lindeberg's theorem, and the biases converge. Steps between points that collide have cost at least zero. So the lower limit in law of $V^\circ_J(t^n)$ is at least $V_x^\circ(t)$. Fatou gives a contradiction.

*Step 3, free ends are cheap.* Paying the variance at the two ends costs in mean at most $2b(4\log(M+1)+2)$, since each term is $b\chi^2_1$. $M$ is polynomial in $q$. So the right side of step 2 divided by $q$ is at least $D(x,\mu)-O_x(q^{-1}\log q)$ with $D(x,\mu)=\inf_s(\kappa_*(|f'|,f,s)+\mu s)$.

*Step 4, sum.* Keep the blocks with $T\int_{Q_J}f'^2\le K$. By Fatou and then $q\to\infty$, $K\to\infty$: uniformly in $S\in\mathcal F_n$ the Poisson mean of $T^{-1}\sum_JV_J^\circ(S)$ over these blocks has lower limit at least $\int D(x,\mu)dx-\mu\lambda$. The supremum over $\mu$ is $R_*(\lambda)$: the value $R_*(\lambda)$ is finite and convex in $\lambda>0$, and its conjugate is computed pointwise.

*Step 5, all sets at once.* Under the Poisson law the kept $V^\circ_J(S)$ are independent and lie in $[0,q^2K]$. By Hoeffding the sum falls $\varepsilon T$ below its mean with probability at most $e^{-c(\varepsilon,q,K)T}$. An event has under the law of $n$ observations at most $C\sqrt n$ times its Poisson probability. So the failure probability for some $S\in\mathcal F_n$ is at most $C\sqrt n\,|\mathcal F_n|e^{-cT}\to0$. The loss is nonnegative, so the claim follows. $\square$

**The value for $\varphi$.** If $\varphi_*=\varphi$ then the bound is $\inf_\rho R(\lambda,\rho)$, as proposed. *Simulation* (600 units, 200 paths, gaps alternate between $(1+t)/r$ and $(1-t)/r$; the entry is the cost minus the cost for equal gaps, same paths):

| $r$ | equal gaps | $t=0.25$ | $t=0.5$ | $t=0.9$ |
|---|---|---|---|---|
| 0.55 | 0.764 | +0.043(1) | +0.177(2) | +0.517(1) |
| 1 | 0.569 | +0.010(1) | +0.043(1) | +0.148(1) |
| 2 | 0.434 | +0.0045(4) | +0.019(1) | +0.077(1) |
| 8 | 0.310 | +0.0012(1) | +0.0050(2) | +0.023(1) |

For large $r$ a heuristic agrees: a gap $g$ is hit with probability proportional to $g$ and costs about $g^{1/2}$, and $\sum g^{3/2}$ is least for equal gaps. *Open:* a proof.

**Theorem 2' (placements that see the sample).** Let $|\{f=0\}|=0$, and let $\Psi(\lambda')$ be the limit of $m_G/T$ on the uniform grid with $G/T\to\lambda'$ (`grid_critical_count`, Lean). For every $\lambda>\Psi(\lambda')$ there are sets $S_n(X)$ with at most $\lambda T$ points and
$$\limsup_nn^{2/3}\,\mathbb EL_{S_n}\le R(\lambda',1).$$
*Proof.* Take the knots of the best histogram on the grid with $\lambda'T$ cells. Their number divided by $T$ tends to $\Psi(\lambda')$ in mean. On the exceptional event take a uniform grid with $\lfloor\lambda T\rfloor-1$ cells. Its scaled loss has bounded second moments, so this event contributes $o(1)$. $\square$

So the bound with $\inf_\rho$ is false for such sets. How much better they are:

* If $\inf f>0$, then $m_G\asymp T(G/T)^{1/5}$ [Q, grid-law.md]. So $\lambda T$ knots that see the sample do at least as well as about $\lambda^5T$ equally spaced ones.
* For $f=\frac12+x$ the least number of bins within $\tau=\delta n^{-2/3}$ of the oracle is $\asymp T\delta^{-1/5}$ [Q, tolerance.md, Theorem 1]. So the excess is $\asymp\lambda^{-5}$.
* *Simulation.* Let $\varphi_{\rm free}(r)$ be the least cost with $r$ knots per unit chosen after the path is seen (mesh 96, 40 paths, standard error 0.006, all rows on the same paths).

| $r$ | 0.565 | 0.75 | 1.05 | 1.42 | 1.60 |
|---|---|---|---|---|---|
| $\varphi_{\rm free}(r)$ | 0.410 | 0.319 | 0.269 | 0.253 | 0.250 |
| $\varphi(r)$ | 0.76 | 0.65 | 0.56 | 0.49 | 0.47 |

The excess of $\varphi_{\rm free}$ over its value at $r=\infty$ on this mesh, $0.248$, is close to $0.028\,r^{-5}$.

**The right class.** Placements with $o(T)$ nats of information about the sample, or placements that are locally regular in the sense of the next section. The second class may depend on the sample in any way, since its only local freedom is the phase of the grid, and a phase is worth nothing on long blocks.

## 3. Placements computed from the sample

For a finite $S$ and $x\in[0,1]$ let $I_S(x)$ be the gap of $S$ that contains $x$. Let $s:[0,1]\to(0,\infty)$ be measurable, the wanted number of knots per local unit. For $\eta,A>0$ let $\mathcal S_n(\eta,A)$ be the class of all $S$ with

* (R1) $\bigl|\{x:\ |T|I_S(x)|\,s(x)-1|>\eta\}\bigr|\le\eta$,
* (R2) no gap is longer than $A/T$.

**Theorem 3.** There are random variables $L^-_n\le U_n$, depending on $\eta$, $A$, $s$ and $f$, such that $L^-_n\le n^{2/3}L_S\le U_n$ for all $S\in\mathcal S_n(\eta,A)$ at once and
$$\lim_{\eta\to0}\limsup_{n\to\infty}\ \mathbb E\Bigl[\,|U_n-R_s|+|L_n^--R_s|\,\Bigr]=0,\qquad R_s=\int_0^1\kappa(x,s(x))\,dx .$$
So if random sets $S_n$ satisfy (R2) and $\Pr(S_n\in\mathcal S_n(\eta,A))\to1$ for each $\eta$, then $n^{2/3}L_{S_n}\to R_s$ in $L^1$. The sets may contain observations and may depend on the sample in any way.

*Proof.* *Step 1, geometry.* Fix $q$ and blocks $Q_J$ of length $q/T$, and $\tau>0$. Call $Q_J$ *good* for $S$ at $x\in Q_J$ if in local units $S\cap Q_J$ and some lattice $\theta+s(x)^{-1}\mathbb Z$ lie within $\tau$ of each other, up to distance $\tau$ from the ends. For each $\varepsilon$ the bad $x$ have measure at most $\varepsilon$ for all $S\in\mathcal S_n(\eta,A)$, if $\eta\le\eta_0(q,\tau,\varepsilon)$ and $n\ge n_0$. Indeed $s$ is approximately continuous almost everywhere, so off a small set $s(y)\approx s(x)$ for all $y\in Q_{J(x)}$ but a small share. By Fubini the exceptional set of (R1) also fills only a small share of most blocks. In such a block every gap that contains a normal $y$ has length close to $1/s(x)$. All other gaps lie in a set of small total length. The number of normal gaps is bounded, so the errors add up to at most $\tau$. Very short additional gaps do no harm, since they stay near a lattice point.

*Step 2, one block.* Let $x$ be a point where $f$ is differentiable, $Z_n$ the centred count process on the block divided by $T$. It converges in law to $\sqrt{f(x)}W$ on $[0,q]$, with bounded fourth moments of the supremum. Moving the ends of steps of length at least $1/(2s)$ by at most $\tau$ changes their cost by at most $C(\sup|Z_n|\,\omega_{2\tau}(Z_n)+\omega_{2\tau}(Z_n)^2+\tau)$, where $\omega$ is the modulus of continuity. Steps that collapse are dropped, which only lowers a cost. So for good $S$ the costs differ from those for the lattice with phase $\theta$ by an error that tends to zero in mean as $n\to\infty$, then $\tau\to0$. In the same way $\theta$ may be restricted to $k$ values, with an error that vanishes as $k\to\infty$ for fixed $q$.

*Step 3, the phase is worth nothing.* Let $V_m$ be the least cost on $m$ mesh cells of width $\delta=1/s(x)$ in the Gaussian model. Then $V_m/(m\delta)\to c:=\kappa(x,s(x))$ in $L^1$. To see this, choose $l$ with $\mathbb EV_l/(l\delta)\le c+\varepsilon$. By subadditivity $V_{ml}/(ml\delta)$ is at most a mean of $m$ independent copies of $V_l/(l\delta)$, so $\mathbb E(V_{ml}/(ml\delta)-c-\varepsilon)^+\to0$. Since $\mathbb EV_{ml}\ge cml\delta$, the negative part vanishes too. Therefore the minimum and the maximum over $k$ phases of cost$/q$ both tend to $c$ in $L^1$ as $q\to\infty$. Free ends change this by $O(q^{-1}\log q)$, as in Theorem 2.

*Step 4, lower variable.* Let $L_n^-=T^{-1}\bigl(\sum_J\inf_{S\text{ good}}V_J^\circ(S)-q^2T\sup_{|D|\le\varepsilon}\int_Df'^2\bigr)$, where the infimum is restricted to blocks good at typical points. The subtracted term pays for bad blocks, because $V_J^\circ\le Tq^2\int_{Q_J}f'^2$. Steps 2, 3 and Fatou give $\liminf\mathbb EL_n^-\ge R_s-o(1)$. The Hoeffding argument of Theorem 2, applied to these infima, gives $L_n^-\ge R_s-o(1)$ with probability tending to one.

*Step 5, upper variable.* In good blocks use the chain near the best lattice chain, from a point of $S$ at distance between $A$ and $2A$ local units from the left end to one at the same distance from the right end. In bad blocks use points of $S$ at distances between $A$ and $3A$. Join neighbouring blocks by one bin of length between $2A$ and $4A$. For count errors of bins with random ends use the lemma of [any-knots.md](any-knots.md): $\mathbb E\sup_{I\subset W}|(P_n-P)(I)|^2\le32P(W)/n$. The joining bins cost in total at most $16A^2T\int_{D}f'^2+C_fT/q$ in mean, where $|D|\le4A/q$. Bad blocks cost at most $9A^2T\sup_{|D|\le\varepsilon}\int_Df'^2$ plus a supremum over sets of blocks of total length $\varepsilon$ of variance terms $\Xi_J$ with $\mathbb E\Xi_J^2\le Cq^2$. This supremum is at most $\sum_J\Xi_J^2/(Kq)+K\varepsilon T$, so small for $K$ large and then $\varepsilon$ small. For good blocks use steps 2 and 3, and Pratt's lemma with the majorant $C(A^2T\int_{Q_J}f'^2+q)$. This gives $\limsup\mathbb EU_n\le R_s+o(1)$.

*Step 6.* If $Y\ge0$, $\mathbb EY\le R_s+\varepsilon$ and $Y\ge R_s-\varepsilon$ outside probability $p$, then $\mathbb E|Y-R_s|\le3\varepsilon+2pR_s$. Apply this to $U_n$. For $L_n^-\le U_n$ use $\mathbb E(U_n-L_n^-)\to0$. $\square$

*Remark.* The upper bound needs only that $S$ **contains** such a set. So additional knots never hurt.

**Lemma 4 (quantiles of a random measure).** Let $\rho\ge\varepsilon>0$ be a density on $[0,1]$ and $\hat\nu$ random probability measures with $\hat\nu\ge\varepsilon\,dx$. Suppose for every $\eta>0$ and $0<k<K$ that, in probability,
$$\Bigl|\Bigl\{x:\ \sup\bigl|\hat\nu(I)/|I|-\rho(x)\bigr|>\eta\Bigr\}\Bigr|\to0,\tag{Q}$$
the supremum over intervals $I\ni x$ with $k\le T|I|\le K$. Let $G/T\to\lambda$ and let $S_n$ consist of $0,1$ and the points $\inf\{x:\hat\nu[0,x]\ge j/G\}$. Then $n^{2/3}L_{S_n}\to R(\lambda,\rho)$ in $L^1$.

*Proof.* A gap $I$ satisfies $\hat\nu(\mathring I)\le1/G\le\hat\nu(\bar I)$. So $\varepsilon|I|\le1/G$, which is (R2). Let $x$ be outside the set in (Q). If $T|I_S(x)|<k$, an interval of length $k/T$ that contains $\bar I$ has mass at least $1/G$ and at most $(\rho(x)+\eta)k/T$. This is impossible for $k<1/(2\lambda(\rho(x)+1))$. The gap is not longer than $K/T$ by (R2). So (Q) applies to the gap itself and gives $G|I_S(x)|\rho(x)\to1$. This is (R1) with $s=\lambda\rho$. $\square$

**Corollary A (smooth rule, recommended).** Let the pilot satisfy $\|\hat g-f\|_1+\|\hat g'-f'\|_1\to0$ in probability, $\hat g$ absolutely continuous. Let
$$\hat\rho=(1-\varepsilon)\frac{\hat g_+^{1/3}|\hat g'|^{2/3}}{\int\hat g_+^{1/3}|\hat g'|^{2/3}}+\varepsilon,\qquad\rho_\varepsilon=(1-\varepsilon)\rho^*+\varepsilon,\qquad\rho^*=\frac{f^{1/3}|f'|^{2/3}}J .$$
For nonuniform $f$ and the $\hat\rho$-quantiles $S_n$, $n^{2/3}L_{S_n}\to R(\lambda,\rho_\varepsilon)$ in $L^1$.

*Proof.* By $|u^p-v^p|\le|u-v|^p$ for $u,v\ge0$, $p\le1$, and Hölder's inequality,
$$\int\bigl|\hat g_+^{1/3}|\hat g'|^{2/3}-f^{1/3}|f'|^{2/3}\bigr|\le\|\hat g-f\|_1^{1/3}\|\hat g'\|_1^{2/3}+\|f\|_1^{1/3}\|\hat g'-f'\|_1^{2/3}\to0 .$$
So $\|\hat\rho-\rho_\varepsilon\|_1\to0$. The weak type bound for the maximal function handles $\hat\rho-\rho_\varepsilon$, and Lebesgue's differentiation theorem handles $\rho_\varepsilon$. This gives (Q). $\square$

*Which pilots.* The cross-validated linear spline. It has $\|\hat g-f\|_2=o_P(1/T)$ and pieces of length $h\ge c/T$. Let $I_hf$ be the interpolation of $f$. Then $\|(\hat g-I_hf)'\|_2\le Ch^{-1}(\|\hat g-f\|_2+\|f-I_hf\|_2)$, and $h^{-1}\|f-I_hf\|_2\le\|f'-(I_hf)'\|_2$. This tends to zero if $h\to0$. If $h$ does not tend to zero, then $f$ itself is a spline of the family and the term is zero. On a piece with slope $\sigma\ne0$, $\int\hat g^{1/3}|\hat g'|^{2/3}=\frac34|\sigma|^{-1/3}|\Delta\hat g^{4/3}|$, so the quantiles are explicit. *No condition (D) is needed for the risk.*

**Corollary B (weighted sample quantiles).** Let $w=|\psi|^{2/3}$ and let $\hat w_i\ge0$ be weights, computed from the whole sample, with
$$\frac1n\sum_{i=1}^n|\hat w_i-w(X_i)|\to0\quad\text{in probability.}\tag{W}$$
Let $\hat\nu=(1-\varepsilon)\sum_i\hat w_i\delta_{X_i}/\sum_i\hat w_i+\varepsilon\,dx$. For the quantiles of $\hat\nu$ again $n^{2/3}L_{S_n}\to R(\lambda,\rho_\varepsilon)$ in $L^1$.

*Proof.* $w\in L^1(f\,dx)$, since $\int wf=J\le(\sup f)^{1/3}\int|f'|^{2/3}$. The total variation distance between $\hat\nu$ and $\nu_n=(1-\varepsilon)wP_n/J+\varepsilon\,dx$ tends to zero, and the weak type bound for the maximal function of a measure handles it. In $\nu_n$ replace $w$ by $\min(w,K)$. The rest has small mean mass and is handled in the same way. For bounded $w$ cut a window of length $K/T$ around $x$ into finitely many pieces. Each holds of order $T^2$ observations, so by Chebyshev its weighted mass divided by its length tends to $wf(x)$. Monotonicity gives all intervals. $\square$

*Why knots at observations do not matter.* A gap holds about $T^2$ observations. So its length fluctuates only by a factor $1+O(1/T)$, and one observation more or less in a bin changes nothing to first order. The adversary of section 2 needs changes of a gap by a fixed factor in a fixed share of the gaps.

*When (W) holds.* It is enough that $\frac1n\sum|\hat\psi-\psi|^{2/3}(X_i)\to0$. For the spline this needs a lower cut of $\hat g$ near zeros of $f$, for example $\max(\hat g,\kappa_n)$ with $\kappa_n\to0$ slowly. *I have only a sketch for this.* Corollary A avoids the question.

**Three details of the rule.**

1. *The share must be uniform on $[0,1]$.* Equal weights put no knots where $f$ is small. If $f\sim x^\alpha$ at zero, the first gap of an equal probability grid has length $b$ with $b^{\alpha+1}\asymp1/T$, and its bias alone gives $nL\ge cT^{1+1/(\alpha+1)}$, far more than $T$.
2. *Some share is needed.* For $\rho^*$ alone $\kappa(x,\lambda\rho^*)\ge\frac{J^2}{12\lambda^2}|\psi|^{2/3}$. This is not integrable for example if $f$ behaves like $e^{-1/x}$ at zero.
3. *Mix the measures, not the grids.* The union of two grids is not locally regular. Its limit is not given by $\varphi$ at the total density. By the remark after Theorem 3 it is at most $R((1-\varepsilon)\lambda,\cdot)$ for the first grid alone.

## 4. Many knots

Here $\lambda\to\infty$ after $n\to\infty$. Hypothesis, from another agent:
$$r^{1/2}(\varphi(r)-C)\to c\in(0,\infty)\quad(r\to\infty).\tag{H}$$

**Theorem 5.** Let (H) hold, $f$ nonuniform, and let $\varepsilon_\lambda\to0$ with $\varepsilon_\lambda^2\lambda^{3/2}\to\infty$, for example $\varepsilon_\lambda=\lambda^{-1/2}$. Then
$$R(\lambda,\rho_{\varepsilon_\lambda})-C\int(f|f'|)^{2/3}=cJ^{3/2}\lambda^{-1/2}(1+o(1)),\qquad J=\int f^{1/3}|f'|^{2/3},$$
and $\inf_\rho R(\lambda,\rho)-C\int(f|f'|)^{2/3}=cJ^{3/2}\lambda^{-1/2}(1+o(1))$. If (H) also holds for $\varphi_*$, the same is true for $R_*(\lambda)$, so for all placements in Theorem 2.

*Proof.* *Upper bound.* Let $r=\lambda\rho_{\varepsilon}(f/f'^2)^{1/3}$. Then $r\ge(1-\varepsilon)\lambda f^{2/3}/J$ and $r\ge\varepsilon\lambda(f/f'^2)^{1/3}$. By (H) $\varphi(r)-C\le Kr^{-1/2}$ for $r\ge1$, and $\varphi(r)\le2r^{-2}$ for $r\le1$. The part $r\ge1$, times $\lambda^{1/2}$, is dominated by $K'f^{1/3}|f'|^{2/3}$ and converges pointwise to $cJ^{1/2}f^{1/3}|f'|^{2/3}$. The part $r\le1$, times $\lambda^{1/2}$, is at most $2\lambda^{-3/2}\varepsilon^{-2}\int f'^2\to0$.
*Lower bound.* Let $\rho$ depend on $\lambda$, with $\lambda^{1/2}$ times the excess bounded. Fix $\delta>0$ and $r_\delta$ with $\varphi(r)-C\ge(c-\delta)r^{-1/2}$ for $r\ge r_\delta$. For $r\le r_\delta$, $\varphi(r)-C$ has a positive lower bound, because $\varphi(r)\ge\varphi(kr)>C$ for some integer $k$, $\varphi$ is continuous, and $\varphi\to\infty$ at zero. So the set $B$ where $r<r_\delta$ satisfies $\int_B(f|f'|)^{2/3}\to0$, hence $\int_Bf^{1/3}|f'|^{2/3}\to0$. On the complement $A$, by Hölder's inequality,
$$\int_A(f|f'|)^{2/3}r^{-1/2}=\lambda^{-1/2}\int_Af^{1/2}|f'|\rho^{-1/2}\ge\lambda^{-1/2}\Bigl(\int_Af^{1/3}|f'|^{2/3}\Bigr)^{3/2}\Bigl(\int\rho\Bigr)^{-1/2}.$$
Let $\lambda\to\infty$, then $\delta\to0$. $\square$

* *The estimated rule.* For each fixed $\lambda$ use Corollary A with $\varepsilon=\varepsilon_\lambda$. So the rule attains $cJ^{3/2}\lambda^{-1/2}(1+o(1))$ in this iterated limit. There is also a sequence $\lambda_n\to\infty$, slow enough, for which it holds along $n$. No rate for $\lambda_n$ is claimed.
* *Only the order known.* If $k_1r^{-1/2}\le\varphi(r)-C\le k_2r^{-1/2}$ for $r\ge1$, the same proof puts the excess of $\rho_{\varepsilon_\lambda}$ below $k_2J^{3/2}\lambda^{-1/2}(1+o(1))$ and the least excess above $k_1J^{3/2}\lambda^{-1/2}(1-o(1))$. So the rule has the best order, with a factor at most $k_2/k_1$. That $\rho^*$ is best is then not proved.
* *Another power.* If $r^p(\varphi(r)-C)\to c$, the same Hölder argument gives $\rho\propto f^{\frac1{1+p}-\frac13}|f'|^{2/3}$ and the least excess $c\lambda^{-p}\bigl(\int f^{\frac1{1+p}-\frac13}|f'|^{2/3}\bigr)^{1+p}$.

*Existence and uniqueness for fixed $\lambda$.* For $\varphi_*$ the problem is convex. A density is a minimizer if for one price $\mu$ it minimizes $\kappa_*(x,s)+\mu s$ at almost every $x$. It is unique on $\{f'\ne0\}$ if $\varphi_*$ is strictly convex where it is above $C$. Convexity of $\varphi$ and strict convexity are open.

## 5. Simulation of the rule

Truncated normal density on $[0,1]$ with mean $\frac12$ and standard deviation $0.15$, $\varepsilon=0.1$, cross-validated dyadic linear spline as pilot. Code, not in the repository: `/tmp/claude-0/s/849152280095/scratchpad/scount-blocks/score/rules.py` (also `pat.cpp`, `free.cpp` for section 2). Results are at the end of this file if they were ready when the work was paused.

## 6. The line

Let $f\in H^1(\mathbb R)$ be a density, $I=\int f'^2/f$.

**Proposition 6.** *(a)* $J\le I^{1/3}$. But for $\rho^*$ alone the limiting risk is infinite for the normal, Laplace and $t$ densities, and whenever $f>0$ and $\psi$ is bounded on a half line. *(b)* If $\int|f'|^{2/3}=\infty$, then $n^{2/3}\mathbb EL_S\to\infty$ for every sequence of blind placements with $O(T)$ knots. Finite Fisher information does not exclude this. *(c)* (Sketch.) If $\int|f'|^{2/3}<\infty$, there is a density $\tau$ with $\int f'^2/\tau^2<\infty$, and mixing $\rho^*$ with a share of such a $\tau$ restores sections 3 and 4.

*Proof.* (a) The first claim is Jensen's inequality. Theorem 2, or Theorem 3 on compact intervals, bounds the lower limit by $\int_{-K}^K\kappa(x,\lambda\rho^*)\ge\frac{J^2}{12\lambda^2}\int_{-K}^K|\psi|^{2/3}$. If $|\psi|\le B$ on a half line then $|\psi|^{2/3}\ge B^{-1/3}|\psi|$, and $\int|\psi|=\infty$ there because $\log f\to-\infty$. For the normal density $|\psi|=|x|$.
(b) $\varphi_*(r)\ge\frac1{12r^2}$ by convexity of $w^3$. So on $[-K,K]$ the limit is at least $\frac1{12\lambda^2}\inf_\rho\int_{-K}^Kf'^2\rho^{-2}\ge\frac1{12\lambda^2}\bigl(\int_{-K}^K|f'|^{2/3}\bigr)^3$, by Hölder. For the second claim let $f=c|x|^{-5/4}(2+\sin x)$ for large $|x|$, smooth in between. Then $f'^2/f\le C|x|^{-5/4}$ is integrable, and $|f'|^{2/3}\ge c'|x|^{-5/6}$ on a fixed share of every period is not.
(c) $\tau\propto|f'|^{2/3}$ has $\int f'^2/\tau^2=(\int|f'|^{2/3})^3$. Conversely $\int|f'|^{2/3}\le(\int f'^2/\tau^2)^{1/3}$. Also $J\le(\sup f)^{1/3}\int|f'|^{2/3}$, so Fisher information is not needed. For a rule take a fixed heavy tail, $\tau(x)=\frac1{2(1+|x|)^2}$ after an estimated location and scale, if $\int x^4f'^2<\infty$. This covers the normal, Laplace, $t$ and Cauchy densities. The plan: on compact intervals Theorem 3. In a shell $2^k\le|x|<2^{k+1}$ with $2^k\le cT$ the gaps are at most $C4^k/(\varepsilon\lambda T)$, and the tail argument of Theorem 3 in [any-knots.md](any-knots.md) gives a contribution at most $C\int_{|x|>K}(1+|x|)^4f'^2+C\Pr(|X|>K)$. Beyond that add the knots $\pm2^k$. There $\int f^2=o(T^{-2})$, because $f(x)^2\le\int_x^\infty f'^2\tau^{-2}\int_x^\infty\tau^2$. The estimate $\hat\rho^*$ is computed on $[-M_n,M_n]$ with $M_n\to\infty$ slowly. The proof of Theorem 5 carries over with $\varepsilon\tau$ in place of $\varepsilon$ and $\int f'^2/\tau^2$ in place of $\int f'^2$. $\square$

So the claim in [placement.md](placement.md) that $\rho^*$ needs no range and no truncation on the line holds for the finiteness of $J$, but not for the risk at fixed $G/T$. The natural condition on the line is $\int|f'|^{2/3}<\infty$, not finite Fisher information.

## 7. Open

1. $\varphi_*=\varphi$, that is, equal spacing is best. Then Theorem 2 is the proposed lower bound. For Theorem 5 only $r\to\infty$ is needed.
2. Hypothesis (H).
3. (W) for the spline weights near zeros of $f$.
4. A full proof of Proposition 6(c).
5. Rates: how fast may $G/T$ grow in Theorem 5 along $n$?

## Appendix. Raw output of the simulation in section 5

Columns: $n$, $G$, then $n^{2/3}\,\mathbb E L_S$ for [uniform grid, $\rho_\varepsilon$ known, sample quantiles with true weights, Corollary A with the pilot, sample quantiles with pilot weights], the mean number of spline pieces, and five standard errors. Rows that are missing were not finished.

```text
C int 0.7686935976583666
lambda 2 limits uniform 2.337 rho 2.020
1000 20 [2.087 1.791 1.807 1.934 1.964 7.25 ] se [0.024 0.019 0.019 0.021 0.021]
10000 43 [ 2.196  1.879  1.887  1.943  1.957 13.9  ] se [0.016 0.013 0.013 0.014 0.014]
100000 93 [ 2.286  1.96   1.973  1.994  1.998 19.147] se [0.014 0.012 0.012 0.013 0.012]
1000000 200 [ 2.291  1.962  1.964  1.977  1.984 32.267] se [0.017 0.015 0.015 0.015 0.015]
lambda 8 limits uniform 1.292 rho 1.166
1000 80 [1.081 0.955 0.968 0.993 1.004 7.25 ] se [0.016 0.016 0.016 0.016 0.016]
10000 172 [ 1.176  1.052  1.053  1.073  1.072 13.9  ] se [0.011 0.011 0.011 0.011 0.011]
100000 371 [ 1.251  1.126  1.127  1.136  1.138 19.147] se [0.011 0.011 0.011 0.011 0.011]
1000000 800 [ 1.248  1.122  1.123  1.126  1.127 32.267] se [0.014 0.013 0.013 0.013 0.013]

[exited with code 0]
```
