# Bin counts on fine grids: the logarithm removed, and the gap that is left

**Update.** For the least count the order is now proved in Lean on every grid, for every positive nonuniform density in $H^1[0,1]$ ([`grid_count_full`](../lean/GridH1/FullCount.lean), by another route: [count-upper-gap.md](count-upper-gap.md)). So the gap below is closed for the least count, without Lemma M.

**Status.** Written by an AI agent and [refereed](../reviews/fine-grid-counts-referee.md) by a second one. The referee found no error in the proof of Theorem F. A false claim about Lemma M, a reading of the simulations that claimed too much, and smaller points are repaired here. Not formalized, no human has read it. Section 2 proves Theorem F. It removes the logarithms from the lower bounds of Theorem D1 of [grid-general.md](grid-general.md) for $n^{8/9}\le G\le n^2$. The proof uses quoted lemmas, marked [Q], and one new lemma (Lemma T), proved here. It does **not** close the gap $n^{1/30}$. Section 3 sharpens the missing lemma of grid-general.md, section 5.2, and explains why the method of section 2 cannot give more. Section 4 is on the constant for $T\ll G\ll n^{3/4}$. It has a reduction and numbers, no proof. Section 5 has the simulations, with scripts in `oracle/sim/finegrid/`. Marks: **[P]** proved here, **[Q]** quoted, **[H]** heuristic, **[N]** numerical.

## 0. Setting

$X_1,\dots,X_n$ are iid with a linear density $f$, $\inf f>0$, slope $s\ne0$, mainly $f=\frac12+x$. By reflection let $s>0$. The notation is that of grid-general.md, section 5.1. $G$ is the number of grid cells, $\nu=n/G$, $\theta=sn/G^2$, $T=n^{1/3}$, $t=TF(x)$. $Z$ is the scaled empirical process in $t$, a compensated Poisson process with jumps $\varepsilon=1/T$ and variance one per unit time. $u$ is the scaled fit, $X=Z-u$, $\mathcal E=\int u'^2$. Every knot of a fit is a zero of $X$. A bin with $q$ cells and $k$ observations has height $v=k/q$. Further
$$q_b=n^{-1/5}G^{3/5},\qquad b=(T/G)^{2/5},\qquad J=n^{4/15}G^{1/5}=Tb^{-1/2}.$$
A cell has length of order $T/G$ in $t$, and $q_b$ cells have length of order $b$. $m_G^-$ is the least number of occupied bins among the exact minimizers. Known: $m_G^-\le CJ$ for $T\le G\le n^2$ [Q, tolerance.md and grid-general.md 5.1], and $m_G^-\ge cJ$ for $G\le C_0n^{8/9}$ (Theorem D1). $C,c$ are constants that may depend on $f$ and change from line to line.

## 1. Results

**Theorem F [P, using quoted lemmas].** There is $c>0$ such that with probability tending to one

| range | lower bound for $m_G^-$ | $\lambda$ | $\kappa=\lambda/b$ |
|---|---|---|---|
| $n^{8/9}\le G\le n^{4/3}$ | $c\,n^{1/3}G^{1/8}$ | $G^{-1/4}$ | $(G/n^{8/9})^{3/20}$ |
| $n^{4/3}\le G\le n^2$ | $c\,n^{1/6}G^{1/4}$ | $TG^{-1/2}$ | $(n^2/G)^{1/10}$ |

In both rows the bound is $cT\lambda^{-1/2}=cJ\kappa^{-1/2}$. *(b)* More precisely, there are $\eta,\eta'>0$ such that with probability tending to one every minimizer has more than $\eta'J$ bins, or has knots in more than $\eta T\lambda^{-1/2}$ of the cells of length $\lambda$ in $t$.

Theorem D1 had the same bounds divided by $\log(2+Gn^{-8/9})$ and by $\log(2+n^2/G)$. With the upper bound $CJ$, **the order of $m_G^-$ is now known up to the factor $\kappa^{1/2}\le n^{1/30}$, with no logarithm.** The factor is largest at $G=n^{4/3}$. At $G=n^{8/9}$ and $G=n^2$ the bound is of order $J$.

*The idea.* Theorem D1 uses long windows, of length $\lambda$, so that the profit strip $\theta W^2$ is high. It pays $\log(\lambda/b)$ per bin in the count of chains. Here the windows keep the natural length $W=C_*q_b$. But they are placed at distance at least $d$ cells, $\lambda\asymp dT/G$, from the ends of their bin. There the strip is at least $\theta d^2$, since the strip $\theta i(q-i)$ grows with the distance $i$ from the end. The count of chains is then the one of the natural scale and costs no logarithm. The price is the tube time near the knots. Lemma T bounds it by $a\sqrt\lambda$ per knot, uniformly over all fits. This is small against the total $Ta$ only if there are fewer than $\eta T\lambda^{-1/2}$ knots. That is where $\kappa^{-1/2}$ comes from.

**Proposition M [P].** Let $n^{8/9}\le G\le n^2$ and let Lemma M of section 3 hold. Then $m_G^-\ge cJ$ with probability tending to one. Lemma M follows from the missing lemma of grid-general.md 5.2, if that lemma is stated for the good blocks. It asks for less: it is only about windows close to the end of a bin that is not long, with the strip that the window really has. Section 3 also explains [H, N] why no choice of window positions avoids it.

**On the constant (section 4) [H, N].** The conjectured constant is $c_*=\lim_{\theta\to0}\psi(\theta)\theta^{-4/15}$ of the lattice problem, and $m_G^-/J\to c_*\int(f'^2/f)^{4/15}$ for $T\ll G\ll n^{3/4}$. For $f=\frac12+x$ the integral is $1.0157$. I give a crossover function $\Phi$ that joins the mesh law to the price law of [limit-constants.md](limit-constants.md). It shows why the proof of Theorem P does not carry over: there the count is a derivative along the scaling direction, here it is a derivative across it, at a fixed point. New lattice values give $c_*\approx0.95$, with a standard error of $0.007$ at the smallest scale and a possible drift up to $0.97$ [N].

## 2. Proof of Theorem F

### 2.1 Quoted facts

All from grid-general.md, section 5.1, and the sources quoted there.
* **(Q1) Blocks.** With probability tending to one there are $cT$ disjoint blocks of bounded length in $t$, from a deterministic division, on which every minimizer has energy at most one and small $u$. The tube time $|\{t\text{ in blocks}:|X_t|\le a\}|$ is at least $2c_1Ta$ for every minimizer, if $C/T\le a\le a_0$. $c_1$ depends on $f$ only.
* **(Q2) Tube lemma** (draft count-growth.tex, Lemma 1). On $[0,1]$, for a compensated Poisson process with jumps $\varepsilon$, there is $Q\ge1$ with all moments bounded uniformly in $\varepsilon$ such that $\int_0^1\mathbf 1\{|Z_--u|\le a\}dt\le Qa$ for all $u$ with $e(u)\le1$ and all $\varepsilon\le a\le1$.
* **(Q3) Frequencies** (tolerance.md, Lemma 2). Let $w'\le1$ and let $\xi_t\in\{0,1\}$ depend on the increments of $Z$ on $[t,t+w']$ only, with $\Pr(\xi_t=1)\le p$. Then for all $u$ with $e(u)\le1$ at once and $\varepsilon\le A\le1$
$$\int\mathbf 1\{|X_t|\le A\}\xi_t\,dt\le CpQA+Rw'A^{-2/3}\ell_A,\qquad\ell_A=(1+\log\tfrac1A)^4 .$$
$R$ has all moments bounded, uniformly in $\varepsilon,w',p,A$. The lemma is stated with $\Pr(\xi_t=1)=p$. Its proof of the upper bound uses only $\mathbb E[e^{\xi_t}\mid\mathcal F_t]\le e^{(e-1)p}$, so $\le p$ is enough.
* **(Q4) Lemma D2, Lemma D3** with general $(W,h)$, under their assumptions $h\le\frac14$, $\mu=h(W/\nu)^{1/2}\ge1$, $\nu W\ge C$, $hW\ge C$. D3 is used for a window all of whose sites $i$ have strip $\theta i(q-i)\ge h$. Then a site with $\{vi\}\in(0,h)$ and $U_i=\lfloor vi\rfloor$ is profitable. This is all that the proof of D3 uses about the position of the window. The same holds for right windows with (3').
* **(Q5) Lemma D4**, with its proof, for general $(W,h)$: the tube time at width $a=\sqrt w$ in bins of bad height is at most
$$K\bigl\{\max(|S_A|,(T^2w)^{-1})^{1/30}+\sqrt w\bigr\}Ta+CKA^{-1/2}Ta,\qquad|S_A|\le C\frac{1+\log(1/h)}{hW}+\frac{CA\nu}{Th^2}.$$
$K$ does not depend on $A$, $h$, $W$.
* **(Q6) Survival of chains.** For a fixed chain of knots and counts, if the times that can be used have measure at least $c_1Ta/2$, the chain survives with probability at most $e^{-c_2Tw^{-1/2}}\prod_iC(1+\nu q_i)^{-1/2}$, with $c_2$ depending on $f$ only. The sum over chains with $N$ bins of the transition weights is at most $\exp(C N\log(w/b)+CN\log(CKJ_w/N))$, $J_w=Tw^{-1/2}$, by (J) at scale $w$ (end of the proof of D1).

### 2.2 Parameters

$C_*$ is a large constant, fixed first. $W=C_*q_b$ cells, $w=WT/G$, $a=\sqrt w$. So $w\asymp C_*b$ and $Tw^{-1/2}\asymp C_*^{-1/2}J$. $K_h$ is a large constant, chosen later. Put $f^+=\max f$.

| range | strip $h$ | distance $d$ in cells | $\lambda=2dTf^+/G$ |
|---|---|---|---|
| (ii) $n^{8/9}\le G\le n^{4/3}$ | $K_hn^{1/3}G^{-1/2}$ | $\max((h/\theta)^{1/2},9W)$, $(h/\theta)^{1/2}\asymp K_h^{1/2}n^{-1/3}G^{3/4}$ | $\asymp K_h^{1/2}G^{-1/4}$ |
| (iii) $n^{4/3}\le G\le n^2$ | $6\nu f^+$ | $\max((h/\theta)^{1/2},9W)$, $(h/\theta)^{1/2}\asymp G^{1/2}$ | $\asymp\max(TG^{-1/2},C_*b)$ |

In both cases $\theta d^2\ge h$ and $d\ge9W$. Every time within $d$ cells of a knot is within $\lambda$ of it in $t$. In (ii) the maximum is $(h/\theta)^{1/2}$ once $K_h$ is large after $C_*$, since then $\lambda/w\asymp(K_h^{1/2}/C_*)\kappa\ge9$ with $\kappa\ge1$. In (iii) it is $(h/\theta)^{1/2}$ unless $n^2/G$ is bounded, since $G^{1/2}/q_b=(n^2/G)^{1/10}$. If it is $9W$, then $\lambda\asymp C_*b$ and the bound of Theorem F is of order $J$ anyway.
The following hold for large $n$, once $C_*$ and then $K_h$ are large [P, by computing exponents]:
* $h\le\frac14$. In (ii) $h\le K_hn^{-1/9}$. In (iii) $h\asymp n/G\le n^{-1/3}$.
* $\nu W=C_*n^{4/5}G^{-2/5}\ge C_*$ and $hW\ge C$. In (ii) $hW=K_hC_*n^{2/15}G^{1/10}$.
* $\mu\ge1$. In (ii) $\mu=K_hC_*^{1/2}n^{-4/15}G^{3/10}\ge K_hC_*^{1/2}$, since $G\ge n^{8/9}$. In (iii) $\mu\asymp(\nu W)^{1/2}\ge cC_*^{1/2}$.
* $\lambda\to0$, $\lambda/a\to0$, and $\lambda^{2/3}a^{-1}(\log n)^5\to0$. In (ii) $\lambda^{2/3}/a\asymp G^{1/30}n^{-1/15}\le n^{-1/45}$. In (iii) $\lambda^{2/3}/a\asymp n^{7/45}G^{-2/15}\le n^{-1/45}$, or $\asymp b^{1/6}$ if $\lambda\asymp C_*b$. The ratio $\lambda/a$ is smaller still.

**Case (iii): every height works [P].** Active heights satisfy $v\le\frac32\nu f^+$, so $h\ge4v$. As in grid-general.md 5.1, the least $r$ in both parts of the proof of D2 is $r=1$, with $p=0$. This needs $v\ge8/W$, true as $\nu W\ge C_*$, and $h/v\le\mu$, true as $h/v\le12f^+/\inf f$ and $\mu\ge cC_*^{1/2}$. So D2 and D3 hold for every height. Lemma D4 is not needed.

**Case (ii): Lemma D4 at the new strip [P from (Q5)].** $|S_A|\le C(1+\log n)/(K_hC_*n^{2/15}G^{1/10})+CA/K_h^2$, since $\nu/(Th^2)=1/K_h^2$. Also $T^2w\asymp\nu W\to\infty$. So for every $\epsilon>0$ there are $A$ and then $K_h$ with: with probability tending to one, for every minimizer the tube time at width $a$ in bins of bad height, bad for $(h,W)$, is at most $\epsilon Ta$. **This is the step that fixes $h$.** A smaller strip makes the term $CA\nu/(Th^2)$ large.

### 2.3 Lemma T: the tube time near knots

**Lemma T [P, using (Q1) to (Q3)].** Let $w\le\lambda\le1$ with $\lambda\to0$ and $\lambda^{2/3}a^{-1}(\log\frac1\lambda)^5\to0$, $\lambda/a\to0$, $a=\sqrt w\ge1/T$. For every $\epsilon>0$ there is $Q_0$ such that with probability tending to one, for every minimizer,
$$\bigl|\{t\text{ in good blocks}:|X_t|\le a,\ {\rm dist}(t,\text{knots})\le\lambda\}\bigr|\le CQ_0\,a\sqrt\lambda\,N_\lambda+\epsilon Ta,$$
where $N_\lambda\le N$ is the number of cells $[j\lambda,(j+1)\lambda)$ that contain a knot.

*Proof.* Fix a block $B$ and cut it into cells $c_i$ of length $\lambda$. Let $u$ be any curve with $\int_Bu'^2\le1$, and let $S$ be any set of zeros of $X=Z-u$ in $B$.

*Conventions.* Blocks have bounded length, not length one. Stretching a block to length one keeps the energy and changes the widths by constants, so (Q2) and (Q3) apply. The last cell of a block may be shorter and counts as an edge cell. The cells of the blocks need not be the cells in the definition of $N_\lambda$. This costs a factor $2$. Knots outside $B$ within $\lambda$ of $B$ are covered by the edges.

*Edges.* Times within $\lambda$ of a point of $S$ in one of the first three or the last three cells of $B$ lie within $4\lambda$ of an end of $B$. Over the $cT$ blocks they have measure at most $CT\lambda=o(Ta)$.

*Local tube constants.* For an interval $I$ let
$$Y(I)=\sup\Bigl\{\frac{|\{t\in I:|Z_t-v_t|\le a\}|}{a\sqrt{|I|}}:\int_Iv'^2\le1\Bigr\}.$$
Adding a constant to $v$ does not change the energy. So $Y(I)$ depends on the increments of $Z$ on $I$ only. Stretch $I$ to unit length: $Z$ is divided by $|I|^{1/2}$, the jumps become $\varepsilon|I|^{-1/2}$, the radius becomes $a|I|^{-1/2}\in[\varepsilon|I|^{-1/2},1]$ for $w\le|I|\le1$, and the energy does not change. So by (Q2) $Y(I)$ is at most a variable with the law of $Q$, and $\Pr(Y(I)\ge y)\le C_my^{-m}$ for every $m$, uniformly. Trivially $Y(I)\le\sqrt{|I|}/a$. $Y$ is monotone in this sense: if $I\subset I'$ then $Y(I)\sqrt{|I|}\le Y(I')\sqrt{|I'|}$, since a curve on $I$ extends to $I'$ by constants with the same energy.

*Inner cells.* Let $c_i$ contain a point of $S$ and not be an edge cell. Let $I_i=c_{i-1}\cup c_i\cup c_{i+1}$ and $Y_i=Y(I_i)$. The times within $\lambda$ of $S\cap c_i$ lie in $I_i$. On $I_i$ the energy of $u$ is at most one. So they carry tube time at most $Y_ia\sqrt{3\lambda}$. The cells with $Y_i\le Q_0$ give at most $\sqrt3Q_0a\sqrt\lambda N_\lambda$ in total.

*Cells with $Y_i>Q_0$.* Let $Q_0=2^{j_0}$. For $j\ge j_0$ let $\mathcal C_j$ be the set of inner cells $c_i$ that contain a zero of $X$ and have $2^j\le Y_i<2^{j+1}$. Then $\mathcal C_j$ is empty for $2^j>\sqrt{3\lambda}/a$. I bound $|\mathcal C_j|$ as in the proof of Lemma 3(a) of tolerance.md, at cell length $\lambda$ and with one more local condition.
Let $c_i\in\mathcal C_j$, let $X(s-)=0$ at some $s\in c_i$, and let $t\in c_{i-2}$. Then $0<s-t\le3\lambda$, so
$$|X_t|\le|Z_{s-}-Z_t|+|u_s-u_t|\le O_t+\sqrt{3\lambda},\qquad O_t=\sup_{0\le r\le3\lambda}|Z_{t+r}-Z_t|,$$
by Cauchy and Schwarz for $u$. Also $I_i\subset[t,t+4\lambda]\subset B$, so by monotonicity $Y'_t:=Y([t,t+4\lambda])\ge\frac{\sqrt3}2Y_i\ge2^{j-1}$. For $k\ge0$ let
$$\xi^{k,j}_t=\mathbf 1\{O_t\in(2^{k-1}\sqrt\lambda,2^k\sqrt\lambda]\}\,\mathbf 1\{Y'_t\ge2^{j-1}\}\,\mathbf 1\{[t,t+4\lambda]\subset B\},$$
with the first factor read as $\mathbf 1\{O_t\le\sqrt\lambda\}$ for $k=0$. It depends on the increments of $Z$ on $[t,t+4\lambda]$ only. Its probability is at most $p_{k,j}=\min(Ce^{-c2^k},C_m2^{-(j-1)m})$, since $O_t$ has exponential tails at scale $\sqrt\lambda$ (as in Lemma 3(a)). If $\xi^{k,j}_t=1$ then $|X_t|\le(2^k+2)\sqrt\lambda\le3\cdot2^k\sqrt\lambda=:A_k$. Every $t\in c_{i-2}$ has $\xi^{k,j}_t=1$ for exactly one $k$. The cells $c_{i-2}$ are disjoint for different $i$. So
$$\lambda|\mathcal C_j|\le\sum_k\int_B\mathbf 1\{|X_t|\le A_k\}\xi^{k,j}_tdt .$$
By (Q3) with $w'=4\lambda$, for the $k$ with $A_k\le1$,
$$|\mathcal C_j|\le CQ\lambda^{-1/2}\sum_k2^kp_{k,j}+C\lambda^{-1/3}\ell\sum_kR_{k,j}2^{-2k/3}\le CQ\lambda^{-1/2}P_j+C\lambda^{-1/3}\ell R'_j,$$
with $\ell=(1+\log\frac1\lambda)^4$, $P_j=C_m2^{-jm/2}$ (use $\min(x,y)\le\sqrt{xy}$), and $R'_j=\sum_kR_{k,j}2^{-2k/3}$, which has all moments bounded. The $k$ with $A_k>1$ need $O_t>\frac16$. The time with this property has all moments of order $e^{-c/\sqrt\lambda}$, so these $k$ add a negligible amount.
The cells in $\mathcal C_j$ carry tube time at most $2^{j+1}a\sqrt{3\lambda}$ each. Sum over $j_0\le j\le j_{\max}$, $2^{j_{\max}}\le2\sqrt{3\lambda}/a$:
$$\sum_j|\mathcal C_j|2^{j+1}a\sqrt{3\lambda}\le CQa\sum_{j\ge j_0}2^jP_j+Ca\lambda^{1/6}\ell\sum_{j\le j_{\max}}2^jR'_j\le\frac{CQa}{Q_0}+C\lambda^{2/3}\ell\,R''_B,$$
with $m=4$ in $P_j$, and $R''_B=\max_{j\le j_{\max}}R'_j$, whose moments are at most $C\log\frac1\lambda$ times those of one $R'_j$.
This holds for all $u$ with energy at most one on $B$ and all $S$ at once, since (Q3) does.

*Sum over blocks.* The $Q_B$ and $R''_B$ belong to disjoint blocks of a deterministic division. Before conditioning on $N(T)=n$ they are independent. By Chebyshev's inequality $\sum_BQ_B\le CT$ and $\sum_BR''_B\le CT\log\frac1\lambda$ with probability tending to one. Conditioning on $N(T)=n$ costs a constant factor [Q, as in the proof of (J)]. Apply all this to the good blocks of (Q1), with $u$ the fit and $S$ its knots. The total is at most
$$CQ_0a\sqrt\lambda N_\lambda+CTa/Q_0+CT\lambda^{2/3}(\log\tfrac1\lambda)^5+CT\lambda .$$
The last two terms are $o(Ta)$ by assumption. Choose $Q_0$ with $C/Q_0\le\epsilon$. $\square$

*What Lemma T does not use.* It does not use that $u$ is a fit or that $S$ is the set of knots. It holds for all curves of energy at most one and all sets of zeros. So the selection by the data does no harm.

### 2.4 End of the proof

Take a minimizer with $m_G^-$ occupied bins and merge adjacent bins of equal height. It is still a minimizer. Let it have $N$ bins and knots in $N_\lambda$ cells of length $\lambda$. Then $m_G^-\ge N-1\ge N_\lambda-1$, where $0$ and $1$ are not counted as knots. Suppose $N\le\eta'J$ and $N_\lambda\le\eta T\lambda^{-1/2}$. Start from the tube time $2c_1Ta$ of (Q1). Remove
1. the times within $\lambda$ of a knot: at most $CQ_0\eta Ta+\epsilon Ta$, by Lemma T;
2. the times within $W$ cells of the middle of a bin: measure at most $CNw\le C\eta'Jw\le C\eta'C_*^{1/2}Ta$, since $Jw\asymp C_*Tb^{1/2}\asymp C_*^{1/2}Ta$;
3. the times within $2w$ of an end of a block: measure at most $CTw=o(Ta)$;
4. in case (ii), the times in bins of bad height: at most $\epsilon Ta$, by 2.2.

With $\epsilon=c_1/8$, then $Q_0$, then $\eta$ and $\eta'$ small (after $C_*$), at least $c_1Ta$ remains. Let $t$ remain, and say it lies in the left half of its bin. Its bin has at least $2d$ cells, since $t$ is $d$ cells from the left end and in the left half. The window of $W$ cells to the right of $t$ lies in the left half, at least $d$ cells from both ends. Each of its sites $i$ has $i\ge d$ and $q-i\ge q/2\ge d$, so the strip is at least $\theta d^2\ge h$. The energy on the window is at most one, since the window lies in a good block. So the window is active in the sense of (Q4), and its height is not bad (case (ii)) or need not be (case (iii)). Right halves are the same, with right windows.
**Usable times.** Whether a block is good depends on the future of $t$. So call $t$ *usable* for a chain if $|X_t|\le a$, $t$ is at least $d$ cells from the ends of its bin, its window of $W$ cells lies in the same half, the energy on the window is at most one, and in case (ii) the height is not bad. Blocks do not occur in this definition. The remaining times are usable, so the usable times have measure at least $c_1Ta$. For a fixed chain of knots and counts, the knots, the heights and $u$ are fixed, and $|X_t|\le a$ is known at $t$. So whether $t$ is usable is known from the past. By D3 and (Q6) the expected number of chains with $N$ bins that survive and are realized by a minimizer with these properties is at most
$$\exp\Bigl(-c_3C_*^{-1/2}J+CN(1+\log C_*)+CN\log\frac{CKJ}N\Bigr),$$
since $c_2Tw^{-1/2}\ge c_3C_*^{-1/2}J$ and $J_w\le J$. The factors for the first bin, for conditioning on $N(T)=n$ and for the sum over $N$ are $e^{C\log n}$. They change nothing, since $J\ge n^{4/9}$.
For $N\le\eta'J$ the last two terms are at most $C\eta'J(1+\log C_*+\log\frac{CK}{\eta'})$. $K$ is bounded with probability tending to one. So for $\eta'$ small, after $C_*$, the sum over $N\le\eta'J$ tends to $0$.
So with probability tending to one there is no minimizer with $N\le\eta'J$ and $N_\lambda\le\eta T\lambda^{-1/2}$. This is (b). Since $N\ge N_\lambda$ and $T\lambda^{-1/2}\le C_*^{-1/2}J$, it gives $m_G^-\ge\min(\eta,\eta')T\lambda^{-1/2}-1$. Insert $\lambda$ from 2.2. $\square$

**Order of the constants.** $f$ gives $c_1,c_2,p_0$. Then the bound for $K$, which holds with probability close to one and depends on none of $A,h,W$. Then $C_*$ (for $\nu W$, $\mu$, $hW$ and $d\ge9W$), then $\epsilon=c_1/8$, then $A$ and $K_h$ (case (ii)), then $Q_0$, then $\eta',\eta$. Nothing chosen later is used to choose something earlier.

### 2.5 Attempts to break the proof

* *All minimizers at once.* Lemma T and D4 hold for all curves and all knot sets. D3 and (Q6) are used inside a union over chains. Ties between minimizers do not matter: the union bounds the probability that any minimizer has few bins.
* *The height depends on the path.* For a fixed chain the height of every bin is fixed, so whether a height is bad is fixed. The dependence between the bin count and the future of the path is the one in step 3 of tolerance.md, section 5, and is the same as in D1 [Q].
* *One long bin.* Long bins only help: their windows far from the ends have strips above $h$, and D4 does not care about bin lengths. Lemma D4(2) handles bins whose height is far from $f$.
* *Short bins.* A bin with fewer than $2d$ cells has no usable time. All its tube time is within $\lambda$ of a knot, and Lemma T counts it.
* *Small heights.* In (ii) near $G=n^{4/3}$, $v$ can be below $h/4$. D2 then needs $h/v\le\mu$, which holds since $v^2W/\nu\ge c\nu W\ge1$ (proof of D3).
* *Windows across block ends* are removed in item 3. *Windows across the middle* in item 2.
* *Weakest point.* The claim in (Q3) that the upper bound needs only $\Pr(\xi_t=1)\le p$, and the moments of $R''_B$ uniformly over the $O(\log\frac1\lambda)$ levels $j$. Both are routine, but a referee should check them against the proof of Lemma 2 of tolerance.md.

## 3. What is missing for the order $J$

### 3.1 The sharpened lemma

For a time $t$ in a bin of $t$-length $\ell$ let $\delta(t)$ be its distance to the nearer end. Up to constants the strip at the window of $t$ is
$$h(t)=c_f\,T\delta(t)\ell,$$
since $\theta i(q-i)\ge\theta iq/2$ and $i,q$ are $\delta,\ell$ times $G/(Tf)$. In (ii) and (iii) let $h_D$ be the strip $h$ of 2.2 and $D=h_D/(c_fT)\asymp\lambda^2$. So $h(t)\ge h_D$ iff $\delta(t)\ell\ge D$.

**Lemma M [open].** *With probability tending to one, for every minimizer, the times $t$ in the good blocks with $|X_t|\le a$, $9w\le\delta(t)$, $\delta(t)\ell<D$, in a bin whose height is bad for $(\min(h(t),\frac14),W)$, make up at most half of the tube time $|\{t:|X_t|\le a\}|$ in the good blocks.*

**Proposition M [P].** Lemma M implies $m_G^-\ge cJ$ for $n^{8/9}\le G\le n^2$.
*Proof.* As in 2.4, with Lemma T at $\lambda=9w$ in place of 2.2. Its assumptions hold, since $(9w)^{2/3}/a\asymp w^{1/6}\to0$. It removes the times within $9w$ of knots at cost $CQ_0a\sqrt wN+\epsilon Ta$. Here $a\sqrt wN=wN\le\eta wJ\le C\eta C_*^{1/2}Ta$, which is small for $\eta$ small after $C_*$ and $Q_0$. A remaining time $t$ has a window whose strip is at least $h'(t)=\min(h(t),\frac14)\ge c\theta W^2$. D2 and D3 hold with $(h',W)$: $h'\le\frac14$, $\mu(h')\ge\mu(c\theta W^2)\ge cC_*^{5/2}s\ge1$, $h'W\ge c\theta W^3=cC_*^3n^{2/5}G^{-1/5}\ge C$. Badness is monotone: if $h'\ge h$ then bad for $h'$ implies bad for $h$, since the range of $r$ and the tolerance $32/(rhW)$ both shrink. So the times with $\delta\ell\ge D$ in bins bad for $h'(t)$ are in bins bad for $h_D$, and 2.2 (case (ii)) or the remark on case (iii) controls them. The times with $\delta\ell<D$ are controlled by Lemma M: after they are removed at least $c_1Ta$ is left in the good blocks. Take the other removals below $\frac{c_1}2Ta$ in total. Then the usable time is at least $\frac{c_1}2Ta$. The rest of 2.4 is unchanged, with $N\le\eta J$. $\square$

Lemma M follows from the missing lemma of grid-general.md 5.2, stated for the good blocks, since $h'(t)\ge c\theta W^2$ and badness is monotone. It asks less: only bins shorter than $D/(9w)$, which is of order $\kappa^2b$ with constants that depend on $C_*$ and $K_h$, only times near their ends, and only the badness for the strip that the window really has.

### 3.2 Why window positions cannot avoid it [H, N]

In a minimizer with about $J$ bins, almost all tube time is close to knots. Heuristically the knots are a thinning of the zero set of $X$ at scale $b$: every zero of $X$ is within distance $O(b)$ of a knot, except in long gaps, where $X$ is an excursion and spends only time $O(w)$ in the tube. The tube time is $a$ times the local time of $X$ at $0$, and this local time lives within $O(b)$ of the knots. **So the windows far from knots, which section 2 uses, carry a vanishing share of the tube time in a minimizer of the true order.** The simulation in section 5 agrees: within $q_b$ cells of a bin end lies 80 to 84 percent of the tube time, within $4q_b$ cells 97 to 99 percent ($\gamma=\frac43$, $n\le16384$).
Theorem F works because a minimizer with $N\ll T\lambda^{-1/2}$ bins cannot have its knots near most zeros of $X$: by Theorem F(b) it would need knots in $\eta T\lambda^{-1/2}$ cells of length $\lambda$. So the order $J$ needs control of windows at distance $O(q_b)$ from a knot, where the strip is the base strip $\theta(Cq_b)^2$. This is the original obstacle, now localized to bins shorter than $\kappa^2b$.

### 3.3 The arithmetic near the ends [H]

A height $k/q$ whose reduced denominator is at most $4/(\theta q^2)$ allows no profitable split at all, since $vi-U_i$ is a multiple of the inverse denominator and must lie in $(0,\theta i(q-i))$. Writing $y=q/q_b$ and $\Lambda=\theta q_b^3=n^{2/5}G^{-1/5}$, the share of heights near $\nu$ with this property is about $1/(\Lambda y^3)$. For $y\asymp1$ this is a negative power of $n$. Three things block a proof along these lines.
* *Paying in the chain count.* If a bad height costs a factor $1/(\Lambda y^3)$ in the transition weight, one gains about $\log\Lambda$ per bad bin. But a bin of length $y$ has only about $y^{1/2}$ windows. For bins of length up to $\kappa^2b$ the number of lost windows is not paid by this gain, uniformly.
* *Consecutive heights are correlated.* Adjacent heights differ by at most $\theta(q+q')$ counts per cell, which is of the size of the bad neighbourhoods at denominators $r\asymp1/h$. So a run of bins near one fraction with a small denominator is cheap, and its $t$-length can be of order one at bounded energy.
* *Selection.* The minimizer prefers heights without profitable sites, and the effect is visible but mild in the simulation (dead share against null share in section 5).

Because of the correlation even the extension to $G\le n^{8/9}(\log n)^c$ with the order $J$ is not proved. Theorem F gives there $cJ(\log n)^{-3c/40}$.

## 4. The constant for $T\ll G\ll n^{3/4}$

grid-general.md 5.5 reduces the existence of $c_*$ to (1) convergence of energies and (2) differentiability at $0$ of a concave function $e(\beta)$. Here is how this compares with the price law (Theorem P of limit-constants.md). All of it is **[H]** unless marked.

*Units.* Work in the free problem of limit-constants.md, with mesh $\delta=T/G$ in $t$ and a price $\beta$ per knot. The count per unit length is $\delta^{-1/5}$ (since $J/T=(G/T)^{1/5}$). The knots that matter for the count sit in clusters, at scale $b=\delta^{2/5}$, and a knot there changes the cost by about $b^3=\delta^{6/5}$. The excess energy from clusters is therefore of order $\delta^{6/5}\cdot\delta^{-1/5}=\delta$. This is of lower order than the excess $c_H\delta^{1/2}$ of Theorem H, which comes from isolated kinks. **So the count is governed by a lower-order term of the energy, invisible in Theorem H.**

*Correction.* By [ratio-one.md](ratio-one.md), Theorem 4, $\Phi(0)$ below is infinite. Only $\Phi(x)-\Phi(0)$ can have a meaning.

*The crossover function.* With mesh $\delta$ and price $\beta$ the cluster part of the excess should have the form
$$E_{\rm cl}(\delta,\beta)\approx\delta\,\Phi(\beta\delta^{-6/5}).$$
The exponents are forced. For $\beta\gg\delta^{6/5}$ the mesh is negligible and the price law must appear, $\delta\Phi(x)\approx c_P\beta^{5/6}$, so $\Phi(x)\sim c_Px^{5/6}$ as $x\to\infty$. At $\beta=0$ the count is $\partial_\beta E_{\rm cl}=\delta^{-1/5}\Phi'(0)$. **So the mesh law and the price law are the two ends of one concave function $\Phi$:** $c_*$ is $\Phi'(0)$ up to normalization, and $c_P$ is the coefficient of $\Phi$ at infinity. Neither determines the other.

*Why Theorem P does not carry over.* In Theorem P the energy $P(s)$ is concave in $s$ and $P(s)-C\sim c_Ps^{5/6}$. A concave function with regularly varying increments has regularly varying derivatives [P, elementary]: $(P(s(1\pm h))-P(s))/(\pm sh)$ squeezes $P'(s\pm)$, and letting $s\to0$ and then $h\to0$ gives $P'(s)\sim\frac56c_Ps^{-1/6}$. The derivative is taken along the scaling direction. Here the count is $\partial_\beta$ at $\beta=0$ for fixed $\delta$. In the scaled variable $x=\beta\delta^{-6/5}$ this is the derivative of $\Phi$ at the fixed point $x=0$, across the scaling. Concavity gives [P, given item (1) of 5.5]
$$\Phi'(0+)\le\liminf\frac{m_G^-}{J'}\le\limsup\frac{m_G^+}{J'}\le\Phi'(0-),\qquad J'=J\int(f'^2/f)^{4/15},$$
with the normalization of $\Phi$ chosen accordingly. (For concave $E_\delta\to\Phi$ pointwise, $(E_\delta(x)-E_\delta(0))/x\le\partial^+E_\delta(0)\le\partial^-E_\delta(0)\le(E_\delta(0)-E_\delta(-x))/x$.) The limit exists iff $\Phi$ is differentiable at $0$, which is item (2) of 5.5. Scaling does not help, since the limit problem (Poisson points in the plane of local time and height, and a stable subordinator of index $\frac12$) has no free scale: scaling $\ell\to c\ell$, $z\to c'z$ keeps the intensity iff $cc'=1$, and keeps the cost iff $c'=c^4$, so $c=1$.

*A comparison that could be made exact.* If $\Phi$ were known to be differentiable at $0$, the mesh would act like an effective price $s_{\rm eff}=(5c_P/(6\Phi'(0)))^6\delta^{6/5}$: the counts at mesh $\delta$ and at price $s_{\rm eff}$ agree to first order. This is a restatement, not a proof.

*Numbers [N].* The lattice ratio $\psi(u^3)/u^{4/5}$ is $0.937$, $0.948$, $0.949$ at $u=0.03$, $0.011$, $0.005$, so $c_*\approx0.95$ (section 5). The grid minimizers give $m_G^-/J$ near $0.93$ for $n^{0.89}\le G\le n^{1.56}$, against $1.0157\,c_*\approx0.965$. The gap of a few percent may be a finite size effect or a sign that the arithmetic changes the constant above $n^{3/4}$. The data cannot tell.

## 5. Simulations

Scripts in `oracle/sim/finegrid/`. `finegrid.cpp`: exact minimizer on the grid for $f=\frac12+x$, by a dynamic program over the gaps between occupied cells, with divide and conquer (the kernel $N^2/(j-i)$ is convex in the gap, so the argmin is monotone). Ties go to fewer occupied bins, and adjacent equal heights are merged. So the reported count is that of one minimizer, close to but not certified equal to $m_G^-$. Bins may hold at most $c\,n^{2/3}+20$ observations ($c=2.5$ in `survey_raw.txt`, $4$ in `survey2_raw.txt`). `lattice.cpp`: the lattice problem of grid-law.md, Theorem 0. `nearknot.cpp`: the share of tube time near bin ends. `summarize.py` and `mdtable.py` make the tables. `survey.sh`, `survey2.sh` and `checkT.sh` are the runs, one core each. Compile with `g++ -O2 -march=native -o finegrid finegrid.cpp`, and the same for the others.

**Checks.** The divide and conquer step agrees with the $O(G^2)$ dynamic program in cost (15 digits) and count in 9 samples ($n=100$, $G=200,1000,3000$). No sample had a profitable split ("viol" column, always $0$). The cap on observations per bin was hit in some samples with $c=2.5$. Raising it to $8$ in 20 samples at $n=1024$, $G=2210$ changed the mean of $m/J$ by $5\cdot10^{-6}$. The lattice program reproduces the table of grid-law.md at $u=0.0625$ ($0.914$, $0.921$ against $0.919$).

**$m/J$ along $G=n^\gamma$** (mean, standard error). "dead": share of tube cells (width $\sqrt{vW}$, $W=2q_b$) whose window has no arithmetically possible profitable site. "null": the same with the height multiplied by a random $1+U/T$.

Entries: $m/J$ (standard error), number of samples; dead share / null share. $G=n^\gamma$ rounded. Rows $n\le4096$ from `survey_raw.txt` (cap $2.5$), $n=16384$ from `survey2_raw.txt` (cap $4$). Two runs were stopped early for time ($n=4096$, $\gamma=1.778$ and $n=16384$, $\gamma=1.556$).

| $n$ | $\gamma=0.889$ | $\gamma=1.111$ | $\gamma=1.333$ | $\gamma=1.556$ | $\gamma=1.778$ |
|---|---|---|---|---|---|
| 256 | 0.934 (0.011), 200; 0.40 / 0.29 | 0.931 (0.014), 200; 0.37 / 0.29 | 0.959 (0.014), 200; 0.34 / 0.29 | 0.941 (0.017), 200; 0.33 / 0.28 | 0.872 (0.016), 200; 0.31 / 0.28 |
| 1024 | 0.936 (0.017), 80; 0.31 / 0.22 | 0.978 (0.019), 80; 0.31 / 0.24 | 0.903 (0.022), 80; 0.30 / 0.24 | 0.924 (0.022), 80; 0.28 / 0.23 | 0.822 (0.023), 80; 0.27 / 0.24 |
| 4096 | 0.939 (0.022), 30; 0.24 / 0.19 | 0.947 (0.027), 30; 0.24 / 0.20 | 0.957 (0.031), 30; 0.26 / 0.21 | 0.876 (0.029), 30; 0.26 / 0.22 | 0.920 (0.060), 5; 0.26 / 0.24 |
| 16384 | 0.902 (0.019), 25; 0.19 / 0.14 | 0.899 (0.023), 25; 0.21 / 0.16 | 0.879 (0.033), 25; 0.24 / 0.19 | 1.099 (0.042), 2; 0.27 / 0.23 | - |

*Reading [N].* $m/J$ shows no clear trend in $n$ at any $\gamma\le1.556$. Each slope in $\log n$ is within two standard errors of $0$. It lies between $0.88$ and $0.98$ (the two samples at $n=16384$, $\gamma=1.556$ aside), and is lower near $G=n^2$, where the crossover to the free count is expected. Compare $\gamma=\frac43$ with $\gamma=0.889$, where the order $J$ is proved (Theorem D1), at the same $n$. The ratios are $1.03,0.96,1.02,0.97$ for $n=256,\dots,16384$, each with standard error $0.02$ to $0.04$. If the truth at $\gamma=\frac43$ were of order $J\kappa^{-1/2}=Jn^{-1/30}$, the ratio would fall by the factor $64^{-1/30}=0.87$ over this range. Observed: $0.95\pm0.05$. This is only one of several possible comparisons. The referee fitted $J\kappa^{-x/2}$ with a constant for each $\gamma$, where $x=0$ is the order $J$ and $x=1$ the full loss. All data give $x=0.18\pm0.19$. Without the two samples at $n=16384$, $\gamma=1.556$ they give $x=0.50\pm0.20$. **So the data cannot tell the order $J$ from the loss $\kappa^{-1/2}$**, and cannot detect a logarithm. The dead share is above the null share by $0.03$ to $0.1$: the minimizer prefers heights with fewer possible profitable sites, mildly. Both shares fall slowly with $n$.

**Tube time near bin ends** (`nearknot`, $W=q_b$): share of tube cells within $\kappa q_b$ cells of a bin end.

$\gamma=\frac43$, $W=q_b$. Columns: $m/J$, then the share for $\kappa=1,2,4,8,16$.

| $n$, $G$, samples | $m/J$ | $1$ | $2$ | $4$ | $8$ | $16$ |
|---|---|---|---|---|---|---|
| 1024, 10297, 40 | 0.912 | 0.844 | 0.951 | 0.989 | 0.997 | 1.000 |
| 4096, 65355, 15 | 0.935 | 0.825 | 0.937 | 0.984 | 0.998 | 1.000 |
| 16384, 411048, 6 | 0.902 | 0.800 | 0.913 | 0.969 | 0.990 | 0.998 |

So in actual minimizers almost all tube time is within a few $q_b$ of a bin end. The share within $q_b$ is 80 to 84 percent, that within $4q_b$ is 97 to 99. The share at fixed $\kappa$ falls slowly with $n$, for reasons not explained here (the last row has only 6 samples). The large shares are what section 3.2 predicts, and they are consistent with the chain argument: windows far from knots in bins of good height succeed with probability $p_0$, so a minimizer can have few of them.

**Lattice ratio** $\psi(u^3)/u^{4/5}$, $N=10^6$ sites, 3 runs each:

| $u$ | $0.03$ | $0.011$ | $0.005$ |
|---|---|---|---|
| runs | 0.939, 0.938, 0.935 | 0.950, 0.943, 0.951 | 0.938, 0.949, 0.962 |
| mean | 0.937 | 0.948 | 0.949 |

grid-law.md has $0.935$ at $u=0.031$ and $0.953$ at $u=0.011$. Longest bin $785<L_{\max}=1210$ at $u=0.005$. The spread of the runs at $u=0.005$ gives a standard error of $0.007$, so it is not clear that the increase has stopped: **$c_*\approx0.95$, possibly up to $0.97$** [N]. The prediction for $f=\frac12+x$ is then $m_G^-/J\to0.96$ to $0.99$ for $T\ll G\ll n^{3/4}$. In the open range the grid minimizers give about $0.93$ on average, a few percent lower, with no clear trend in $n$.

## 6. What to check first, and what is open

*Check first.* (1) Lemma T: the shift from the cell of a zero to the cell two steps before it, the local factor $\mathbf 1\{Y'_t\ge2^{j-1}\}$ in (Q3), and the dyadic sum with the trivial bound $Y\le\sqrt{3\lambda}/a$. (2) Lemma D4 at the strip $h=K_hn^{1/3}G^{-1/2}$ with the short window $W=C_*q_b$: the term $CA\nu/(Th^2)=CA/K_h^2$. (3) That D3 needs nothing about the position of the window except the strip.

*Open.* The constant for $T\ll G\ll n^{3/4}$: existence of $c_*$, item (1) and (2) of grid-general.md 5.5. Whether $m_G^-/J$ has the same limit $c_*\int(f'^2/f)^{4/15}$ also for $n^{3/4}\ll G\ll n^2$, as the simulations allow, is open even heuristically, since there the arithmetic of the heights enters.
