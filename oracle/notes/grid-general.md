# Grids: the risk, the count for general densities, and finer grids

$X_1,\dots,X_n$ iid with density $f\in H^1[0,1]$. $H$ runs over histograms with empirical bin masses and knots in $\{i/G\}$. $L=\int(H-f)^2$. $m_G^-\le m_G^+$ are the extreme numbers of occupied bins among exact minimizers. $T=n^{1/3}$. $g=f'$. A *cell* is a grid cell, a *site* is a grid point.

**Status.** New. Sections 2 and 3 (Theorems A and B, Corollary A'') are verified in Lean, `oracle/lean/GridGeneral`: `grid_critical_risk`, `grid_pilot_risk`, `grid_critical_count`. Theorems D1 and D3 in section 5 were read by a referee, who repaired details in both. The repaired steps 1 to 4 of 5.3 and the quotation of the blocks at the start of 5.1 had one further partial reading. The rest of section 5 is open or heuristic, as marked. **Update:** For the least count the order is now proved in Lean on every grid, for every positive nonuniform density in $H^1[0,1]$ ([`grid_count_full`](../lean/GridH1/FullCount.lean), by another route: [count-upper-gap.md](count-upper-gap.md)). No human has read any of it. The Lean blocks in section 6 elaborate, with `sorry`. Marks: **[P]** proved here, **[Q]** quoted, **[H]** heuristic.
Quoted notes: [sharp-risk-lean.md](sharp-risk-lean.md) (all of it is now verified in Lean, `SharpRisk`), [grid-law.md](grid-law.md) and [tolerance.md](tolerance.md) (refereed).

## 1. Results

**The grid constant.** With $M(a,b,\delta,m)$, $A(m,\delta)=M(1,1,\delta,m)$ and $C$ from sharp-risk-lean.md put
$$c(a,b,\delta)=\inf_{m\ge1}\frac{M(a,b,\delta,m)}{m\delta},\qquad C(\delta)=c(1,1,\delta).$$

**Theorem A (critical grids) [P].** If $G/T\to\lambda\in(0,\infty)$ then
$$n^{2/3}\,\mathbb E\min_HL\ \longrightarrow\ R(\lambda)=\int_0^1c\bigl(|f'|,f,\tfrac1\lambda\bigr)dx=\int_{\{ff'\ne0\}}(f|f'|)^{2/3}\,C\Bigl(\lambda^{-1}\bigl(f'^2/f\bigr)^{1/3}\Bigr)dx .$$
For every density $f\in H^1[0,1]$. $G$ need not be divisible by anything.

**Theorem A' (fine grids).** If $G/T\to\infty$ then $n^{2/3}\mathbb E\min_HL\to C\int(f|f'|)^{2/3}$. *Proof by the main session, in Lean (`SharpRisk/GridStep`, `GridRisk`):* take the optimal mesh partition of each block for fixed $T,k$, round every node down to the grid, and compare step by step. The bias changes by at most $(n/G)\cdot{\rm length}\cdot\int g^2$ and the rounded masses have variance at most $nS/G$, so the total error is $o(n^{1/3})$.

**Corollary A'' (pilots) [P].** Let $q$ be a pilot with $n^{2/3}\mathbb E\|q-f\|^2\to0$ and let $H_q$ minimize $\int(H-q)^2$ on the grid, up to $\tau_n=o(n^{-2/3})$. Then $n^{2/3}\mathbb E\|H_q-f\|^2$ has the same limit, in both cases. **So for any $\omega_n\to\infty$ there is a histogram computed from the data with at most $\omega_nn^{1/3}$ bins and the sharp oracle risk.** The free oracle has order $n^{2/3}$ bins.

**Theorem B (count on critical grids) [P].** There is a function $\psi:(0,\infty)\to(0,1]$, defined without $f$, such that for every density $f\in H^1[0,1]$ with $|\{f=0\}|=0$ and $G/T\to\lambda$
$$\mathbb E\Bigl|\frac{m_G^\pm}T-\Psi(\lambda)\Bigr|\to0,\qquad\Psi(\lambda)=\lambda\int_{\{f'\neq0\}}\psi\Bigl(\frac{f'^2}{\lambda^3f}\Bigr)dx.$$
In general $\Psi(\lambda)\le\liminf\mathbb Em_G^-/T\le\limsup\mathbb Em_G^+/T\le\Psi(\lambda)+\lambda|\{f=0\}|$. The result is in grid-law.md. **The proof here is new and much shorter:** fixed $n$, one site at a time, no Poisson model, no blocks, no Egorov, no ergodic theorem.

**Theorem D1 (grids finer than $n^{3/4}$, $f=\frac12+x$, or any linear $f$ with $\inf f>0$ and nonzero slope) [P, using quoted lemmas].** *Checked by a second reader, not formalized, no human has read it.* For each $C_0$ there is $c>0$ with, with probability tending to one,

| range | lower bound for $m_G^-$ |
|---|---|
| $n^{3/4}\le G\le C_0n^{8/9}$ | $c\,n^{4/15}G^{1/5}$ |
| $n^{8/9}\le G\le n^{4/3}$ | $c\,n^{1/3}G^{1/8}/\log(2+Gn^{-8/9})$ |
| $n^{4/3}\le G\le n^2$ | $c\,n^{1/6}G^{1/4}/\log(2+n^2/G)$ |

The upper bound $m_G^-\le Cn^{4/15}G^{1/5}$ is known up to $n^2$ [Q, tolerance.md, see the start of 5.1 for general linear $f$]. **So the order of $m_G^-$ is now known up to $n^{8/9}$, and again at $G\asymp n^2$ (where it is $n^{2/3}$).** In between the bounds differ by at most $n^{1/30}$ and a logarithm (at $G=n^{4/3}$). The old lower bound was $n^{5/12}/\log$ throughout.

**Theorem D3 (zeros) [P, by the proof of Proposition 4 of grid-law.md].** *Checked by a second reader, no human has read it. The upper bound for $\alpha<2$ is verified in Lean, in mean (`grid_upper_zero`, `grid_upper_power` in `GridH1/ZeroOrder.lean`). The lower bound is verified for every nonuniform $f\in H^1[0,1]$, with no condition on the zeros (`grid_lower_mean` in `GridH1/SpotOrder.lean`). The upper bound for $\alpha\ge2$ is not in Lean.* Let $f\in H^1$ be positive except at finitely many points $z$, and near each let $c|x-z|^\alpha\le f\le C|x-z|^\alpha$, $|f'|\le C|x-z|^{\alpha-1}$ with $\frac12<\alpha<2$. Then $m_G^\pm\asymp n^{4/15}G^{1/5}$ with probability tending to one, uniformly for $T\le G\le C_0n^{3/4}$ (for $G/T$ bounded the order is $T$).
For $\alpha\ge2$ the same holds for $T\le G\le n^{\gamma_\alpha-\epsilon}$, for every $\epsilon>0$ (the case $\alpha<2$ is in Lean for $T\le G\le n^{3/4}$, [`grid_count_order_zero`](../lean/GridH1/SpotOrder.lean); a hand calculation, not written out, suggests that $\gamma_\alpha$ can be raised to $\frac{4\alpha+10}{7\alpha+10}$), where
$$\gamma_\alpha=\frac{49+16\alpha}{42+33\alpha}\in\bigl(\tfrac{16}{33},\tfrac34\bigr],\qquad\gamma_2=\tfrac34,\qquad\text{is the solution of }\ 1-\bigl(\tfrac43-\gamma\bigr)\frac{3(1+\alpha)}{1+4\alpha}=\frac4{15}+\frac\gamma5 .$$
The power may differ from zero to zero. Then $G$ has to satisfy the condition for each of them.

**What is still open** is in sections 5.2, 5.4 and 5.5: the constant for $T\ll G\ll n^{3/4}$, reduced to two; a sharp condition on the zeros.

**Lean advice in one paragraph.** Theorem A costs little: the only real work is to restate `block_limit` and `average_limit` for a general cell width. Theorem B is a medium project and needs no chaining. The order $n^{4/15}G^{1/5}$ for *Lipschitz* $f$ is mostly a change of constants in `GridCounts`. **For $f\in H^1$ only, one new hard lemma is needed** (section 4.4).

## 2. Goal A: the risk on critical grids

### 2.1 The formula

**Lemma A1 [P].** *(a)* $m\mapsto M(a,b,\delta,m)$ is subadditive. So $M(a,b,\delta,m)/(m\delta)\to c(a,b,\delta)$, and $0\le M(a,b,\delta,m)/(m\delta)\le a^2\delta^2/12+b/\delta$.
*(b)* For $a,b>0$: $c(a,b,\delta)=(ab)^{2/3}C(\delta(a^2/b)^{1/3})$.
*(c)* $c(0,b,\delta)=0$ and $c(a,0,\delta)=a^2\delta^2/12$.
*(d)* $\frac{\delta^2}{12}\le C(\delta)\le\frac{\delta^2}{12}+\frac1\delta$. $C(q\delta)\ge C(\delta)$ for integers $q\ge1$, and $r^{-1}C(\delta)\le C(r\delta)\le r^2C(\delta)$ for $r\ge1$. $C(\delta)\to C=\inf_\delta C(\delta)$ as $\delta\to0$.

*Proof.* (a) Concatenate optimal partitions of the first $m$ and the next $m'$ cells. The two pieces use independent variables with the right laws. Fekete's lemma gives the limit. For the bound use $m$ single cells.
(b) Lemma 2(b) of sharp-risk-lean.md: $M(a,b,\delta,m)=bA(m,\delta/\ell)$ with $\ell=(b/a^2)^{1/3}$, and $b/\ell=(ab)^{2/3}$.
(c) If $a=0$ use one bin of $m$ cells, with cost $b$ in mean, and let $m\to\infty$. If $b=0$ single cells are optimal, since $\sum k_i^3\ge\sum k_i$.
(d) A partition into bins of $k_i$ cells has bias at least $m\delta^3/12$. If all knots are multiples of $q$ the problem with cells of width $q\delta$ appears, with fewer partitions to choose from. The cost of a bin is $\delta^3k^3/12+S^2/k$. For $r\ge1$ it grows by a factor between $1$ and $r^3$ when $\delta$ is replaced by $r\delta$, and $m\delta$ grows by $r$. For the limit let $\delta_0$ nearly attain the infimum. For small $\delta$ put $q=\lfloor\delta_0/\delta\rfloor$. Then $C(\delta)\le C(q\delta)$ and $C(q\delta)\le(\delta_0/q\delta)C(\delta_0)$. $\square$

*Check of the formula in the task.* It is right where $ff'\ne0$. On $\{f'=0,f>0\}$ the integrand is $0$ by (c), which is also the limit of the formula as $a\to0$ for fixed $b$, because $C(\cdot)$ is bounded near $0$ and $(ab)^{2/3}\to0$. At a zero of $f$ inside $(0,1)$ where $f$ is differentiable, $f'=0$, because $f\ge0$. So $\{f=0,f'\neq0\}$ is a null set. **The value in (c) for $b=0$ never matters.** The version $\int c(|f'|,f,1/\lambda)$ needs no convention and is the better one for Lean.
By (d), $\frac1{12\lambda^2}\int f'^2\le R(\lambda)\le\frac1{12\lambda^2}\int f'^2+\lambda$, and $R(\lambda)\to C\int(f|f'|)^{2/3}$ as $\lambda\to\infty$ by dominated convergence, so Theorems A and A' fit together.

### 2.2 The limit on blocks for a general cell width

For a width $D$ and $z\ge0$ let ${\rm cell}(z,D)$ be the cost matrix $c_{ij}=n\,{\rm binLoss}(z+iD,z+jD)$ (`cellCost f X z D`). Fix $m\ge1$. $Q_J=[JmD,(J+1)mD)$ for $J<N$, $N=\lfloor1/(mD)\rfloor$. $V_J={\rm opt}({\rm cell}(JmD,D),m)$.

**Lemma A2 [P, same proof as Lemmas 12 and 13 of sharp-risk-lean.md].** Let $D=D_n>0$ and $nD_n^3\to\delta^3$, $\delta>0$.
*(a)* For almost every $x$, with $J=\lfloor x/(mD)\rfloor$: $\mathbb EV_J\to M(|g(x)|,f(x),\delta,m)$.
*(b)* $n^{-1/3}\sum_{J<N}\mathbb EV_J\to\int_0^1\frac{M(|g|,f,\delta,m)}{m\delta}dx$.

*Proof.* (a) Let $f$ be differentiable at $x\in(0,1)$, and $J$ as stated. For large $n$ the block lies in $[0,1]$ and contains $x$. By differentiability $n\,{\rm bias}(z_i,z_j)\to g(x)^2(j-i)^3\delta^3/12$ (`bias_near`). The $m$ cell masses satisfy $p_i/D\to f(x)$ (`mean_tendsto`), and $nD\to\infty$. So the centered counts over $\sqrt{nD}$ converge in law to $m$ independent $N(0,f(x))$ (`charFun_row`). ${\rm opt}$ is continuous and at most the cost of one bin, and the mean of that bound converges. So the means converge (`weak_dominated`).
(b) $n^{-1/3}\sum_{J<N}\mathbb EV_J=\frac{1}{mDn^{1/3}}\int_0^{NmD}\mathbb EV_{J(x)}dx$, and $\frac1{mDn^{1/3}}\to\frac1{m\delta}$. The integrand is at most $n(mD)^2\int_{Q_J}g^2+P(Q_J)/(mD)$, which converges almost everywhere and in mean by Lebesgue's theorem. Use Pratt's lemma. $\square$

**The remainder** $[NmD,1]$ is shorter than $mD$. It does not matter in (b).

### 2.3 Proof of Theorem A

$D=1/G$, $\delta=1/\lambda$.

**Upper bound.** Use the optimal partitions of the blocks, and one bin for the remainder if it is not empty. The remainder $Q$ costs in mean at most $n(m/G)^2\int_Qg^2+\sup f=o(n^{1/3})$ in $nL$, since $n/G^2=O(n^{1/3})$ and $\int_Qg^2\to0$. By Lemma A2, $\limsup n^{2/3}\mathbb E\min L\le\int\frac{M(|g|,f,\delta,m)}{m\delta}dx$ for every $m$. Let $m\to\infty$ (Lemma A1(a), dominated convergence).

**Lower bound.** **No rounding is needed, because all knots lie on the mesh.**

*Lemma A3 [P].* Let $B$ be any partition with knots on the grid and $h$ its histogram. For a block $Q=[z_0,z_m)$ with nodes $z_i$,
$$V_J\le n\int_Q(h-f)^2+R_J,\qquad R_J=\max_{1\le j\le m}\frac{n\,E(z_0,z_j)^2}{jD}+\max_{0\le i<m}\frac{n\,E(z_i,z_m)^2}{(m-i)D},\quad E=P_n-P .$$
*Proof.* Let $z_i\le z_j$ be the first and last knot of $B$ in $[z_0,z_m]$. Use the chain $z_0\to z_i\to\dots\to z_j\to z_m$ through all knots of $B$ in between. A middle step is a bin of $B$, and its cost is $n\int(h-f)^2$ over it. On $[z_0,z_i]$ the histogram is constant, so $n\int(h-f)^2\ge n\,{\rm bias}(z_0,z_i)$ (`bias_le_sqErr`), and the cost of the step is this bias plus $nE(z_0,z_i)^2/(iD)$. Same at the other end. If there is no knot in the block, one step does it. $\square$

*Lemma A4 [P].* $\mathbb ER_J\le C_f\sqrt m$ for large $n$. *Proof.* A binomial variable with $n$ trials and $np\le Sn jD$ has fourth central moment at most $3(np)^2+np$. So the square of $nE(z_0,z_j)^2/(jD)$ has mean at most $3S^2+S/(njD)\le4S^2$, $S=1+\sup f$. The maximum of $m$ such variables has mean at most $(\sum_j4S^2)^{1/2}$. $\square$

Sum over blocks and drop the remainder: $n\int(h-f)^2\ge\sum_JV_J-\sum_JR_J$ for all grid partitions at once. $N\le G/m$. By Lemma A2
$$\liminf n^{2/3}\mathbb E\min L\ge\int\frac{M(|g|,f,\delta,m)}{m\delta}dx-\frac{C_f\lambda}{\sqrt m}\ge R(\lambda)-\frac{C_f\lambda}{\sqrt m}.$$
Let $m\to\infty$. $\square$ (The logarithmic bound for the maximum is not needed.)

**Proof of Corollary A''.** Let $H_f$ be the best grid histogram for $f$. The grid partitions are a family fixed in advance, so $\|H_q-q\|\le\|H_f-q\|+\sqrt{\tau_n}$ and $\|H_q-f\|\le\|H_f-f\|+2\|q-f\|+\sqrt{\tau_n}$. Square and take means with Cauchy-Schwarz. `PilotNear.attain` is this argument for free partitions. For the last sentence apply Theorem A' with $G=\lfloor\omega_nT\rfloor$. Pilots with this risk that do not know $f$ exist by `data_driven_sharp` [Q]. $\square$

**Numerical check.** $n=10^6$, 1500 samples, exact dynamic program. $C(\cdot)$ is computed from 400 Gaussian cells. **Nothing is fitted.** The simulated value of $n^{2/3}\mathbb E\min L$ has a deficit of about $1/T=0.01$, because the total count is fixed, which removes the noise of about one bin.

| $f$ | $G/T=0.7$ | $1$ | $2.05$ |
|---|---|---|---|
| $\frac12+x$: simulated, limit | 0.656, 0.664 | 0.555, 0.560 | 0.415, 0.427 |
| $2x$: simulated, limit | 1.322, 1.338 | 1.061, 1.071 | 0.755, 0.765 |

## 3. Goal B: the count on critical grids

### 3.1 The model

$\xi_i$, $i\in\mathbb Z$, iid $N(0,1)$, $\theta>0$. $S(i,j)=\sum_{i\le l<j}\xi_l$. The bin of cells $i,\dots,j-1$ costs $\theta(j-i)^3/12+S(i,j)^2/(j-i)$. A *chain* on $[p,q]$ is an increasing sequence of sites from $p$ to $q$. Splitting a bin of $k_1+k_2$ cells into $k_1$ and $k_2$ lowers the cost strictly iff
$$\Bigl|\frac{S_1}{k_1}-\frac{S_2}{k_2}\Bigr|<\tfrac12\sqrt\theta\,(k_1+k_2).\tag{1}$$

**Definition.** Site $e$ is *$M$-forced* if (1) holds at $e$ for all $1\le k_1,k_2\le M$. For $R\ge1$ put $M=R^2$. $B_R^+$ is the event that there are $M$-forced sites $d_1\in[-R,-1]$, $d_2\in[1,R]$ such that every least-cost chain on $[d_1,d_2]$ passes $0$. $B_R^-$ is the same with "avoids $0$". Put
$$\psi(\theta)=\limsup_{R\to\infty}\Pr(B_R^+).$$
Both events depend on finitely many variables, and both are **open** conditions on the costs: finitely many strict inequalities. **No infinite sequences are needed.** By (6) below the limit superior is a limit.

**Lemma B1 (forced sites) [P].** *(a)* If $|S(e,e+j)|<\frac14\sqrt\theta j(j+1)$ and $|S(e-j,e)|<\frac14\sqrt\theta j(j+1)$ for $1\le j\le M$, then $e$ is $M$-forced. *(b)* The probability of (a) is at least some $p_0(\theta)>0$ for all $M$. *(c)* The probability that $[1,R]$ contains no $M$-forced site, $M=R^2$, tends to $0$.

*Proof.* (a) The left side of (1) is below $\frac14\sqrt\theta(k_1+k_2+2)\le\frac12\sqrt\theta(k_1+k_2)$.
(b) Let the first $j_0$ variables on each side satisfy $|\xi|<\frac14\sqrt\theta$. Then the condition holds for $j\le j_0$. Given this, by Chebyshev's inequality it fails for some $j>j_0$ on one side with probability at most $\sum_{j>j_0}\frac{16j}{\theta j^2(j+1)^2}\le\frac{C}{\theta j_0^2}<\frac12$ for large $j_0$. (Truncation only lowers the variance and keeps the mean $0$.) The two sides are independent.
(c) Put $K$ sites at distance $2K+1$, so $R\ge2K^2+2K$. The conditions of (a) up to $j=K$ are independent for them, so all fail with probability at most $(1-p_0)^K$. The conditions with $j>K$ fail somewhere with probability at most $2K\cdot C/(\theta K^2)$. Let $K\to\infty$. $\square$

**Lemma B2 (no ties) [P].** Almost surely two chains on a finite interval that differ in whether they pass $0$ have different costs.

*Proof.* Let $\pi\ni0$ and $\pi'\not\ni0$. The difference of the costs is a polynomial of degree at most two in the variables. Let $(p,q)$ be the bin of $\pi'$ around $0$. Let $A$ be the cells of it in the bin of $\pi$ just left of $0$ and $A'$ those in the bin just right of $0$. Put $v=\mathbf 1_A/|A|-\mathbf 1_{A'}/|A'|$. Its sum over every bin of $\pi'$ is $0$. Its sum over the bin of $\pi$ left of $0$ is $1$. So on every line $\xi+tv$ the difference has leading coefficient of modulus at least $1/k>0$ in $t^2$, and has at most two zeros. By Fubini the zero set is null (mathlib: `ae_mem_of_ae_add_linearMap_mem` or `ae_ae_add_linearMap_mem_iff`). $\square$

**Consequence.** $B_R^+\cap B_R^-$ is empty. *Proof:* let $d_i$ belong to $B^+_R$ and $d_i'$ to $B_R^-$. Consider a least-cost chain on $[\min(d_1,d_1'),\max(d_2,d_2')]$. Its bins have at most $2R\le M$ cells for $R\ge2$, so it passes all four sites, and its restrictions are least-cost chains. Contradiction. By Lemmas B1(c) and B2, $\Pr(B_R^+)+\Pr(B_R^-)\to1$. So along a sequence $R_k$
$$\Pr(B^+_{R_k})\to\psi(\theta),\qquad\Pr(B^-_{R_k})\to1-\psi(\theta).\tag{2}$$

**Lemma B3 [P].** $0<p_0\le\psi\le1$, and $\psi(\theta)\to1$ as $\theta\to\infty$. *Proof.* If $0$ satisfies B1(a) with $M=R^2$, and forced $d_1,d_2$ exist, then $B_R^+$ holds. $p_0(\theta)\to1$ as $\theta\to\infty$. $\square$
Continuity and $\psi\to0$ at $0$ are in grid-law.md, section 3. Theorem B does not need them. Measurability in $\theta$ does follow at once: $\Pr(B_R^+)$ is lower semicontinuous in $\theta$, as the event is open in $(\theta,\xi)$.

### 3.2 Two inequalities for grid minimizers

For adjacent intervals $I_1,I_2$ let $\bar f_i$ be the means and $D_i=(P_n-P)(I_i)/|I_i|$. By the split identity [Q, `NearFit.join_gain` and its converse]:
* *(S)* if $e$ is a site inside a bin of a minimizer, cut there, then $|D_1-D_2|\ge|\bar f_1-\bar f_2|$,
* *(J)* adjacent bins of a minimizer have $|D_1-D_2|\le|\bar f_1-\bar f_2|$.

### 3.3 One site

For $x\in(0,1)$ let $i=i_n(x)=\lfloor Gx\rfloor$. Let $K_x^\forall$ be the event that site $i$ is a knot of **every** minimizer, $K_x^\exists$ that it is a knot of **some** minimizer.

**Proposition B4 [P].** Let $f(x)=b>0$, $f'(x)=a\ne0$, $\theta=a^2/(\lambda^3b)$. Then $\Pr(K_x^\forall)\to\psi(\theta)$ and $\Pr(K_x^\exists)\to\psi(\theta)$.

*Proof.* It suffices to show $\liminf\Pr(K_x^\forall)\ge\psi$ and $\liminf\Pr(\text{not }K_x^\exists)\ge1-\psi$. Fix $R$, $M=R^2$, and count sites from $i$. Put $\xi^n_l=(N_l-np_l)/\sqrt{nb/G}$ for the cells $|l|\le R+M$.

*Step 1 (limit law).* As in Lemma A2, $(\xi^n_l)$ converges in law to iid $N(0,1)$, and $\frac nb{\rm bias}$ of $k$ cells tends to $\theta k^3/12$. The cost of a bin over $b$ is this bias plus $(\sum\xi^n)^2/k$. Let $B_R^{n,\pm}$ be $B_R^\pm$ computed from these costs, where forced means that every split at $e$ with $k_1,k_2\le M$ lowers the cost strictly. The conditions are open in the costs, so by the portmanteau theorem $\liminf\Pr(B_R^{n,\pm})\ge\Pr(B_R^\pm)$.

*Step 2 (long bins near $x$).* Choose $r>0$ with $|f(y)-f(x)-a(y-x)|\le\frac{|a|}{32}|y-x|$ for $|y-x|\le2r$. Let $l$ be the length of an interval inside $[x-2r,x+2r]$ that contains site $e$, $|e-i|\le R$, cut at $e$. Then for large $n$ $|\bar f_1-\bar f_2|\ge\frac{|a|l}2-\frac{|a|(l+2R/G)}{16}\ge\frac{3|a|l}8$ if $l>M/G$ and $R\ge2$.
Let $\mathcal F$ be the event that for all these $e$ and all $1\le j\le rG$
$$|(N-nP)(\text{the }j\text{ cells right of }e)|\le\frac{|a|n}{16G^2}\,j\max(j,M),\quad\text{and the same on the left.}$$
The variance is at most $njS/G$. By Chebyshev's inequality for each $j$ the failure probability is at most
$$2(2R+1)\sum_{j\ge1}\frac{C_{f,x}}{j\max(j,M)^2}\cdot\frac{G^3}n\le C_{f,x,\lambda}\,\frac{R(1+\log M)}{M^2}\le\frac{C_{f,x,\lambda}}R .$$
Let a bin contain $e$ in its interior, with $k_1,k_2\le rG$ cells on the two sides and $k_1+k_2>M$. On $\mathcal F$, $|D_1|+|D_2|\le\frac{|a|}{16G}(\max(k_1,M)+\max(k_2,M))\le\frac{|a|(k_1+k_2)}{8G}<|\bar f_1-\bar f_2|$. **By (S) no minimizer has such a bin.** A bin with $k_1>rG$ or $k_2>rG$ contains an interval of length $r/2$ on one side of $x$ on which $f$ is almost linear, so $nL\ge c_{f,x,r}n$. But $\mathbb E\min nL\le\frac{n}{G^2}\int f'^2+G$. So this has probability tending to $0$.

*Step 3.* On $B_R^{n,+}$ and off the bad events, $d_1,d_2$ are knots of every minimizer: a bin with $d_i$ in its interior has $k_1,k_2\le M$, which is excluded because $d_i$ is forced, or $k_1+k_2>M$, which is excluded by step 2. The part of a minimizer between $d_1$ and $d_2$ is a least-cost chain, since the loss is a sum over bins. So it passes $i$. Hence $\liminf\Pr(K_x^\forall)\ge\Pr(B_R^+)-C/R$. In the same way for $B_R^-$. Take $R=R_k\to\infty$ and use (2). $\square$

The same proof for two points gives what is needed for concentration.

**Lemma B5 [P].** For $x\ne y$ as in Proposition B4, $\limsup\Pr(K_x^\forall\cap K_y^\forall)\le\psi(\theta_x)\psi(\theta_y)$.
*Proof.* $K_x^\forall\cap K_y^\forall$ is disjoint from $B_{R}^{n,-}(x)\cup B_R^{n,-}(y)$ up to events of probability $C/R+o(1)$. The count vectors of the two windows converge jointly to independent Gaussians (disjoint cells of the same sample). The union is open. So $\limsup\Pr(\cdot)\le1-\Pr(B_R^-(x)\cup B_R^-(y))+C/R=(1-\Pr(B_R^-(x)))(1-\Pr(B_R^-(y)))+C/R$. $\square$

**Lemma B6 (flat points) [P].** Let $F=\{f>0,f'=0\}$. The number of knots $i/G$ of a minimizer with $i=i_n(x)$ for some $x\in F$ is, as $G\int_F\mathbf 1(i_n(x)\text{ is a knot})dx$, at most $o(T)$ in mean, uniformly over minimizers.
*Proof.* Fix $M$. Bins of more than $M$ cells number at most $G/M$, so at most $2G/M$ knots are next to one. If both bins at $i$ have $k_1,k_2\le M$ cells, (J) says $|\frac{S_1}{k_1}-\frac{S_2}{k_2}|\le\sqrt{G/(nb)}\,n\,|\bar f_1-\bar f_2|/G\to0$, because $f'(x)=0$ and the bins have length $O(1/G)$. For each pair $(k_1,k_2)$ the left side has a nondegenerate Gaussian limit. So the probability that this happens for some pair tends to $0$, for each $x\in F$. Dominated convergence, then $M\to\infty$. $\square$

### 3.4 Proof of Theorem B

The number of bins is $1$ plus the number of interior knots, and the number of sites with a property is $G\int_0^1\mathbf 1(i_n(x)\text{ has it})dx$. Let $\mathcal G=\{f>0,f'\ne0\}$ and $\theta_x=f'(x)^2/(\lambda^3f(x))$.

* *Upper bound.* $\frac1G\mathbb Em_G^+\le\frac1G+\int_{\mathcal G}\Pr(K_x^\exists)dx+o(1)+|\{f=0\}|$ by Lemma B6. Use Proposition B4 and dominated convergence.
* *Lower bound.* If $i$ is a knot and cell $i$ (the cell to the right of it) is not empty, the bin that starts at $i$ is occupied. So $\frac1Gm_G^-\ge W_n:=\int_{\mathcal G}\mathbf 1(K_x^\forall\text{ and cell }i_n(x)\text{ is not empty})dx$. For $x\in\mathcal G$ the cell is empty with probability tending to $0$. So $\mathbb EW_n\to\int_{\mathcal G}\psi(\theta_x)dx$.
* *Concentration.* $\mathbb EW_n^2\le\iint_{\mathcal G^2}\Pr(K_x^\forall\cap K_y^\forall)$, with upper limit at most $(\int_{\mathcal G}\psi(\theta_x))^2$. So $W_n\to\int_{\mathcal G}\psi(\theta_x)$ in $L^2$.
* If $|\{f=0\}|=0$ then $W_n\le m_G^-/G\le m_G^+/G$, and $W_n$ and $m_G^+/G$ have the same limit in mean. So both counts converge in $L^1$, and in every $L^p$, since $m_G^+\le G$. $\square$

**Almost surely, later [Q].** Section 4 of grid-law.md. The events in Proposition B4 are local. One needs an exponential bound for sums over many blocks, that is a transfer from the Poisson model (factor $C\sqrt n$) or total variation on a block, and the pathwise bound (3) there in place of $\mathcal F$. I would not do this first.

### 3.5 Work packages for A and B

| | content | needs | size |
|---|---|---|---|
| **AB1** | Lemma A2(a): `cell_limit`, for `cellCost f X z D`. Also the joint CLT for any finite family of distinct cells of width $1/G$ (one or two windows) | `charFun_row`, `cellLin_*`, `bias_near`, `mean_tendsto`. `bias_limit`, `cellLin_var_tendsto`, `cellVec_tendsto`, `block_limit_at` are stated for `node (blocks T n) (T*k)`: restate with `pt z D` | medium |
| **A2** | Lemma A2(b), as `average_limit` | AB1, `pratt`, `integral_blockOpt_le` | small |
| **A3** | Lemma A1 | `Subadditive.tendsto_lim`, `modelRisk` scaling in `Constant` | small |
| **A4** | Lemmas A3, A4 | `sqErr`, `bias_le_sqErr`, `opt`, `window_pairs` (its $K$ is a fourth moment bound, one use for each $j$) | small to medium |
| **A5** | Theorem A, Corollary A'' | A2 to A4, `gridLoss`, `PilotNear.attain` | small |
| **B1** | Model: Lemmas B1, B2, (2) | `opt`, `gaussLaw`. Index the window by $0,\dots,2(R+M)$ with centre $R+M$ | medium |
| **B2** | (S), (J) and definitions for density $f$: `gridMinOf`, `gridMaxOf` | `NearFit.join_gain` | small |
| **B3** | Step 2 of Proposition B4 | `Dens.mass_var`, B2 | medium |
| **B4** | Steps 1 and 3, Lemmas B5, B6 | AB1, B1 to B3, `le_liminf_measure_open_of_tendsto`, `prodMk_of_tendstoInMeasure_const` | medium to large |
| **B5** | Theorem B | B4, dominated convergence | small |

A and B are independent apart from AB1. **I recommend AB1 with two windows from the start.**

## 4. Goal C: the order for general densities, in Lean

Target: $\inf f>0$, $f$ not constant, $T\le G\le C_0n^{3/4}$, then $cn^{4/15}G^{1/5}\le\mathbb Em_G^-\le\mathbb Em_G^+\le Cn^{4/15}G^{1/5}$.

### 4.1 Which upper bound generalizes

There are three written arguments.
1. *tolerance.md*: chains weighted by the number of solutions of $0<k'q-kq'\le\dots$. This uses that $\bar f$ is exactly linear and gives integers. It treats $m_G^-$ only, and needs an extra term for ties. **It does not generalize.**
2. *grid-law.md, (8)*: a union bound over level sequences, with $K_U\le K_0$ in probability. It generalizes, but needs concentration of $K_U$ and a separate argument for the mean.
3. *Lean*: put weight $16^{-{\rm lvl}}$ on each transition, show that the expected total weight of all chains is polynomial, and conclude $m\le Z+3\sum{\rm lvl}$ with $\mathbb EZ=O(\log n)$ (`level_bound`). Then sum the levels in mean (`level_sum`, `visited_cells`).

**The Lean proof is the best one to generalize.** It works in mean, needs no concentration, and uses the density only through one number: the bound for the total weight of one transition (`step_sum`). That bound is (7) of grid-law.md, which holds for every $f\in H^1$ with $\inf_U f>0$.

### 4.2 File by file

All probability is written for `linearLaw`, `cdf`, `density`, `uniformTime`. The first step for every file is the same: replace `cdf` by `prim f`, `uniformTime` by `times f`, and use `failure_transfer` from `H1Counts`. In the time variable the sample is uniform, and the grid becomes the points $F(i/G)$, with gaps between $\inf f/G$ and $\sup f/G$. So I list what remains after this step.

| file | Lipschitz $f$ | $f\in H^1$ only |
|---|---|---|
| Join, Seq | $\bar f'-\bar f$ in place of half the length. $0\le\pm(H'-H)\le2\lvert\bar f'-\bar f\rvert$ | same |
| Coarse | use energy instead of $m\le2(nG/4)^{1/3}+1$, which needs a sign of the slope. Only a polynomial bound is used later | same |
| StepSum | constant: window $\lvert H'-H\rvert\le A\cdot$length. The level as before | **change**: level from cells of variable size, 4.4 |
| ChainSum, Transfer | no change in structure | same, if the level is a function of the two bins |
| CellAtom | constant $\inf f$ | same |
| Levels, Tree, Visited, VisitedGrid | the drift is $u'$ with bounded energy, no slope is used | Tree: thresholds that depend on depth, 4.4 |
| GoodLeaf, GoodCells | same | **change**: rare sets, 4.4 |
| Order, UpperBound, UpperMean, WalkScale | constants | the new cell counts |
| StepCell, Hit, HitProb, Walk, HalfBin | constants. The probability per lattice point is $(nw)^{-1/2}$ as before | same |
| ChargedBins, ChargedBound, Strip, CellMax | the strip is around a chord with slope near $f'(x)$ at a good point $x$ | same |
| GridEnergy, ActiveCells, ActiveCharged | replace exact quadratic drift (`gridRate_quadratic`, `stepRate_quadratic`) by `Dens.chord_slope` and `Dens.gain_small`. Work inside one spot from `Dens.exists_good`, and only at points outside the exceptional set of `Dens.exists_calm` | same |
| LowerProb, LowerCoarse, SmallGrid, GridOrder | constants. The number of knots that is compared is the number inside the spot | the level sum inside the spot needs 4.4 |

### 4.3 The step from linear to Lipschitz

Let $|f'|\le A$ and $\inf f=c>0$. Uniform cells of length $w_k=2^k\kappa(G^2n)^{-1/5}$, $\kappa$ small depending on $A,c$, do the job. *Upper bound [P given the Lean lemmas].* By (J) and $|\bar f-\bar f'|\le A|Q|$ for two bins in a cell $Q$, the new count lies in a set of at most $1+CAn|Q||I'|$ integers. Each has probability at most $C(cn|I'|)^{-1/2}$. Summed over the at most $G|Q|$ ends in $Q$ this is
$$CG|Q|\bigl(A(n/c)^{1/2}|Q|^{3/2}+(cn|Q|)^{-1/2}\bigr)\le C_{A,c}\bigl(\kappa^{5/2}2^{5k/2}+(\kappa2^k)^{1/2}G^{4/5}n^{-3/5}\bigr),$$
which is at most $\frac18\cdot16^k$ for $\kappa=\kappa(A,c,C_0)$, as in `step_sum`. The energy bound and the visited cells do not use the slope.
*Lower bound.* **This does need one thing that $\frac12+x$ hides:** the tube around the fit must spend a positive share of its time at good points. The good set has a complement of small relative measure $\varpi$ in the spot, and one needs that the tube time there is at most a small multiple of $T\sqrt w$. A bound that tends to $0$ with $\varpi$, without rate, is enough. `few_crossings` in `H1Counts` is of this kind, at the finest scale. It has to be restated for a tube of width $a\ge\varepsilon$. By the convolution trick of Lemma 1 in grid-law.md this is a corollary of the version at width $\varepsilon$ with $u$ shifted by constants.

### 4.4 The step from Lipschitz to H^1

For $f'\in L^2$ uniform cells fail: near a point with large $|f'|$ the transition sum on a cell of length $w_0$ is not small. The cells must be adapted: $|Q|^4\int_Qf'^2\le\kappa Y^5f$. A cell of length $w\ll w_0$ needs $|f'|\gtrsim(w_0/w)^{5/2}$ on average, so such cells cover a share at most $(w/w_0)^{5}$. If a tube of width $\sqrt w$ spends at most a share $\mu^{\beta}$ of its time in a set of measure $\mu$, the number of visited cells of length $w$ is at most $(T/\sqrt{w})(w/w_0)^{5\beta}$. This sums iff $5\beta>\frac12$.

**Missing Lean lemma (rare sets with a rate).** For Borel $S$, $|S|\le\mu$, $\varepsilon\le a\le1$: $\sup_{e(u)\le1}\int_S\mathbf 1_{|X|\le a}\le R\,a\,\mu^\beta$ **with $\beta>\frac1{10}$**. On paper this is Lemma 1 of grid-law.md with $\beta=\frac17$ [Q]. In Lean there is only the version without rate.
* If $f'\in L^p$, $p\ge2$, the share of cells of length $w$ is at most $(w/w_0)^{5p/2}$, so $\beta>\frac1{5p}$ suffices. With the easier exponent $\frac1{13}$ of limit-theorem.md, Proposition 9, this covers $p>\frac{13}5$. For $p=\infty$ no rate is needed.
* Without any rate, counting small cells by their number only loses a factor $(G/T)^{1/45}$.

*How to prove it in Lean.* The chain in `H1Counts` (`Weighted`) has the weight in the integrand but bounds the squared integral by the tube, not by $\min(\mu,\text{tube})$. The variance gain is the new part. Two further changes follow. (i) `rare_leaves` bounds the leaves that are not quiet by $Z$ plus a tenth of the nodes. With cells of variable size the loss is a factor $(6/5)^j$ at depth $j$. Take the threshold for "quiet" at depth $j$ to be $2^{\delta j}$ with small $\delta$. Then the shares that are not quiet are summable, and the loss is bounded. (ii) The level in `step_sum` becomes the least $k$ such that three consecutive knots satisfy $l^4\int f'^2\le\kappa2^{5k}\inf f$ and $l\le c_12^knf/G^2$, $l$ the distance of the outer two. **This is a function of the interval and is monotone, so dyadic cells enter only in the count of visited cells.**

### 4.5 Work packages for C

| | content | size |
|---|---|---|
| **C0** | `gridCell`, `gridCum`, `chainSum_mean`, `level_bound` for `prim f`, $\inf f>0$ | medium, mechanical |
| **C1** | upper bound for Lipschitz $f$ | medium, after C0 |
| **C2** | tube time in a small set at width $a$, without rate. Lower bound for Lipschitz $f$ | large |
| **C3** | rare sets with rate $\beta>\frac1{10}$ | **large and hard** |
| **C4** | upper and lower bound for $f\in H^1$, $\inf f>0$ | large, after C1 to C3 |

I recommend C0 and C1, then C2. C3 is worth doing only if $H^1$ is wanted for this theorem. $C^1$ densities are covered by C1 and C2.

## 5. Goal D

### 5.1 Finer grids: proof of Theorem D1

$f$ is linear with slope $s>0$ and $\inf f>0$. A negative slope follows by reflection. Constants may depend on $f$. $\nu=n/G$, so a cell has about $\nu f$ observations. $t=TF(x)$. $X$, $u$ and the energy $\mathcal E=\int u'^2$ are as in section 5 of tolerance.md. A bin with $q$ cells and $k$ observations has *height* $v=k/q$ in counts per cell.

**What is quoted, for general linear $f$.** tolerance.md is written for $f=\frac12+x$. Three facts are used.
* *Blocks.* With probability tending to one there are $cT$ disjoint blocks of bounded length on which every minimizer has small energy and small $u$. For linear $f$ this is general-densities.md, section 3, steps 1 to 4, with the division points rounded to the grid. The mesh in $t$ is $O(T/G)\to0$.
* *Weights.* (2) of tolerance.md, section 5, becomes $0<k'q-kq'\le\frac{sn}{G^2}qq'(q+q')$. The count of lattice points and the transition weights are the same, with constants depending on $f$. So the upper bound $m_G^-\le Cn^{4/15}G^{1/5}$ there holds for every linear $f$ with $\inf f>0$ and $s\ne0$.
* *Cell count.* For all histograms and all $w\in[T^{-2},1]$ at most $KT(1+\mathcal E/T)w^{-1/2}$ cells of length $w$ in $t$ contain knots. It is called (J) in tolerance.md. Here **(J) always means the inequality of 3.2.**

**Profitable points.** Let $U_i$ be the number of observations in the first $i$ cells of the bin. By (1) in 3.2 for linear $f$, a split at $i$ is a strict gain iff $0<vi-U_i<\frac{sn}{G^2}i(q-i)$. Let a window of $W$ cells be inside the bin and at least $8W$ cells from its ends and its middle, and put $h=\frac{sn}{G^2}W^2$. So for $h\le\frac14$, $i$ is profitable if
$$\{vi\}\in(0,h)\quad\text{and}\quad U_i=\lfloor vi\rfloor.\tag{3}$$
The same can be read from the right end. Let $V_j$ be the number of observations in the last $j$ cells. As $vq=k$, $vi-U_i=V_j-vj$ for $j=q-i$. So $i=q-j$ is profitable if
$$\{vj\}\in(1-h,1)\quad\text{and}\quad V_j=\lceil vj\rceil.\tag{3'}$$
For $h\ll1$, which happens iff $W\ll Gn^{-1/2}$, **it depends on arithmetic properties of $v$ whether there are such $i$ at all.** This is what stopped the proof in tolerance.md. Write $\|y\|$ for the distance to $\mathbb Z$.

**Lemma D2 (arithmetic) [P].** Let $0<h\le\frac14$, $W\ge1$, $v,\nu>0$ with $v\asymp\nu$, $\mu=h(W/\nu)^{1/2}\ge1$, $\nu W\ge C$, $hW\ge C$. Call $v$ *bad* if there are integers $1\le r\le4/h$ and $p\ge1$ with $|vr-p|<\frac{32}{r\,hW}$. If $v$ is not bad, and in case $v\le h/4$ also $h/v\le\mu$, then
*(a)* every interval of $W/2$ consecutive integers contains at least $chW$ integers $i$ with $\{vi\}\in(0,h)$, and at least $chW$ with $\{vi\}\in(1-h,1)$,
*(b)* $\sum_{1\le r\le W,\ \|vr\|<h}\min(1,(\nu r)^{-1/2})\le C\mu$.

*Proof.* (a) Let $r$ be the least positive integer with $\delta=\|vr\|\le\frac h4$. By Dirichlet's theorem $r\le4/h$. Let $p$ be the integer next to $vr$. By minimality $\gcd(p,r)=1$, or $p=0$ and $r=1$. So the points $vi$ mod $1$ for $r$ consecutive $i$ are within $\delta$ of a comb with $r$ equally spaced points, and after $r$ steps every point moves by $\delta$ in one fixed direction.
If $r\ge2/h$ the comb is so fine that each round of $r$ steps has at least one hit, and at least $chr$ hits. There are at least $\lfloor W/2r\rfloor\ge chW$ rounds.
If $r<2/h$ then $\delta\ge\frac8W$: for $p\ge1$ since $v$ is not bad and $\frac{32}{rhW}\ge\frac{8}W$ (even $16/W$), and for $p=0$, $r=1$ since $\delta=v\ge c\nu\ge8/W$. The comb moves by $\delta\lfloor W/2r\rfloor$, which is at least twice its spacing $1/r$, up to rounding. In each passage of one spacing some point of the comb spends at least $h/(2\delta)$ rounds in $(0,h)$. The number of passages is at least $cW\delta$. In total $chW$ hits. The argument does not change if $vi$ is replaced by $-vi$. This gives the claim for $(1-h,1)$.
(b) Let $r_1$ be the least $r\ge1$ with $\delta_1=\|vr_1\|<2h$. Two elements of $E=\{r\le W:\|vr\|<h\}$ differ by at least $r_1$, and all are at least $r_1$. If $r_1\ge\frac1{12h}$ the sum is at most $\sum_{j\le W/r_1}(\nu jr_1)^{-1/2}\le2W^{1/2}/(\nu^{1/2}r_1)\le24\mu$.
Let $r_1<\frac1{12h}$. The points $vs$, $0\le s<r_1$, have distance at least $\frac1{2r_1}$ on the circle. $E$ consists of runs with step $r_1$, of at most $4h/\delta_1$ elements each. Runs do not interleave, since elements differ by at least $r_1$. The first run contains the multiples $jr_1$, $j\le h/\delta_1$. The $i$-th later run starts after at least $\frac{ci}{\delta_1}$. So the later runs add at most $\sum_{i\le C\delta_1W}C\frac h{\delta_1}\bigl(\frac{\nu i}{\delta_1}\bigr)^{-1/2}\le Ch(W/\nu)^{1/2}=C\mu$.
The first run is empty for $\delta_1\ge h$. If $p\ge1$ then $\nu r_1\ge c$, and it adds at most $C(\frac h{\delta_1r_1\nu})^{1/2}$. If $\delta_1\ge\frac h4$ this is at most $C$. Otherwise $r_1\le4/h$, $v$ is not bad, $\delta_1\ge\frac{32}{r_1hW}$, and it is at most $C(h^2W/\nu)^{1/2}=C\mu$. If $p=0$ then $r_1=1$, $\delta_1=v$, and the run has at most $h/v$ elements of weight at most $1$. This is at most $4$ for $v\ge h/4$, and at most $\mu$ by assumption otherwise. $\square$

*Numerical check:* random $v,h,W,\nu$, 4000 cases. The least number of hits in (a) was $0.43\,hW$. The sum in (b) was at most $4.2$ times (first run plus $\mu$).

**Active times.** Put $w=WT/G$ and $a=\sqrt w$. A window of $W$ cells has length of order $w$ in $t$. The time $t=TF(x)$ is *left active* if
* $|X_t|\le a$,
* the window $[x,x+W/G]$ lies in the left half of a bin, at least $8W$ cells from the ends and from the middle of the bin,
* $\int u'^2\le1$ over the window.

It is *right active* if the same holds for the window $[x-W/G,x]$ and the right half. It is *active* if it is one of the two. We also say that the window and the bin are active. The *past* is the sample to the left of $x$ for left windows, and the sample to the right of $x$ for right windows.
Two consequences. Over an active window $u$ changes by at most $Ca$, by Cauchy-Schwarz. And **an active bin has $v\asymp\nu$ if $\nu W\ge C$**: somewhere in the window $|u'|\le Cw^{-1/2}$, and $w^{-1/2}/T=(\nu W)^{-1/2}$, since $wT^2=\nu W$. There $v=\nu f(1\pm u'/T)$, which is between $\frac12\nu f$ and $\frac32\nu f$.

**Lemma D3 (windows work) [P].** Let $W,h,\mu$ be as in Lemma D2. Given the past, the window of an active time in a bin with a height that is not bad contains a profitable site with probability at least $p_0>0$, where $p_0$ depends on $f$ only.
*Proof.* By the last remark $v\asymp\nu$. The condition $h/v\le\mu$ of Lemma D2 says $v(W/\nu)^{1/2}\ge1$. It follows from $v\asymp\nu$ and $\nu W\ge C$. So Lemma D2 applies.
Take a left window. Let $\mathcal N$ count the $i$ in (3) in the far half of the window. At such $i$ the target $\lfloor vi\rfloor$ is within $C(\nu W)^{1/2}$ of the conditional mean, because $|X_t|\le a$, $u$ changes by at most $Ca$, and $Ta=(\nu W)^{1/2}$. As $\nu W\ge C$, the Poisson probabilities are at least $c(\nu W)^{-1/2}$. So $\mathbb E\mathcal N\ge chW(\nu W)^{-1/2}=c\mu$ by (a). For two such sites at distance $r$, $\|vr\|<h$, and the increment has to be one given integer, which has probability at most $\min(1,C(\nu r)^{-1/2})$. So $\mathbb E\mathcal N^2\le\mathbb E\mathcal N(1+C\mu)$ by (b). Paley-Zygmund, with $\mu\ge1$.
For a right window read from the right, with (3') in place of (3) and the second claim of (a). $\square$

**The three choices of $W$.** $q_b=n^{-1/5}G^{3/5}$ is the natural scale. $C_*$ is a large constant.

| range | $W$ | $h$ (up to $C_*$) | $\mu$ | $hW$ | time length $w=WT/G$ |
|---|---|---|---|---|---|
| (i) $G\le C_0n^{8/9}$ | $C_*q_b$ | $n^{3/5}G^{-4/5}$ | $\asymp1$ | $n^{2/5}G^{-1/5}$ | $(T/G)^{2/5}$ |
| (ii) $n^{8/9}\le G\le n^{4/3}$ | $C_*n^{-1/3}G^{3/4}$ | $n^{1/3}G^{-1/2}$ | $n^{-1/3}G^{3/8}$ | $G^{1/4}$ | $G^{-1/4}$ |
| (iii) $n^{4/3}\le G\le n^2$ | $C_*G^{1/2}$ | $n/G$ | $(n^2/G)^{1/4}$ | $nG^{-1/2}$ | $TG^{-1/2}$ |

In (i) with $h>\frac14$, that is $G\le C(C_*)n^{3/4}$, there is nothing new: this is Theorem 2(a) of grid-law.md. From here on $h\le\frac14$. In all cases $W\ge cq_b$, $T^{-2}\le w\ll1$, and the assumptions on $\mu$, $\nu W$, $hW$ in Lemma D2 hold for $C_*$ large.

**In case (iii) Lemma D2 holds for every $v\asymp\nu$, bad or not.** Indeed $h\ge4v$ for $C_*$ large. So $r=1$, $p=0$ is the least $r$ in both parts of the proof of Lemma D2, and the condition on $p\ge1$ is not used. It needs $v\ge8/W$, that is $nG^{-1/2}\ge C/C_*$, and $h/v\le C C_*^2\le\mu$, true since $\mu\ge cC_*^{5/2}$. Here the strip is so high that the slow sequence $vi$ cannot jump over it. **So in case (iii) Lemma D3 holds for all active times.**

**Lemma D4 (little tube time in bad bins) [P, uses Lemma 1 of grid-law.md].** In cases (i) and (ii), for every $\epsilon>0$ and $C_*\ge C(\epsilon,C_0)$, with probability tending to one all minimizers have
$$\bigl|\{t:|X_t|\le a,\ \text{the bin at }t\text{ has bad height}\}\bigr|\le\epsilon\,Ta,\qquad a=\sqrt w .$$
*Proof.* The height at $x$ is $v=\nu f(x)(1\pm u'/T)$. Fix a large $A$. Let $S_A$ be the set of $x$ such that $\nu(f(x)+\sigma)$ is bad for some $|\sigma|\le CA/T$. This set is **deterministic**. If the bin at $t$ is bad then $x\in S_A$ or $|u'(t)|>A$.

*(1) $S_A$ is small.* $f$ is linear, so its measure is up to constants the measure of the set of bad $v$ in an interval of length $\asymp\nu$, widened by $CA\nu/T$, and divided by $\nu$. For each $r$ the fractions $p/r$, $p\ge1$, in this interval number at most $C\nu r$. (If one exists then $\nu r\ge c$.) So
$$|S_A|\le C\sum_{r\le4/h}\nu r\Bigl(\frac{32}{r^2hW}+\frac{CA\nu}T\Bigr)\frac1\nu\le C\,\frac{1+\log(1/h)}{hW}+\frac{CA\nu}{Th^2}.$$
The first term tends to $0$ in both cases, since $hW\ge G^{1/4}$ or $hW\ge n^{2/9}$. The second is $\frac{CA}{C_*^4}(Gn^{-8/9})^{3/5}$ in case (i) and $\frac{CA}{C_*^4}$ in case (ii). **This is where $n^{8/9}$ comes from.**
Use Lemma 1 of grid-law.md on the leaves of tolerance.md, section 3, which are bisected until the energy is at most one or the length is $w$. The lemma holds for every deterministic Borel set, with moments that do not depend on the set. So it does no harm that $S_A$ consists of many short intervals and depends on $n$. Its bound for the measure of the set, relative to the leaf, must be at least the square of the jump size on the leaf. On a leaf of length at least $w$ this square is at most $1/(T^2w)\le n^{-1/3}$ in cases (i) and (ii). There are at most $CKT$ leaves of length $w$ with energy above one. They add at most $CKTw$. With Hölder's inequality as in section 7, step 1, third item of grid-law.md, the tube time in $S_A$ is at most
$$K\bigl\{\max(|S_A|,n^{-1/3})^{1/30}+\sqrt w\bigr\}Ta .$$
$K$ does not depend on $A$ and $C_*$.

*(2) Large $|u'|$ is rare.* Adjacent bins of a minimizer satisfy $0\le H'-H\le s\frac{q+q'}G$, by (J). Adding this over all bins gives $\max H\le\min H+2s\le1+2s$. As $u'=\pm T(H/f-1)$ and $H$ is bounded, for two times $t,t'$ we get $|u'(t)-u'(t')|\le C\cdot$(length in $t$ of the union of all bins that meet $[t,t']$). Let $|u'(t)|>A$ and let $c_0$ be small. If all bins that meet $J=[t-c_0A,t+c_0A]\cap[0,T]$ are shorter than $c_0A$, then $|u'|\ge A/2$ on $J$. If not, a bin covers an interval of length $c_0A$ within distance $2c_0A$ of $t$. If its height has $H\ge\frac12\inf f$, then $u'$ is monotone there with $|u''|\ge c$. If $H<\frac12\inf f$, then $|u'|\ge T/2\ge A$ there. In all cases the energy within distance $2c_0A$ of $t$ is at least $cA^3$. So such $t$ lie in at most $C\mathcal E/A^3$ intervals of length $A$, with total length at most $CKT/A^2$, where $\mathcal E\le KT$. The tube time in intervals chosen by the data with this total length is at most $CKA^{-1/2}Ta$, by the computation in grid-law.md, section 7, step 2, second item, with $R=A$.
Choose $A$, then $C_*$. $\square$

**End of the proof.** Take a minimizer with $m_G^-$ occupied bins and merge adjacent bins of equal height. It is still a minimizer. Let it have $N$ bins, so $m_G^-\ge N-1$.
By step 1 of the lower bound in section 5 of tolerance.md, with probability tending to one the times in the blocks with $|X_t|\le a$ have measure at least $2c_1Ta$, and the energy is at most one on each block. (This needs $a\ge C/T$, that is $\nu W\ge C$, and $a$ small.) Remove the times within $9W$ cells of an end or of the middle of a bin. They have measure at most $CNw$. Remove the times within a window length of an end of a block. They have measure at most $CTw$. If $N\le\eta Tw^{-1/2}$ with $\eta$ small, at least $c_1Ta$ remains, and all these times are active. $c_1$ and $\eta$ do not depend on $C_*$.
In cases (i) and (ii) use Lemma D4 with $\epsilon=c_1/2$. So half of the active times are in bins that are not bad. In case (iii) all active times can be used. Of the times that can be used, at least half are left active or at least half are right active. Treat the two events separately and add. **For a fixed chain of knots and counts $u$ and the height of each bin are fixed,** so whether a time can be used is known from the past. By Lemma D3 and step 3 of the lower bound in tolerance.md, a chain survives with probability at most $e^{-c_*Tw^{-1/2}}\prod_iC(1+\nu q_i)^{-1/2}$. The transition weights $C\sqrt y(y+y_{\rm old})^2$, $y=q/q_b$, hold for every $G$ [Q]. By the cell count at scale $w$, with $b=(T/G)^{2/5}$ and $J_w=Tw^{-1/2}$,
$$\sum_i\log_+y_i\le N\log\frac wb+C N\log\frac{CKJ_w}N .$$
So the expected number of surviving chains tends to $0$ for $N\le\eta'J_w/\log(2+w/b)$. In case (i) $w/b=C_*$. In (ii) $w/b\asymp(Gn^{-8/9})^{3/20}$ and $J_w\asymp n^{1/3}G^{1/8}$. In (iii) $w/b\asymp(n^2/G)^{1/10}$ and $J_w\asymp n^{1/6}G^{1/4}$. $\square$

**What to referee first.** Lemma D4(1), the union over fractions and the use of Lemma 1 at a set of small intervals. Then Lemma D2(b), the runs.

### 5.2 What is missing in this proof between $n^{8/9}$ and $n^2$

*The order itself is proved now, see the status at the top. The missing lemma below is no longer needed for it.*

*Update.* [fine-grid-counts.md](fine-grid-counts.md) removes the logarithms of Theorem D1 (Theorem F there, refereed). The gap is now a factor of at most $n^{1/30}$. It also localizes the missing lemma to windows close to the ends of bins that are not long (Lemma M there).

**Missing lemma [open].** *Let $n^{8/9}\ll G\ll n^2$, $W=C_*q_b$, $w=C_*b$. With probability tending to one, for every minimizer, the bins with bad height contain at most half of the tube time at width $\sqrt w$.*

Given this lemma, 5.1 gives $m_G^-\ge cn^{4/15}G^{1/5}$ on the whole range, without a logarithm. [P: nothing else in 5.1 uses the range.]
*Why the approach above stops.* Bad heights have small measure, but every time interval of length one meets bad heights within reach of $u'=O(1)$ once $G\gg n^{8/9}$. So bad heights are not in a deterministic small set of places.
*Why it is not trivial.* A bin with height exactly $p/r$, $r<1/h$, has **no** profitable site that depends on (3), since $vi-U_i$ is a multiple of $1/r$. So a chain of such bins costs nothing in step 3. The only price is that the heights must be bad. Heights increase strictly for $m_G^-$, so each fraction is used by at most one bin, but fractions with a slightly larger denominator are bad too, and there are enough of them.
*A possible route [H].* Restrict to the count of chains. A bin of $y\asymp1$ has transition weight of order $1$, spread over about $1$ expected continuation. If the next bin must be bad, the weight should fall by the share of bad heights $\frac{1+\log(1/h)}{hW}$, which is a negative power of $n$. This would make chains with many short bad bins impossible. It fails for long bins: a few long bad bins can hold most of the tube time and pay only once each. So one needs a bound for the tube time in a bounded share of long bins.

### 5.3 Zeros: proof of Theorem D3

It is enough to treat sequences with $G/T\to\lambda\in[1,\infty]$. For $\lambda<\infty$ Theorem B gives the order $T$. So let $G/T\to\infty$. Take one zero $z=0$ and $x>0$. The others, and the left side, are the same. $\rho$ denotes the distance from $0$. Cut into shells $[\rho,2\rho)$, $\rho=2^{-j}\rho_0$, and each shell into a bounded number of equal parts $U$, so that $\sup_Uf\le2\inf_Uf$. $f_U=\inf_Uf\asymp\rho^\alpha$, $n_U=nP(U)\asymp n\rho^{1+\alpha}$, $G_U=G|U|\asymp G\rho$. Stretched to length one, $f/f_U$ has values and slopes bounded by constants. $J=n^{4/15}G^{1/5}$. Let $0<s<\frac13$.

**Step 1 (bins do not cross many shells).** *With probability $1-O(n^{-p})$: if a bin of a minimizer has its outer end at distance $\rho$, $n\rho^{1+\alpha}\ge C\log n$ and $\rho G\ge C$, then its other end is at distance at least $c\rho$ on the same side.*
Suppose not. Let the bin reach from $-\rho'$ to $\rho$, $\rho'\le\rho$, or from $\rho'<c\rho$ to $\rho$. Let $c'$ be small and $c=c'/2$. Insert a knot at a grid point near $c'\rho$. If the bin starts at $-\rho'$ with $\rho'\ge2c'\rho$, insert also a knot near $-c'\rho$. Then every new piece has length at least $c\rho/2$. On the piece from $c'\rho$ to $\rho$ the mean of $f$ is at least $c''\rho^\alpha$, with $c''$ not depending on $c'$. On the piece to the left of it $f\le C(2c'\rho)^\alpha$, which is smaller than half of this. So the bias falls by at least $cn\rho^{1+2\alpha}$. The noise of the at most three new pieces is at most $C(\rho^\alpha\log n+\frac{\log^2n}{n\rho})\le C\rho^\alpha\log n$ by Bernstein's inequality. This is smaller if $n\rho^{1+\alpha}\ge C\log n$. $\square$
*Bins that reach beyond $\rho_0$.* If such a bin contains $(c\rho_0,\rho_0)$ it costs at least $c_fn$, since for small $c$ $f$ is not constant there. But $\min nL\le C(nG^{-2}+G)=o(n)$ in mean. So with probability tending to one there is no such bin.

**Step 2 (range 1: $n_U\ge n^s$, $G_U\ge C$, $G_U\log^2n\le n_U^{4/3}$).** Let $C_1$ be a large constant and $s'>0$ small.

*(a) Few cells: $G_U\le C_1n_U^{1/3}$.* At most $G_U+1\le C_1n_U^{1/3}+1$ bins start in $U$. As $G_Un_U^{-1/3}\asymp\frac GT\rho^{(2-\alpha)/3}$, this case occurs only for $\alpha<2$, and there for the innermost $U$ of range 1. For $\alpha\ge2$ the ratio is at least $cG/T\to\infty$.

*(b) Energy: if $G_U\ge C_1n_U^{1/3}$ then $\mathcal E_U\le Cn_U^{1/3}$, for all these $U$ at once, with probability tending to one.* This is step 2 in the proof of Proposition 4 of grid-law.md. The comparison uses $\lceil n_U^{1/3}\rceil$ bins of nearly equal length in $U$. They have at least about $C_1$ cells each, so they exist on the grid. By step 1 the cut pieces stay where $f\asymp f_U$, and by (10) there their noise over $f_U$ is at most $C(\log n+\frac{G_U}{n_U}\log^2n)\le Cn_U^{1/3}$, which is the condition on the range.

*(c) Count for $C_1n_U^{1/3}\le G_U\le n_U^{1-s'}$.* Up to constants all conditions are monotone in $\rho$, and moving a border by a constant factor does no harm. So these $U$, with the part of $[0,1]$ away from the zeros, form finitely many intervals. There the proof of Theorem 2(b) of grid-law.md applies, with each $U$ in stretched form as in step 3 of the proof of Proposition 4. What it needs:
* *Blocks.* $n_U/G_U^3\le C_1^{-3}$, so there are no singular blocks, and $|\mathcal B_U|\le Cn_U^{1/3}$.
* *Cells.* They hold at least $cn_U^{3/4}G_U^{-1/2}\ge cn_U^{1/4}$ and $cn_U^2G_U^{-2}\ge cn_U^{2s'}$ observations.
* *Levels.* Lemma 3 there bounds the sum of the levels in $U$ by $CK_U(n_U^{4/15}G_U^{1/5}+G_Un_U^{-1/3})$ plus $C\sum_k\min(|\mathcal B_U|,|\mathcal Q_{2^k}|-1)$. By $|\mathcal Q_Y|-1\le CY^{-1}\{(G_U^2n_U)^{1/5}+G_U^2/n_U\}$ the last sum is at most $Cn_U^{1/3}\log(2+G_Un_U^{-1/3})\le Cn_U^{4/15}G_U^{1/5}$, since $G_U\ge n_U^{1/3}$.

$K_U\le K_0$ for all $U$ at once with probability tending to one, since the exceptions add up to $\sum_UCn_U^{-c}$. The $O(\log n)$ triples that meet two different $U$ cost a factor $e^{O(\log^2n)}$ in (8) there, which is harmless because the bound for the sum of all levels is at least $cJ$. So these $U$ and the part away from the zeros have at most
$$C\Bigl\{J+\sum_U\bigl(n_U^{4/15}G_U^{1/5}+G_Un_U^{-1/3}\bigr)\Bigr\}\quad\text{bins.}$$

*(d) Count for $G_U>n_U^{1-s'}$.* The cells of (c) may be empty. **Use the bound that does not see the grid:** at most $K_Un_U^{2/3}\le K_UG_Un_U^{-1/3}n_U^{s'}$ occupied bins, $\mathbb EK_U\le C$. This is step 4 in the proof of Proposition 4, with the energy bound (b).

**Step 3 (range 2: the rest).** The rest is an interval around the zero. The $U$ with $G_U<C$ contain at most $C$ sites together. In the others count observations: at most $C(n^s+n_*)$ in mean, where $n_*$ is $n_U$ at $G_U\log^2n=n_U^{4/3}$, that is
$$n_*=n\,(Gn^{-4/3}\log^2n)^{\frac{3(1+\alpha)}{1+4\alpha}} .$$

**Step 4 (sums).** $\sum_Un_U^{4/15}G_U^{1/5}\asymp J\sum_j2^{-j(7+4\alpha)/15}\le CJ$. $\sum_UG_Un_U^{-1/3}\asymp Gn^{-1/3}\sum_j2^{-j(2-\alpha)/3}\le CGn^{-1/3}\le CJ$ for $\alpha<2$ and $G\le C_0n^{3/4}$. The factor $n_U^{s'}$ occurs only where $\rho^\alpha\le CGn^{s'-1}$, that is $\rho\le n^{-c}$, and there $2^{-j(2-\alpha)/3}$ beats it for small $s'$. The $U$ in (a) add at most $\sum_U(C_1n_U^{1/3}+1)\le CT+C\log n\le CJ$. The exponent $e=\frac{3(1+\alpha)}{1+4\alpha}$ is above $1$ for $\alpha<2$. With $G=n^\gamma$, the exponent of $n_*$ minus that of $J$ is $1-(\frac43-\gamma)e-\frac4{15}-\frac\gamma5$. It increases in $\gamma$, as $e>\frac34$, and at $\gamma=\frac34$ it equals $\frac7{12}(1-e)<0$. So $n_*=o(J)$, and $n^s=o(J)$.
*The case $\alpha\ge2$.* Now $G\le n^{\gamma_\alpha-\epsilon}$ and $e\le1$. The first sum is as before. The difference of exponents of $n_*$ and $J$ is zero at $\gamma_\alpha$ by definition, so it is negative and bounded away from zero, and $n_*=o(J)$. The terms $G_Un_U^{-1/3}$ in (c) do not decrease towards the zero, and the terms $n_U^{2/3}$ in (d) decrease. Both sums are at most $n^{Cs'}$ times the common value at $G_U=n_U$, which is $G^{2/3}(G/n)^{2/(3\alpha)}$. (For $\alpha=2$ all terms in (c) are of order $Gn^{-1/3}$, and there are $O(\log n)$ of them.) Its exponent is below that of $J$ iff $\gamma<\frac{4\alpha+10}{7\alpha+10}$. This number is at least $\gamma_\alpha$, since the numerator of the difference is $5(4\alpha+7)(\alpha-2)$. So for small $s'$ both sums are $o(J)$. As $\alpha\to\infty$, $e\to\frac34$ and $\gamma_\alpha\to\frac{16}{33}>\frac5{12}$.

*Lower bound.* Theorem 2(a) of grid-law.md, since $0<\int(f'^2/f)^{4/15}<\infty$. $\square$

**Consequence.** At $G\asymp n^{5/12}$ the order $n^{7/20}$ holds for every density with finitely many zeros of power type, whatever the powers, since $\gamma_\alpha>\frac{16}{33}>\frac5{12}$ for all $\alpha\ge2$. In particular for $2x$, $6x(1-x)$, $3x^2$.

### 5.4 A general condition on the zeros

Steps 1 to 4 use only this: $[0,1]$ is cut into $O(\log n)$ intervals $U$ of length $\rho_U$ with $\sup_Uf\le C\inf_Uf$ and $\rho_U|f'|\le C\inf_Uf$, and bins do not reach from a $U$ with small $f$ to a place with much larger $f$. For every $\eta>0$, with probability at least $1-\eta$ and $C$ depending on $\eta$, $m_G^+$ is then at most
$$C\sum_U\min\bigl\{n_U+1,\ G_U+1,\ n_U^{4/15}G_U^{1/5}+\min(G_Un_U^{-1/3},n_U^{2/3})\bigr\},$$
up to a factor $n_U^{s'}$ in the last term when $G_U>n_U^{1-s'}$. The third entry may be used only if $n_U\ge n^s$ and $C_1n_U^{1/3}\le G_U\le n_U^{4/3}/\log^2n$. The lower limit is needed for the energy bound (b) in step 2. Below it the entry $G_U+1$ is the right one, and it is at most $C_1n_U^{1/3}+1$. Finiteness of $\int(f'^2/f)^{4/15}$ is necessary for the order [Q, Theorem 2(a)]. **I do not know whether it is sufficient.** It is at least not obviously so: the terms $G_Un_U^{-1/3}$ add up to order $Gn^{-1/3}\int f^{-2/3}|f'|^{1/3}dx$ when $\rho_U|f'|\asymp f$. For power zeros this integral is finite iff $\alpha<2$, and $\int(f'^2/f)^{4/15}$ is finite for all $\alpha>\frac12$. So for $m_G^+$ and $G\asymp n^{3/4}$ I expect the second integral to matter (ties), and for $m_G^-$ and smaller $G$ only the first [H]. In Theorem 3(c) of grid-law.md both are infinite. **Open.**
A sharper treatment of the noise of cut pieces, by the true law of the smallest pieces instead of a bound for all grid intervals at once, would remove $\log^2n$ and perhaps the restriction for $\alpha\ge2$. I did not carry this out.

### 5.5 The constant for $T\ll G\ll n^{3/4}$

Conjecture: $m_G^\pm\sim c_*\,n^{4/15}G^{1/5}\int(f'^2/f)^{4/15}$, with $\psi(\theta)\sim c_*\theta^{4/15}$. What follows is **[H]**, with the missing statements named.

*The limit problem.* At the scale $w_U=(G^2nf'^2/f)^{-1/5}$ the drift is negligible, and only sites with $|X|$ of order $w^2\ll\sqrt w$ can be knots. There are $O(1)$ of them per window. So near the zeros of $X$ the candidates form a Poisson process of points $(t_i,z_i)$ with intensity $dL_t\otimes dz$, where $L$ is the local time at $0$ of a Brownian motion, and a chain costs
$$\sum_i\frac{(t_{i+1}-t_i)^3}{12}+\frac{(z_{i+1}-z_i)^2}{t_{i+1}-t_i}.$$
In the local time variable $\ell$ this is stationary: $(\ell_i,z_i)$ is a Poisson process with intensity one in the plane, and $t=\tau(\ell)$ is an independent stable subordinator of index $\frac12$. $c_*$ is, up to normalization, the number of knots of an optimal chain per unit of $\ell$.

*Correction.* As defined here $e(\beta)$ is infinite, and item 1 fails: only differences $e(\beta)-e(0)$ can have a meaning. See [ratio-one.md](ratio-one.md), Theorem 4 and section 2, for a corrected reduction.

*Reduction.* Let $e(\beta)$ be the least mean cost per unit of $\ell$ when each knot costs $\beta$ more. It is a concave function near $\beta=0$, and the number of knots of optimal chains is squeezed between its one-sided derivatives at $0$. So the constant exists if
1. *(energies converge)* the least value of $nL+\beta w^3m$, minus the cost of the coarse problem, converges after scaling to $e(\beta)$ for $\beta$ near $0$, both for the lattice problem as $\theta\to0$ and for the sample,
2. *(one lemma on the limit problem)* **$e$ is differentiable at $\beta=0$.**

Item 1 is about minimal costs only. These are stable, and upper and lower bounds can be glued, as in Theorem A. Item 2 replaces coalescence of optimal chains. Concavity gives it for all but countably many $\beta$, but scaling does not move $\beta=0$, so this does not help at $0$. A proof by regeneration must deal with the coordinate $z$: chains at very different $z$ use different points. After a long jump of $\tau$ of size $\Delta$ the chain may change $z$ by $\sqrt\Delta$ at cost $O(1)$, so I expect that long jumps decouple the two sides. I have no proof.

## 6. Lean statements

Elaborated with `sorry` against the current library. `gridLoss` is the definition of `SharpRisk/GridStep.lean`.

```lean
import SharpRisk.GridRisk
import Mathlib.Analysis.Subadditive

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m : ℕ}

/-! ### A. Risk on critical grids -/

/-- c(a,b,δ), the mean cost per unit length on a lattice of mesh δ. -/
def gridC (a b δ : ℝ) : ℝ := ⨅ m : {m : ℕ // 0 < m}, modelRisk a b δ m.1 / (m.1 * δ)

theorem modelRisk_subadd (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) :
    Subadditive (modelRisk a b δ) := sorry

theorem gridC_tendsto (a : ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => modelRisk a b δ m / (m * δ)) atTop (𝓝 (gridC a b δ)) := sorry

theorem gridC_scale {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    gridC a b δ = (a * b)^(2/3:ℝ) * gridC 1 1 (δ * (a^2 / b)^(1/3:ℝ)) := sorry

/-- Lemma A2(a): the block at x, for a general cell width D. -/
theorem cell_limit (hD : Dens f g) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {x a : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f a x) {D : ℕ → ℝ} (hD0 : ∀ᶠ n in atTop, 0 < D n)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) :
    Tendsto (fun n : ℕ => ∫ X, opt (cellCost f X (⌊x / (m * D n)⌋₊ * (m * D n)) (D n)) m
      ∂iidLaw (densLaw f) n) atTop (𝓝 (modelRisk |a| (f x) δ m)) := sorry

/-- Lemma A2(b). -/
theorem cell_average (hD : Dens f g) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {D : ℕ → ℝ}
    (hD0 : ∀ᶠ n in atTop, 0 < D n) (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) :
    Tendsto (fun n : ℕ => (n:ℝ)^(-(1/3):ℝ) * ∑ J ∈ Finset.range ⌊1 / (m * D n)⌋₊,
      ∫ X, opt (cellCost f X (J * (m * D n)) (D n)) m ∂iidLaw (densLaw f) n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, modelRisk |g x| (f x) δ m / (m * δ))) := sorry

/-- The end errors of a block: R_J in Lemma A3. -/
def endErr (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) (m : ℕ) : ℝ :=
  (⨆ j : Fin m, n * massErr f X z (pt z D (j+1)) ^ 2 / ((j+1) * D)) +
    ⨆ i : Fin m, n * massErr f X (pt z D i) (pt z D m) ^ 2 / ((m - i) * D)

/-- Lemma A3: no rounding is needed on the grid itself. -/
theorem grid_block_lower (hD : Dens f g) (hn : 0 < n) (X : Fin n → ℝ) {G J : ℕ} (hG : 0 < G)
    (hm : 0 < m) {B : Bins} (hB : PartitionOn (OnGrid G) B) (hJ : (J+1) * m ≤ G) :
    opt (cellCost f X (J * (m / G)) (1 / G)) m ≤
      n * sqErr f X B (J * (m / G)) ((J+1) * (m / G)) + endErr f X (J * (m / G)) (1 / G) m := sorry

/-- Lemma A4. -/
theorem endErr_mean (hD : Dens f g) : ∃ K : ℝ, ∀ (n m G J : ℕ), 0 < m → 0 < G → G ≤ n →
    (J+1) * m ≤ G → Integrable (fun X : Fin n → ℝ => endErr f X (J * (m / G)) (1 / G) m)
      (iidLaw (densLaw f) n) ∧
    ∫ X, endErr f X (J * (m / G)) (1 / G) m ∂iidLaw (densLaw f) n ≤ K * √m := sorry

/-- **Theorem A.** -/
theorem grid_critical_risk (h : H1Density f) {G : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, gridC |deriv f x| (f x) (1/l))) := sorry

/-- Corollary A'': fits to a pilot on the grid. -/
theorem grid_pilot_risk (h : H1Density f) {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
    {G : ℕ → ℕ} (hG0 : ∀ n, 0 < G n) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0)) {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ n X, PartitionOn (OnGrid (G n)) (B n X) ∧
      histLoss (q n X) X (B n X) ≤ gridLoss (q n X) X (G n) + τ n)
    (hm : ∀ n, AEStronglyMeasurable (fun X => histLoss f X (B n X)) (sampleLaw f n)) {R : ℝ}
    (hR : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, gridLoss f X (G n) ∂sampleLaw f n)
      atTop (𝓝 R)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n)
      atTop (𝓝 R) := sorry

/-! ### B. Count on critical grids -/

/-- B is a best grid partition for f. -/
def GridFit (f : ℝ → ℝ) (X : Fin n → ℝ) (G : ℕ) (B : Bins) : Prop :=
  PartitionOn (OnGrid G) B ∧ histLoss f X B = gridLoss f X G

open scoped Classical in
def gridMinOf (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) : ℝ :=
  ⨅ B : ↥(gridPartitions G), if GridFit f X G B.val then (occupied X B.val : ℝ) else n

open scoped Classical in
def gridMaxOf (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) : ℝ :=
  ⨆ B : ↥(gridPartitions G), if GridFit f X G B.val then (occupied X B.val : ℝ) else 0

/-- Cost of the cells i, …, j-1 in the lattice model. -/
def latCost (θ : ℝ) (ξ : ℕ → ℝ) (i j : ℕ) : ℝ := modelCost (√θ) 1 1 ξ i j

/-- Every split at e with at most M cells on each side is a strict gain. -/
def Forced (c : ℕ → ℕ → ℝ) (M e : ℕ) : Prop :=
  ∀ i j, i < e → e < j → e ≤ i + M → j ≤ e + M → c i e + c e j < c i j

/-- Least cost from i to j. -/
def optBetween (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := opt (fun a b => c (i+a) (i+b)) (j - i)

/-- The event B_R^+ with centre o: forced sites within R on both sides, and avoiding o is worse.
Avoiding o means that some step (i,j) jumps over it. -/
def Through (c : ℕ → ℕ → ℝ) (o R : ℕ) : Prop :=
  ∃ d₁ d₂, d₁ < o ∧ o < d₂ ∧ o ≤ d₁ + R ∧ d₂ ≤ o + R ∧ Forced c (R^2) d₁ ∧ Forced c (R^2) d₂ ∧
    ∀ i j, d₁ ≤ i → i < o → o < j → j ≤ d₂ →
      optBetween c d₁ d₂ < optBetween c d₁ i + c i j + optBetween c j d₂

/-- The event B_R^-. -/
def Around (c : ℕ → ℕ → ℝ) (o R : ℕ) : Prop :=
  ∃ d₁ d₂, d₁ < o ∧ o < d₂ ∧ o ≤ d₁ + R ∧ d₂ ≤ o + R ∧ Forced c (R^2) d₁ ∧ Forced c (R^2) d₂ ∧
    optBetween c d₁ d₂ < optBetween c d₁ o + optBetween c o d₂

/-- The function of Theorem B, defined before f. -/
def psi (θ : ℝ) : ℝ := limsup (fun R : ℕ =>
  gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R}) atTop

/-- (2) in section 3.1. -/
theorem through_add_around {θ : ℝ} (hθ : 0 < θ) : Tendsto (fun R : ℕ =>
    gaussLaw.real {ξ | Through (latCost θ ξ) (R + R^2) R} +
      gaussLaw.real {ξ | Around (latCost θ ξ) (R + R^2) R}) atTop (𝓝 1) := sorry

theorem psi_mem {θ : ℝ} (hθ : 0 < θ) : psi θ ∈ Ioc (0:ℝ) 1 := sorry

/-- Proposition B4. -/
theorem site_limit (hD : Dens f g) {G : ℕ → ℕ} {l x a : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f a x) (ha : a ≠ 0) (hf : 0 < f x) :
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | ∀ B, GridFit f X (G n) B → IsKnot B (down (G n) x)}) atTop (𝓝 (psi (a^2/(l^3 * f x)))) ∧
    Tendsto (fun n : ℕ => (iidLaw (densLaw f) n).real
      {X | ∃ B, GridFit f X (G n) B ∧ IsKnot B (down (G n) x)}) atTop
        (𝓝 (psi (a^2/(l^3 * f x)))) := sorry

/-- **Theorem B.** Flat points have to be excluded by the indicator, since psi is not defined at 0. -/
theorem grid_critical_count (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    {G : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    let Ψ := l * ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x
    Tendsto (fun n : ℕ => ∫ X, |gridMinOf f (G n) X / (n:ℝ)^(1/3:ℝ) - Ψ| ∂sampleLaw f n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ X, |gridMaxOf f (G n) X / (n:ℝ)^(1/3:ℝ) - Ψ| ∂sampleLaw f n)
      atTop (𝓝 0) := sorry

/-! ### C. Order of the mean counts -/

/-- Lipschitz densities (C1 and C2). -/
theorem grid_order_lipschitz (h : H1Density f) {A c C₀ : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ Icc (0:ℝ) 1, c ≤ f x) (hA : ∀ᵐ x ∂unitVol, |deriv f x| ≤ A)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G →
      (G:ℝ) ≤ C₀ * (n:ℝ)^(3/4:ℝ) →
      c' * ((n:ℝ)^(4/15:ℝ) * (G:ℝ)^(1/5:ℝ)) ≤ ∫ X, gridMinOf f G X ∂sampleLaw f n ∧
      ∫ X, gridMaxOf f G X ∂sampleLaw f n ≤ C' * ((n:ℝ)^(4/15:ℝ) * (G:ℝ)^(1/5:ℝ)) := sorry

/-! ### D. The arithmetic lemma for finer grids -/

/-- Distance to the nearest integer. -/
def nint (y : ℝ) : ℝ := |y - round y|

def BadHeight (h W v : ℝ) : Prop :=
  ∃ (r : ℕ) (p : ℤ), 1 ≤ r ∧ (r:ℝ) ≤ 4/h ∧ 1 ≤ p ∧ |v * r - p| < 32 / (r * h * W)

/-- Lemma D2(a). -/
theorem good_height_hits : ∃ c C : ℝ, 0 < c ∧ ∀ (h v : ℝ) (W : ℕ), 0 < h → h ≤ 1/4 → 0 < v →
    C ≤ v * W → C ≤ h * W → ¬ BadHeight h W v → ∀ i₀ : ℕ,
    c * (h * W) ≤ (((Finset.Ico i₀ (i₀ + W/2)).filter
      fun i : ℕ => 0 < Int.fract (v * i) ∧ Int.fract (v * i) < h).card : ℝ) := sorry

/-- Lemma D2(b), with v in place of ν. -/
theorem good_height_pairs : ∃ C : ℝ, ∀ (h v : ℝ) (W : ℕ), 0 < h → h ≤ 1/4 → 0 < v →
    C ≤ v * W → C ≤ h * W → 1 ≤ h * √(W/v) → (v ≤ h/4 → h/v ≤ h * √(W/v)) →
    ¬ BadHeight h W v →
    (∑ r ∈ (Finset.Icc 1 W).filter fun r : ℕ => nint (v * r) < h, min 1 (1/√(v * r))) ≤
      C * (h * √(W/v)) := sorry

end OracleCount.GridGeneral
```

**Notes on the statements.** `psi` is a limit superior over windows with centre $R+R^2$, as in 3.1. `Through` and `Around` say "avoids the centre" as "some step jumps over it". `endErr_mean` assumes $G\le n$, so that a cell has mean count of order at least one. `good_height_pairs` uses $v$ for $\nu$. For part C, `grid_order_lipschitz` is stated for large $n$ and lets the constants depend on $f$, as the lower bound needs a place where $f'\ne0$.

## 7. Dependencies, quoted facts, and what to check

| result | uses |
|---|---|
| Theorem A | sharp-risk-lean.md: `opt`, scaling, `charFun_row`, `weak_dominated`, `pratt`, `bias_le_sqErr` (Lean). Nothing about tubes or chaining |
| Theorem B | the split identity and the central limit theorem only |
| 4.3 | the Lean lemmas of `GridCounts`, for `prim f` |
| Theorem D1 | general-densities.md section 3 (blocks), tolerance.md section 5 (transition weights, cell count), Lemma 1 of grid-law.md, its Hölder sums |
| Theorem D3 | grid-law.md section 6 and the proof of Proposition 4 |

**Not proved here:** 4.3 lower bound (a plan), 4.4 (a plan), 5.2 (the missing lemma), 5.4, 5.5.

**A referee should start with** Lemma D4, Lemma D2(b), the consequence before (2) in 3.1, step 2 of Proposition B4, and step 1 of 5.3.

**Remarks on other notes.** I found no error. (i) grid-law.md, section 9, expects the order for finitely many zeros with $|xf'|\asymp f$. The proof here covers powers $\alpha<2$ on the full range, and $\alpha\ge2$ for $G\le n^{\gamma_\alpha-\epsilon}$. For $\alpha>2$ the tie term $G_Un_U^{-1/3}$ grows towards the zero, so the expectation is not proved near $G\asymp n^{3/4}$. (ii) tolerance.md calls the failure above $n^{3/4}$ a matter of small denominators. By Lemma D4 this is a real obstacle only from $n^{8/9}$ on, and by case (iii) of 5.1 it is absent for windows of $G^{1/2}$ cells.
