# The constants for small prices and for fine meshes

$W$ is a two-sided Brownian motion. A finite partition $K$ of $[0,\ell]$ costs $F(K)=\sum(L^3/12+(\Delta W)^2/L)$. $C$ is the least mean cost per unit length, $P(s)$ the same with an extra price $s$ per bin, and $\varphi(r)$ the same with knots in $\frac1r\mathbb Z$.

**Theorem P.** $s^{-5/6}(P(s)-C)$ converges as $s\to0$, to a number $c_P\in(0,\infty)$.

**Theorem H.** $r^{1/2}(\varphi(r)-C)$ converges as $r\to\infty$, to a number $c_H\in(0,\infty)$.

Both constants have a formula.

* $c_P=c^*\kappa_{\rm bin}$. Here $c^*$ is the least cost of thinning the zero set of a Brownian motion, per unit of local time (section 4). $\kappa_{\rm bin}$ is the constant in the number of bins, $m/n^{2/3}\to\kappa_{\rm bin}\int(f|f'|)^{1/3}$ ([mean-constant.md](mean-constant.md)).
* $c_H=2\gamma\beta$. Here $\gamma$ is the mean minimum of a two-sided Bessel process of dimension 3 over a lattice with random phase. $\beta$ is the mean sum of $|\text{jump of slope}|$ over the isolated knots of the free optimum, per unit length. This is the candidate of [menu-plan.md](menu-plan.md).

## Status

| Claim | Status |
|---|---|
| Sandwich for the price (Lemma 1) | proved here, short. Checked numerically |
| Uniform law for all curves (Lemmas 2 to 5) | proved here |
| Thinning functional and local time (Lemmas 6 to 8) | proved here |
| Local limit (Lemma 9) | proved here, with uniqueness quoted from mean-constant.md |
| **Theorem P** | proved here, given the quoted uniqueness |
| $c_P=c^*\kappa_{\rm bin}$ | proved here, given mean-constant.md |
| Structure of the free optimum (Lemmas 10 to 13) | proved here |
| Theorem H, lower half: $\liminf\ge2\gamma\beta$ | proved here, given the uniqueness |
| Theorem H, upper half: $\limsup\le2\gamma\beta$ | proved here, given the uniqueness and section 4 of [mesh-excess.md](mesh-excess.md) with the changes listed in section 9 |
| $\gamma=-\zeta(\frac12)/\sqrt{2\pi}$ | quoted from memory (Asmussen, Glynn, Pitman 1995). Not used |
| Values $c^*\approx1.56$, $c_P\approx0.8$, $c_H\approx0.15$ | numerical. The last two are rough |

Everything is on paper, and nothing here is in Lean. The author has checked it once (section 12). A second agent read sections 2 to 8 step by step, recomputed the exponents and found no error. It did not check (9.1) against section 4 of mesh-excess.md. A third agent has [refereed it](../reviews/limit-constants-referee.md): both theorems are correct, and the text is being repaired. No human has read it.

**Consequences.** Hypothesis (H) of [menu-plan.md](menu-plan.md) and `ScoreWeight` holds with $c=c_H$. The conditional part of [bin-budget.md](bin-budget.md), section 7, holds with $c_0=c_P$: if $Q<\infty$, then $\lambda^5(G(\lambda)-G(\infty))\to\frac{5^5}{6^6}c_P^6Q^6$ and $m_\lambda/\lambda\to|f'|^{2/3}f^{-1/6}/Q$ in $L^1$.

**The idea for P.** Let $c$ be the piecewise linear curve through the knots, and let $Z$ be the zero set of $W-c$. Points of $Z$ can be added as knots without any change of the noise term. So the price problem reduces *exactly* to thinning the set $Z$, for one curve $c$ from above and another one from below. The set $Z$ looks like a Brownian zero set on small scales, uniformly over all curves of bounded energy. The reaction of the curve needs no separate estimate.

## 1. What is quoted

* **(Q1)** [mean-constant.md](mean-constant.md) (MC), Lemma 5 and Theorem 3: for almost every $W$ there is at most one ground state on $\mathbb R$. There are infinitely many *coalescence points* in both directions. They lie in every ground state. Each is the minimum of $W$ on a fixed short interval $S_i$. Refereed.
* **(Q2)** $\ell^{-1}\mathbb E\inf F\to C$ and $\ell^{-1}\mathbb E\inf(F+s|K|)\to P(s)$ with free knots: mesh-excess.md, Lemma 0, and bin-budget.md, Lemma 1(d).
* **(Q3)** $0<\liminf$ in both theorems: bin-budget.md (3), mesh-excess.md Theorem 2 (in Lean). Used only for $c_P>0$, $c_H>0$. Also $\varphi(r)\to C$.
* **(Q4)** For the upper half of H only: sections 3 and 4 of mesh-excess.md.
* **(Q5)** Almost surely $W$ agrees with no $H^1$ function on a set of positive measure ([limit-theorem.md](limit-theorem.md), Proposition 5, step 4). For $c_P=c^*\kappa_{\rm bin}$ only: the description of $\kappa_{\rm bin}$ in MC.
* Textbook facts: Freedman's inequality, the reflection principle, inverse local times, Denisov's decomposition at the maximum, Brownian motion has no points of increase (Dvoretzky, Erdős, Kakutani).

**Convention.** $C,K$ are constants that change from line to line. Suprema over curves are over uncountable sets. Where they are not measurable, the mean is an outer mean. Near-minimizers are chosen from partitions with rational inner knots, so they can be chosen measurably.

A **chord curve** $c_K$ is the piecewise linear curve with $c_K=W$ on $K$. Its energy is $\int c_K'^2=\sum(\Delta W)^2/L\le F(K)$.

## 2. The sandwich

For a closed $Z\subset[0,\ell]$ with $0,\ell\in Z$ let the *gaps* $g$ be the components of $[0,\ell]\setminus Z$. For $s>0$ put
$$M_s(Z)=\inf_{K}\sum_{B}\Bigl(\frac{|B|^3}{12}-\sum_{g\subset B}\frac{|g|^3}{12}+s\Bigr),$$
over finite $K\subset Z$ with $0,\ell\in K$, and over the bins $B$ of $K$. Each bracket is at least $s$. It is the price of a bin plus the loss of bias by merging the gaps in it.

**Lemma 1.** Let $\eta>0$. For every continuous path $W$ on $[0,\ell]$:

* (a) if $F(K_0)\le\inf F+\eta$, then $\inf(F+s|K|)\le\inf F+M_s(Z(W-c_{K_0}))+\eta$,
* (b) if $F(K_s)+s|K_s|\le\inf(F+s|K|)+\eta$, then $\inf(F+s|K|)\ge\inf F+M_s(Z(W-c_{K_s}))-\eta$.

*Proof.* Let $c=c_{K_0}$ and $Z=Z(W-c)$. Then $K_0\subset Z$, so the gaps of $Z$ refine the bins of $K_0$, and
$$\int c'^2+\sum_{g}\frac{|g|^3}{12}\le F(K_0).\tag{2.1}$$
Let $K\subset Z$ be finite. On $K$ we have $W=c$, so by Cauchy and Schwarz $F(K)\le\int c'^2+\sum_B|B|^3/12$. Add $s|K|$ and use (2.1). This is (a).

For (b) let $c=c_{K_s}$, $Z=Z(W-c)$. Take finite sets $K_m$ with $K_s\subset K_m\subset Z$ that increase to a dense subset of $Z$. On a bin of $K_s$ the curve $c$ is linear. So the noise terms of $K_m$ in this bin add up to exactly $(\Delta W)^2/L$. The bins of $K_m$ shrink to the gaps of $Z$ or to points, so the cubes tend to $\sum_g|g|^3/12$. Hence
$$\inf F\le F(K_s)-\sum_{B}\Bigl(\frac{|B|^3}{12}-\sum_{g\subset B}\frac{|g|^3}{12}\Bigr)\le F(K_s)+s|K_s|-M_s(Z),$$
with the sum over the bins of $K_s\subset Z$. $\square$

*Crude bound.* With $\sigma=s^{1/3}$, $M_s(Z)\le3s(\ell/\sigma+1)$. Take the first and the last point of $Z$ in each interval of a grid of width $\sigma$. (2.2)

## 3. A law of large numbers for all curves at once

**Notation.** $\tau=4^{-k}$, $k\ge0$. A *block* $J$ is an interval $[t_J,t_J+\tau]$ of the grid $\tau\mathbb Z$. $\mathcal U$ is the set of absolutely continuous $u$ on $[0,1]$ with $\int u'^2\le1$. The value $u(0)$ is arbitrary, so $u+\text{const}\in\mathcal U$. $W(0)=0$ in this section. Let
$$h(x)=\mathbb E|x+g|-|x|=\int_0^1p_t(x)\,dt,\qquad T_\tau(u)=\sum_J\sqrt\tau\,h\Bigl(\frac{W(t_J)-u(t_J)}{\sqrt\tau}\Bigr).$$
$g$ is standard normal and $p_t$ the density of $N(0,t)$. So $\sqrt\tau h(x/\sqrt\tau)$ is the mean local time at $0$ of a Brownian motion from $x$ up to time $\tau$. We have $\int h=1$, $0<h(x)\le e^{-x^2/2}$ and $|h'(x)|\le e^{-x^2/2}$. The Markov property gives for constant $y$
$$\mathbb E\Bigl[\sum_{J'\subset J,\,|J'|=\tau/4}\sqrt{\tau/4}\;h\Bigl(\frac{W(t_{J'})-y}{\sqrt{\tau/4}}\Bigr)\Bigm|\mathcal F_{t_J}\Bigr]=\sqrt\tau\,h\Bigl(\frac{W(t_J)-y}{\sqrt\tau}\Bigr).\tag{3.1}$$
Let $S_\tau=\sup_{\mathcal U}T_\tau$ and $S^*_\tau=\max\{S_w:w=4^{-i}\ge\tau\}$. $S^*_\tau\ge S_1=h(0)$.

*Shift trick.* $e^{-|x|}\le C\sum_{m\in\mathbb Z}e^{-|m|}h(x-m)$, and $u+m\sqrt\tau\in\mathcal U$. So for all $u\in\mathcal U$
$$\sum_Je^{-|W(t_J)-u(t_J)|/\sqrt\tau}\le C\tau^{-1/2}S_\tau,\qquad\#\{J:|W(t_J)-u(t_J)|\le a\sqrt\tau\}\le C(1+a)\tau^{-1/2}S_\tau.\tag{3.2}$$

**Step functions.** Let $\tau\le\delta\le1$ and $\varrho=\delta\sqrt\tau$. For $u\in\mathcal U$ bisect $[0,1]$ until the interval $I$ has $|I|\int_Iu'^2\le\varrho^2$ or $|I|=\tau$. The final intervals are the *leaves*. A leaf is *bad* if $|I|=\tau$ and $\int_Iu'^2>\delta^2$. There are at most $\delta^{-2}$ bad leaves. On a good leaf let $v=v_u$ be the multiple of $\varrho$ next to $u(t_I)$, $t_I$ the left end. Then $|u-v|\le2\varrho$ on good leaves.

**Lemma 2 (one scale).** Let $D_J(y)$ be functionals of the path on $J$, jointly measurable, with a number $B\ge1$ such that for every deterministic $y$, with $x=(W(t_J)-y)/\sqrt\tau$:

* (i) $\mathbb E[D_J(y)|\mathcal F_{t_J}]=0$ and $\mathbb E[D_J(y)^2|\mathcal F_{t_J}]\le B^2\tau e^{-|x|}$,
* (ii) $|D_J(y)|\le B\sqrt\tau\exp(-\inf_J|W-y|/\sqrt\tau)$.

For every $q$ there is $C_q$ such that with probability at least $1-C_q\tau^q$, for all $u\in\mathcal U$,
$$\Bigl|\sum_{J\text{ in good leaves}}D_J(v_u)\Bigr|\le CB\,S^*_\tau\,\Bigl(\log\frac e\tau\Bigr)^3\bigl(\tau^{1/12}\delta^{-1/3}+\tau^{1/6}\delta^{-2/3}\bigr).$$

*Proof.* Let $a=A\log(e/\tau)$ with a large constant $A$. Let $\Omega$ be the event that the oscillation of $W$ is at most $a\sqrt w$ on each dyadic interval of length $w\in[\tau,1]$. $\mathbb P(\Omega^c)\le C\tau^{-1}e^{-ca^2}\le C_q\tau^q$. Work on $\Omega$.

*Active leaves.* A good leaf $I$ is active if some block in it has $|W(t_J)-v|\le2a\sqrt\tau$. On other good leaves $|W-v|\ge a\sqrt\tau$ everywhere. By (ii) they contribute at most $\tau^{-1}B\sqrt\tau e^{-a}\le B\tau$ in total.

*Number of active leaves of length $w$.* The parent of a leaf (other than $[0,1]$) has length $2w$ and energy above $\varrho^2/2w$. So there are at most $1+4w/\varrho^2$ leaves of length $w$. If a leaf is active, then $|W(t_I)-u(t_I)|\le a\sqrt w+2a\sqrt\tau+\varrho\le4a\sqrt w$. By (3.2) at scale $w$ (at scale $w/2$ if $w$ is not a power of $4$) there are at most $Ca\,w^{-1/2}S^*_\tau$ such leaves. Hence the number of all active leaves is at most
$$\sum_w\min\Bigl(1+\frac{4w}{\delta^2\tau},\ Ca\,w^{-1/2}S^*_\tau\Bigr)\le n_*:=Ca^2S^*_\tau(\delta^2\tau)^{-1/3}.$$

*Lists.* On $\Omega$ the levels $v$ of active leaves are multiples of $\varrho$ of size at most $4a$. So the active leaves and their levels form one of at most $(Ca/(\tau\varrho))^n\le e^{Can}$ deterministic lists of size $n\le n_*$.

*One list.* Fix a list of disjoint intervals $I_j$ with levels $v_j$. $\sum_j\sum_{J\subset I_j}D_J(v_j)$ is a martingale in the order of the blocks. Its steps are at most $B\sqrt\tau$. If the list comes from $u\in\mathcal U$, then by (i) and (3.2) its predictable square function is at most $B^2\tau\sum_Je^{2\delta}e^{-|W(t_J)-u(t_J)|/\sqrt\tau}\le q_*:=CB^2\sqrt\tau S^*_\tau$.

*Union.* $S^*_\tau\le\tau^{-1/2}$, so there are at most $C\log(e/\tau)$ dyadic ranges for $S^*_\tau$. For each range use Freedman's inequality for all lists of size at most $n_*$, on the event that the square function is at most $q_*$. With $H=C'an_*$ and $x=4(\sqrt{q_*H}+B\sqrt\tau H)$ the total failure probability is at most $e^{-H}$, and $H\ge a^3$. Insert $n_*$ and $q_*$. $\square$

The gain is that only $(\delta^2\tau)^{-1/3}$ leaves matter, while $\tau^{-1/2}$ blocks are visited.

**Lemma 3 (all moments, telescoping).** (a) $\sup_{\tau}S_\tau$ has all moments. (b) For $\tau=4^{-k}$ let $Y_\tau=\sup_{\tau'\le\tau}\sup_{\mathcal U}|T_{\tau'}(u)-T_\tau(u)|$. Then $\mathbb EY_\tau^q\le C_q\tau^{q/20}$. (c) Let $V_\tau(u)$ be the number of blocks $J$ in which $W-u$ has a zero. Then $\mathbb E\sup_{\mathcal U}(\sqrt\tau V_\tau)^q\le C_q$ for all $\tau$.

*Proof.* Let $\tau'=\tau/4$ and let $D_J(y)$ be the sum in (3.1) minus the right side of (3.1). (i) is (3.1) and the decay of $h$. (ii) is clear from $h(x)\le2e^{-|x|}$. Take $\delta=\tau^{1/20}$ in Lemma 2. The bound is at most $C\tau^{1/20}S^*_\tau$. Replacing $u$ by $v_u$ on good leaves changes $T_\tau$ by at most $\sum_J\sqrt\tau\,C\delta e^{-|W-u|/\sqrt\tau}\le C\delta S_\tau$, and $T_{\tau'}$ by at most $C\delta S_{\tau'}$, by (3.2). Bad leaves contribute at most $C\delta^{-2}\sqrt\tau$. So with probability at least $1-C_q\tau^q$
$$\sup_{\mathcal U}|T_{\tau'}-T_\tau|\le C_1\tau^{1/20}(S^*_\tau+S_{\tau'}).\tag{3.3}$$
If (3.3) holds for all $\tau\le\tau_1$ and $\tau_1$ is small, then $S_{\tau'}\le(1+4C_1\tau^{1/20})S^*_\tau$ for these $\tau$. The product of the factors converges, so $\sup S\le CS^*_{\tau_1}\le C\tau_1^{-1/2}$. The failure probability is at most $C_q\tau_1^q$, for every $q$. This gives (a). Now (b) follows by summing (3.3). On the failure event use $|T_{\tau'}-T_\tau|\le2\sup S$ and Hölder's inequality.

(c) Let $\delta=\tau^{1/20}$. If $J$ lies in a good leaf and $W-u$ has a zero in $J$, then $\inf_J|W-v_u|\le2\delta\sqrt\tau$. For $\tau$ below a constant this is at most $\sqrt\tau$. Use Lemma 2 for $D_J(y)=\sqrt\tau(1_E-\mathbb P(E|\mathcal F_{t_J}))$ with $E=\{\inf_J|W-y|\le\sqrt\tau\}$. The conditional probability is at most $Ce^{-2|x|}$. Use (3.2) for its sum. Bad leaves add at most $\delta^{-2}\sqrt\tau$. $\square$

**Lemma 4 (from the unit interval to $[0,\ell]$).** Let $\Theta_\tau(u)=\sum_J\Theta_J(u|_J)$ over the blocks $J\subset[0,\ell]$, $\ell\in\mathbb N$, where $\Theta_J$ depends on $W|_J$ and $u|_J$, is unchanged if a constant is added to both, and scales like $\sqrt{\text{time}}$ under Brownian scaling. Suppose $|\Theta_J|\le B\sqrt\tau$. Let $y(\rho)$ be the $L^4$ norm of $\sup_{\mathcal U}|\Theta_\rho|$ on $[0,1]$, and suppose $y$ is bounded. Then for each $\Lambda\geq1$
$$\frac1\ell\,\mathbb E\sup\Bigl\{|\Theta_\tau(u)|:\int_0^\ell u'^2\le\Lambda\ell\Bigr\}\le C\Lambda\sum_{i:\,4^{-i}\ge\tau}2^{-i/2}\,y(4^i\tau)+B\Lambda\sqrt\tau .$$

*Proof.* Start with the $\ell$ unit intervals. Cut an interval into four equal parts as long as its energy exceeds $1$ and its length exceeds $\tau$. Among the final intervals of length $b=4^{-i}$, $i\ge1$, at most $4\Lambda\ell$ occur, since their parents are disjoint with energy above $1$. Brownian scaling by $b$ keeps the energy, and turns a final interval $I$ with energy at most $1$ into the unit interval with block length $\tau/b$. So its part of the sum is at most $\sqrt b\,Y_I$ with $\|Y_I\|_4=y(\tau/b)$, for each of the $4^i\ell$ candidates $I$. By Hölder's inequality the final intervals of length $4^{-i}$ contribute at most $2^{-i}(4\Lambda\ell)^{3/4}(\sum_{\text{all }I}Y_I^4)^{1/4}$, with mean at most $C\Lambda\ell2^{-i}2^{i/2}y(4^i\tau)$. At most $\Lambda\ell$ intervals of length $\tau$ have energy above $1$. $\square$

**Lemma 5.** Let $\tau\le\tau_0$ be powers of $4$, both at most $1$. Then
$$\frac1\ell\,\mathbb E\sup_{\int u'^2\le\Lambda\ell}|T_\tau(u)-T_{\tau_0}(u)|\le C_\Lambda\tau_0^{1/20},\qquad\frac1\ell\,\mathbb E\sup_{\int u'^2\le\Lambda\ell}V_\tau(u)\le C_\Lambda\tau^{-1/2}.$$

*Proof.* The second bound is Lemma 4 with Lemma 3(c). For the first use the proof of Lemma 4 for the difference, but stop at length $\tau_0$. By Lemma 3(b) the intervals of length $4^{-i}\ge\tau_0$ with energy at most $1$ give at most $C_\Lambda\sum_i2^{-i/2}(4^i\tau_0)^{1/20}\le C_\Lambda\tau_0^{1/20}$. In the at most $\Lambda\ell$ intervals of length $\tau_0$ with larger energy, $T_{\tau_0}$ contributes at most $\sqrt{\tau_0}$ each. For $T_\tau$ continue cutting. By Lemma 3(a) this part is at most $C_\Lambda\sum_{4^{-i}\le\tau_0}2^{-i/2}\le C_\Lambda\tau_0^{1/4}$. $\square$

## 4. The thinning functional

**Lemma 6 (the constant $c^*$).** Let $B$ be a Brownian motion from $0$, $L$ its local time at $0$ (the occupation density), $\tau_\lambda=\inf\{t:L_t>\lambda\}$, and $g(\lambda)=\mathbb EM_1(Z(B)\cap[0,\tau_\lambda])$. Then $c^*=\lim g(\lambda)/\lambda$ exists, $|g(\lambda)-c^*\lambda|\le1$, and $0<c^*<\infty$.

*Proof.* If $p<q<p'$ are points of $Z$, then
$$M_1(Z\cap[p,q])+M_1(Z\cap[q,p'])-1\le M_1(Z\cap[p,p'])\le M_1(Z\cap[p,q])+M_1(Z\cap[q,p']).\tag{4.1}$$
Indeed one more knot in $Z$ costs at most the price $1$ and lowers the cubes. By the strong Markov property $g(\lambda+\mu)\le g(\lambda)+g(\mu)\le g(\lambda+\mu)+1$. So $g$ is subadditive and $g-1$ is superadditive.

*Finite.* As in (2.2), $M_1\le3$ times (one plus the number $V$ of visited unit intervals before $\tau_\lambda$). In the unit of time after the first visit of such an interval the local time grows by at least $1$ with a fixed probability. So $V$ has exponential tails, and $\mathbb EM_1^2<\infty$.

*Positive.* A bin that contains $m\ge1$ gaps longer than $3$ costs at least $1+13.5(m-1)\ge m$. So $M_1$ is at least the number of gaps longer than $3$, with mean $\lambda\sqrt{2/3\pi}$. $\square$

**Lemma 7 (one block).** Let $B$ start at $x\sqrt N$ and let $\mathcal M_N=M_1(Z(B)\cap[0,N])$, computed between the first and the last zero in $[0,N]$, and $0$ if there is no zero. Put $m_N(x)=N^{-1/2}\mathbb E\mathcal M_N$. Then $|m_N(x)-c^*h(x)|\le\varepsilon_Ne^{-|x|}$ with $\varepsilon_N\to0$.

*Proof.* Let $\lambda>0$, and cut at the inverse local times of $\lambda,2\lambda,\dots$. Let $M^{(j)}$ be the values of the full pieces and $n=\lfloor L_N/\lambda\rfloor$. By (4.1), if there is a zero,
$$\Bigl|\mathcal M_N-\sum_{j\le n+1}M^{(j)}\Bigr|\le M^{(n+1)}+n+2 .$$
$n+1$ is a stopping time for the independent pieces. By Wald's identity the sum has conditional mean $g(\lambda)\mathbb E(n+1)$, and $\mathbb EM^{(n+1)}\le(\mathbb E\sum_{j\le n+1}(M^{(j)})^2)^{1/2}\le C_\lambda(\mathbb E(n+1))^{1/2}$. Here $\mathbb E(n+1)\le C\sqrt N/\lambda+1$, given the first zero. Also $\mathbb E_{x\sqrt N}L_N=\sqrt Nh(x)$. So $|m_N(x)-c^*h(x)|\le\mathbb P(\text{a zero})(C/\lambda+C_\lambda N^{-1/4})$, and $\mathbb P(\text{a zero})\le2e^{-x^2/2}$. Take $\lambda\to\infty$ slowly. $\square$

**Lemma 8 (thinning for all curves).** Let $\sigma=s^{1/3}$. For $N_0\ge1$ let $N\in[N_0,4N_0)$ be such that $\tau=N\sigma$ is a power of $4$. For a curve $u$ on $[0,\ell]$ let $Z$ be the zero set of $W-u$ together with $0,\ell$. For every $\Lambda$ there are $\omega(N_0)\to0$ and $\omega(N_0,\sigma)$ with $\omega(N_0,\sigma)\to0$ as $\sigma\to0$, for all large $\ell$, such that
$$\frac1\ell\,\mathbb E\sup_{\int u'^2\le\Lambda\ell}\bigl|\sigma^{-5/2}M_s(Z)-c^*T_\tau(u)\bigr|\le\omega(N_0)+\omega(N_0,\sigma).$$

*Proof. Step 1 (blocks).* Let $M_J$ be $M_s(Z\cap J)$ between the first and the last zero in the block $J$, and $0$ if there is none. Let $V$ be the number of blocks with a point of $Z$. Then $|M_s(Z)-\sum_JM_J|\le2sV$. For the upper bound join the optimal sets of the blocks. The bins between two of them are gaps of $Z$ and cost at most $s$. For the lower bound add to an optimal set the first and the last point of $Z$ in each block, at most $2V$ points of cost at most $s$ each. By Lemma 5, $\sigma^{-5/2}sV=N^{-1/2}\sqrt\tau V$ has mean at most $C_\Lambda N_0^{-1/2}\ell$.

*Step 2 (constant level).* $M_J\le s(1+N^3/12)$. By scaling $\mathbb E[\sigma^{-5/2}M_J(W-y)|\mathcal F_{t_J}]=\sqrt\tau\,m_N(x)$, $x=(W(t_J)-y)/\sqrt\tau$. So $D_J(y)=\sigma^{-5/2}M_J(W-y)-\sqrt\tau\,m_N(x)$ satisfies (i) and (ii) of Lemma 2 with $B=C_N$. By Lemma 4 it is enough to work on $[0,1]$ with $u\in\mathcal U$ and to let $\tau\to0$. For fixed $\delta$ the bound of Lemma 2 tends to $0$. By Lemma 7 and (3.2), $\sum_J\sqrt\tau m_N$ differs from $c^*T_\tau$ by at most $C\varepsilon_NS_\tau$. Passing from $v_u$ to $u$ in $T_\tau$ costs $C\delta S_\tau$. Bad leaves cost at most $C_N\delta^{-2}\sqrt\tau\to0$.

*Step 3 (from $u$ to $v_u$ in $M_J$).* Let $Z,Z'$ be nonempty closed subsets of a block of length $N\sigma$ whose Hausdorff distance is at most $\eta\sigma$, $\eta\leq1$. Then
$$|M_s(Z)-M_s(Z')|\le C_N\eta s.\tag{4.2}$$
*Proof of (4.2).* $\sum_g|g|^3/12=\frac12\int(t-a_t)(b_t-t)\,dt$, where $a_t,b_t$ are the points of $Z$ next to $t$. If $t$ has distance more than $\eta\sigma$ from $Z$, both factors grow by at most $\eta\sigma$ when $Z$ is replaced by $Z'$. Otherwise one of the new factors is at most $2\eta\sigma$. So the sum grows by at most $C_N\eta s$. The other direction is the same. An optimal $K\subset Z$ has at most $N^3+1$ bins, since one bin costs at most $N^3s/12+s$. Move its points to the nearest points of $Z'$, and the end points to those of $Z'$. Each bin gets longer by at most $2\eta\sigma$. $\square$

Let $J$ lie in a good leaf, $y=v_u$ and $b=2\delta\sqrt\tau$. Let $E_J(y)=\{\inf_J|W-y|\le b\}$. Let $E'_J(y)$ be the event that for some $t\in J$ with $|W(t)-y|\le b$ the path does not take both a value above $y+b$ and one below $y-b$ in $J\cap[t-\eta\sigma,t+\eta\sigma]$. Outside $E'_J(y)$ the zero sets of $W-u$ and of $W-y$ in $J$ are both empty or have Hausdorff distance at most $\eta\sigma$, because $|u-y|\le b$. So with (4.2)
$$\sigma^{-5/2}|M_J(W-u)-M_J(W-y)|\le C_N\sqrt\tau\bigl(\eta1_{E_J(y)}+1_{E'_J(y)}\bigr).$$
$\mathbb P(E_J(y)|\mathcal F_{t_J})\le Ce^{-4|x|}$. And $\mathbb P(E'_J(y)|\mathcal F_{t_J})\le p$ with $p=p(N,\eta,\delta)$, where $\lim_{\eta\to0}\limsup_{\delta\to0}p=0$ uniformly in $x$ and in $N\in[N_0,4N_0)$. *Proof.* Scale to $\tau=1$, $\eta'=\eta/N$. Cut $[0,1]$ into intervals of length $\eta'/4$. At the first time in each of them with $|W-y|\le b$ start again. With probability tending to $1$ as $b\to0$ the path takes values on both sides of $[y-b,y+b]$ within time $\eta'/4$, for all these intervals. The only exception is the end: the probability that $|W-y|\le b$ in $[1-\eta',1]$ is at most $C(\sqrt{\eta'}+b)$. $\square$

Since $E'_J\subset E_J$, $\mathbb P(E'_J|\mathcal F_{t_J})\le C\sqrt pe^{-|x|}$. Use Lemma 2 for the centered indicators of $E_J$ and $E'_J$, and (3.2) for their conditional means. The total error is at most $C_N(\eta+\sqrt p+o(1))S^*_\tau$ as $\tau\to0$. Choose $\eta$, then $\delta$, small for given $N_0$. All bounds hold in $L^4$, by Lemma 3(a). $\square$

## 5. The local limit

A **ground state** of $W$ is a pair $(K_0,c_0)$. $K_0\subset\mathbb R$ is closed, Lebesgue null and unbounded in both directions. $c_0\in H^1_{loc}$ is affine on the gaps of $K_0$ and equals $W$ on $K_0$. For all $p<q$ in $K_0$ and all finite partitions $\pi$ of $[p,q]$
$$\int_p^qc_0'^2+\sum_{g\subset(p,q)}\frac{|g|^3}{12}\le F(\pi).\tag{5.1}$$
With $u_0=c_0+\frac12(t-a)(b-t)$ on each gap $(a,b)$ the left side is $\int_p^qu_0'^2$. So this is the definition in MC, section 4, and by (Q1) there is at most one ground state for almost every $W$. (MC, Theorem 3, shows that $K_0$ is unique too.)

**Lemma 9.** Let $\ell_j\to\infty$ and let $K_j$ be random finite partitions of $[0,\ell_j]$ with $\mathbb EF(K_j)\le\mathbb E\inf F+o(\ell_j)$. Let $\vartheta_j\to\vartheta\ge0$ with $\ell_j/\vartheta_j\in\mathbb N$ and let $t_j$ be uniform on $\vartheta_j\mathbb Z\cap[0,\ell_j)$, independent of everything else. Put $W^\circ=W(t_j+\cdot)-W(t_j)$, $K_j^\circ=K_j-t_j$, $c_j^\circ=c_{K_j}(t_j+\cdot)-W(t_j)$. Extend $W$ to $\mathbb R$. Then the ground state $(K_0,c_0)$ of $W^\circ$ exists almost surely, and in probability $c^\circ_j-c_0(W^\circ)\to0$ locally uniformly and $K_j^\circ\to K_0(W^\circ)$ as closed sets.

*Proof. Tightness.* $\mathbb EF(K_j)\le C\ell_j$. So the energy of $c_j^\circ$ on $[-R,R]$ has mean at most $CR$. A place in a bin of length at least $R$ has frequency $\sum_{L\ge R}L/\ell_j\le12F(K_j)/(R^2\ell_j)$. So $[R,2R]$ and $[-2R,-R]$ contain knots with probability at least $1-C/R^2$. At a knot $c_j^\circ=W^\circ$. So $(W^\circ,c_j^\circ,K_j^\circ)$ is tight, with local uniform and weak $H^1_{loc}$ convergence for the curves.

*Limits.* $W^\circ$ is a two-sided Brownian motion. Let $(W,c,K)$ be a limit in law along a subsequence, realized with almost sure convergence. $K$ is unbounded in both directions, $c=W$ on $K$, and $c$ is affine on the gaps. By (Q5) $K$ is null. Let $p<q$ in $K$ and let knots $p_j\to p$, $q_j\to q$. The cost of $K_j^\circ$ on $[p_j,q_j]$ has lower limit at least the left side of (5.1), by weak lower semicontinuity and since each gap is a limit of bins. Suppose (5.1) fails with positive probability. Then there are $\delta,R>0$ such that for large $j$, with probability at least $\delta$, two knots of $K^\circ_j$ in $[-R,R]$ allow a finite partition between them that is cheaper by $\delta$. So the mean number of such places is at least $\delta\ell_j/\vartheta_j$, or the mean length of their set is at least $\delta\ell_j$ if $\vartheta_j\to0$. Choose places with disjoint windows of length $2R$. At least $c\delta\ell_j/(R+\vartheta_j)$ of them exist in the mean, and the improvements add up. This contradicts the assumption on $K_j$.

*Identification.* Every limit is $(W,c_0(W),K_0(W))$ by uniqueness. The first component has the same law for all $j$. So convergence in law of the triple implies convergence in probability to the function of $W^\circ$. $\square$

$c_0$ and $K_0$ are functions of $W$ that commute with shifts. So $X_0=W-c_0$ is stationary.

## 6. Proof of Theorem P

Put $t(\tau_0)=\mathbb E\,\tau_0^{-1/2}h(X_0(0)/\sqrt{\tau_0})$.

Let $s\le1$ and $\ell\in\mathbb N$. Let $K_0^\ell$ be a near-minimizer of $F$ and $K_s^\ell$ one of $F+s|K|$ on $[0,\ell]$, both within $1$. Let $c$ be either chord curve. Comparison with unit bins gives $\int c'^2\le\sum_{i\le\ell}(\frac1{12}+(W(i)-W(i-1))^2+s)+1\le4\ell$ outside an event of probability $\to0$ as $\ell\to\infty$. On this event use (2.2) and $T_{\tau}\le\ell\tau^{-1/2}$. By Lemma 1 and (Q2)
$$\limsup_{\ell}\frac{\mathbb EM_s(Z(W-c_{K_s^\ell}))}{\ell}\le P(s)-C\le\liminf_\ell\frac{\mathbb EM_s(Z(W-c_{K_0^\ell}))}\ell .$$
By Lemma 8 and Lemma 5, for both curves,
$$\limsup_\ell\frac1\ell\,\mathbb E\bigl|\sigma^{-5/2}M_s(Z(W-c))-c^*T_{\tau_0}(c)\bigr|\le\omega(N_0)+\omega(N_0,\sigma)+C\tau_0^{1/20}.$$
Finally $\ell^{-1}\mathbb ET_{\tau_0}(c)=\tau_0^{-1/2}\mathbb Eh((W-c)(t^*)/\sqrt{\tau_0})$ with $t^*$ uniform on the block starts. By (2.2) and Lemma 1(a), $F(K_s^\ell)\le\inf F+3s(\ell/\sigma+1)+2$. So Lemma 9 applies to both curves if $s\to0$ and $\ell\to\infty$ fast enough. $h$ is bounded and continuous. Hence $\ell^{-1}\mathbb ET_{\tau_0}(c)\to t(\tau_0)$. Therefore
$$\limsup_{s\to0}\bigl|s^{-5/6}(P(s)-C)-c^*t(\tau_0)\bigr|\le\omega(N_0)+C\tau_0^{1/20}.$$
The first term in the bars does not depend on $\tau_0$ or $N_0$. Let $N_0\to\infty$ and $\tau_0\to0$. So $s^{-5/6}(P(s)-C)$ and $t(\tau_0)$ converge, and
$$c_P=c^*\lim_{\tau_0\to0}t(\tau_0).$$
$c_P>0$ by (Q3). $\square$

**The formula $c_P=c^*\kappa_{\rm bin}$.** MC defines $\kappa_{\rm bin}=\lim_{a\to0}\mathbb E\rho_a(W(0)-u_0(0))$ for smooth symmetric densities $\rho$ with compact support. Since then $\mathbb P(|W(0)-u_0(0)|\le ma)\le C(m+1)a$, the same limit holds for the kernel $h$. So we must compare $u_0$ with $c_0$.

$W-u_0$ and $W-c_0$ have the same zero set $K_0$. If $W=u_0$ at a point $x$ inside a gap, then $K_0\cup\{x\}$ has the same cost as $K_0$. It would be a second ground state. If $W=c_0$ at $x$, adding $x$ would lower the cost strictly. So neither occurs. Use Lemma 8 and Lemma 5 for $u=u_0$ and $u=c_0$ on $[0,\ell]$. Both have finite mean energy per unit length, and by the ergodic theorem energy at most $\Lambda\ell$ with probability tending to $1$. $M_s$ is the same for both. So $c^*|t(\tau_0)-\mathbb E\tau_0^{-1/2}h((W-u_0)(0)/\sqrt{\tau_0})|\le\omega(N_0)+C\tau_0^{1/20}$. $\square$

## 7. The structure of the free optimum

From here to section 9 the aim is Theorem H. The mechanism is different. Clusters of small bins do not matter. The cost comes from isolated knots with a kink, where $W$ has a local extremum that the mesh misses.

**Slopes.** Let $s_0=c_0'$. Exact minimizers on the mesh satisfy $|s_{i+1}-s_i|\le\frac12(L_i+L_{i+1})$ (mesh-excess.md, Lemma 3, also for $\varepsilon=0$). They satisfy the condition of Lemma 9, since $\varphi(r)\to C$. So $s_0$ has locally bounded variation, and $c_0$ is locally Lipschitz. For $p\in K_0$ the *kink* is $\kappa_p=s_0(p+)-s_0(p-)$. At points off $K_0$ it is $0$.

**Lemma 10 (cone points).** Almost surely the following holds for all $p\in\mathbb R$ and $C,\delta>0$. If $W(t)\le W(p)+C|t-p|$ for $|t-p|\le\delta$, then $W(t)\le W(p)-|t-p|^{0.6}$ for all $t$ near $p$. In particular $p$ is a strict local maximum of $W$. The same holds for $-W$.

*Proof.* It is enough to take $p\in[0,1]$ and rational $C,\delta$. Let $h=2^{-j}$, $\nu=h^3$. We bound the probability that some $p$ in the cell $[e,e+\nu]$ satisfies the condition and $W(p+x)>W(p)-x^{0.6}$ for some $x\in[h,2h]$. Outside an event of very small probability $W$ oscillates by at most $\nu^{0.49}$ on all cells. Then $W(t)\le W(e)+C|t-e|+2\nu^{0.49}$ for $|t-e|\le\delta/2$, and at some $t-e\in[h/2,3h]$ the path is within $y_0=Ch^{0.6}$ of this barrier. The left side has probability at most $C_\delta\nu^{0.49}$. On the right side the path must stay below the barrier up to time $h/2$, with probability at most $C\nu^{0.49}h^{-1/2}$. After its first later visit within $y_0$ of the barrier it must stay below it up to $\delta/2$. By the strong Markov property this costs a factor $C_\delta h^{0.6}$. The two sides are independent. There are $\nu^{-1}$ cells. The sum is at most $C\nu^{-0.02}h^{0.1}=Ch^{0.04}$, which is summable over $j$. The case $x<0$ is the same. $\square$

**Lemma 11 (kinks are extrema).** Almost surely, if $p\in K_0$ and $\kappa_p\ne0$, then $p$ is an isolated point of $K_0$. If $\kappa_p>0$ then $W(t)\le W(p)-|t-p|^{0.6}$ near $p$. If $\kappa_p<0$ this holds for $-W$.

*Proof.* Let $\kappa=\kappa_p>0$. Adding a linear function to $W$ changes both sides of (5.1) by the same number. So let $s_0(p\pm)=\pm\kappa/2$. We show $W(t)-W(p)\le C_1|t-p|$ near $p$. Suppose there are $t=p+u\to p$ with $x=W(t)-W(p)>C_1|u|$. Put $\rho=40x/\kappa$. Let $q^+$ be the first point of $K_0$ with $q^+\ge p+\rho$, and $q^-$ the last one with $q^-\le p-\rho$. Let $a^\pm=|q^\pm-p|$ and let $s^\pm$ be the slopes of the chords from $p$ to $q^\pm$. If $K_0$ accumulates at $p$ from the right, then $a^+\to0$ and $s^+\to\kappa/2$. If not, $(p,q^+)$ is a gap for small $x$ and $s^+=\kappa/2$. The left side is the same.

Replace all points of $K_0$ in $(q^-,q^+)$ by $t$. The old squares are at least $(s^-)^2a^-+(s^+)^2a^+$. By the identity in mesh-excess.md, Lemma 8, the new squares minus this number are
$$-2\kappa'x+\kappa'(s^++s^-)u+\frac{z_1^2}{a^-+u}+\frac{z_2^2}{a^+-u},\qquad\kappa'=s^+-s^-\to\kappa,\quad|z_i|\le x+\kappa|u|,$$
for large $C_1$ and small $x$. Since $a^\pm\ge\rho$ this is at most $-1.8\kappa x+o(x)$. *Cubes.* On a side with accumulation the last old gap starts before $p+\rho$. So the cubes grow by at most $C(\rho+|u|)(a^\pm+2\rho)^2=o(x)$. On a side with a gap they grow by at most $|u|(a^\pm+1)^2\le(x/C_1)(a^\pm+1)^2\le\frac14\kappa x$ for large $C_1$. So the total falls, against (5.1).

So $p$ is a cone point, and Lemma 10 gives the claim on $W$. If points $t\in K_0$ tended to $p$, then $|W(t)-W(p)|=|c_0(t)-c_0(p)|\le C|t-p|$, against $|W(t)-W(p)|\ge|t-p|^{0.6}$. $\square$

**Lemma 12 (no flat isolated knots).** Almost surely $\kappa_p\ne0$ at every isolated point $p$ of $K_0$.

*Proof.* Let $p$ be isolated with $\kappa_p=0$, with neighbours $p^-<p<p^+$ in $K_0$. The three points of the graph lie on one line $\lambda$. In $(p^-,p^+)$ the function $W-\lambda$ is $0$ only at $p$. Another zero could be added as a knot, with the same squares and smaller cubes. So $W-\lambda$ has one sign on each side of $p$.

*Different signs.* Let $W-\lambda$ be positive on the right and negative on the left. For an integer $C$ above the size of the slope of $\lambda$, $W(t)+Ct$ is larger than at $p$ on the right, and smaller on the left, near $p$. So $p$ is a point of increase of a Brownian motion with drift $C$. Almost surely there is none, for all integers $C$ at once. The other case is the same for $-W$.

*Same signs.* Let both be negative, the other case is the same. Fix a rational interval $Q\ni p$ with $K_0\cap\bar Q=\{p\}$, a smooth $\psi$ with support in $Q$ and $\psi=1$ on a rational interval $Q'\ni p$, and a rational $\varepsilon>0$ with $p-p^-,p^+-p\ge\varepsilon$. One $\psi$ is fixed for each pair $(Q,Q')$, so there are countably many choices. Write $W=W^\perp+G\psi$ with $G=\int\psi'dW/\int\psi'^2$, a Gaussian variable that is independent of $W^\perp$. For fixed $W^\perp$ let $W^g=W^\perp+g\psi$. For coalescence points $a<b$ on both sides of $Q$, whose positions do not depend on $g$, let $\Gamma$ be the set of $g$ for which $a,b\in K_0(W^g)$ and the described case occurs for $W^g$ with the given $Q,Q',\varepsilon$. We show that $\Gamma$ has measure $0$ for almost every $W^\perp$. There are countably many pairs $(a,b)$, so this suffices.

Let $V(g)$ be the infimum of $F$ over the finite partitions of $[a,b]$ for $W^g$. For $g\in\Gamma$ it is the cost of $K_0(W^g)$ on $[a,b]$.

(1) *If $g\in\Gamma$ and $h>0$, then $V(g-h)\le V(g)+\frac2\varepsilon h^2$.* Use the same knots. Only the height at $p$ changes, by $-h$. The linear term is $2\kappa_ph=0$ and the square term is $h^2(\frac1{p-p^-}+\frac1{p^+-p})$.

(2) *If $g\in\Gamma$, then $V(g+h)\le V(g)-\frac{\varepsilon^2}8b(h)$ for small $h>0$*, where $b(h)$ is the first $x>0$ with $W^g(p+x)-\lambda(p+x)=-h$. Indeed $W^{g+h}$ hits $\lambda$ at $p+b(h)$, and also at a point on the left of $p$. Use these two knots in place of $p$. The squares stay the same. The cubes fall by at least $\frac{\varepsilon^2}8b(h)$ for small $h$.

(3) *For a constant $C_0$ and almost every path every $p$ has arbitrarily small $x>0$ with $\sup_{0\le v\le x}|W(p+v)-W(p)|<C_0\sqrt x$.* Suppose this fails at some $p\in[0,1]$ for all $x\le x_0$. Let $Y_i$ be $2^i$ times the oscillation of $W$ on $[p+4^{-i-1},p+4^{-i}]$. Then $\sum_{i\ge j}2^{-(i-j)}Y_i\ge C_0$ for all $j\ge j_0$. Sum over $j_0\le j\le J$: $2\sum_{i\le J}Y_i+2\sum_{i>J}2^{J-i}Y_i\ge C_0(J-j_0)$. For $p$ in a cell $[e,e+\nu]$ with $\nu=4^{-2J}$ one may use $e$ in place of $p$, up to constants. There the $Y_i$ are independent with uniform Gaussian tails. So the probability is at most $(Ke^{-cC_0})^{J-j_0}$, which is less than $4^{-3J}$ for large $C_0$ and $J$. There are $4^{2J}$ cells.

Now let $g\in\Gamma$ be a density point of $\Gamma$. By (3) there are $x_j\to0$ such that $W^g$ moves by less than $C_0\sqrt{x_j}$ on $[p,p+x_j]$. The slope of $\lambda$ does not matter for small $x_j$. With $h_j=2C_0\sqrt{x_j}$ we get $b(h_j)\ge x_j=h_j^2/4C_0^2$. Fix $n$. For large $j$ there are $g=g_0<g_1<\dots<g_n=g'$ in $\Gamma$ with $g'\in[g+h_j,g+2h_j]$ and $g_{i+1}-g_i\le4h_j/n$. By (1) $V(g)-V(g')\le n\cdot\frac2\varepsilon(4h_j/n)^2=32h_j^2/(\varepsilon n)$. By (2), since $b$ is monotone, $V(g)-V(g')\ge\frac{\varepsilon^2}8b(h_j)\ge\varepsilon^2h_j^2/(32C_0^2)$. For large $n$ this is a contradiction. So $\Gamma$ has no density point. $\square$

So every point of $K_0$ is either isolated, with a kink, at a strict local extremum of $W$, or it is an accumulation point without a kink. Let $\mathcal K$ be the set of the isolated points and
$$\beta=\mathbb E\sum_{p\in\mathcal K\cap[0,1)}|\kappa_p| .$$
$\beta\le1$. Indeed $|\kappa_p|\le\frac12(p^+-p^-)$, since dropping $p$ must not lower the cost, and each gap occurs in at most two of these lengths.

**Lemma 13 (the path at an extremum).** Let $R$ be a two-sided Bessel process of dimension 3 with $R(0)=0$, and $U$ uniform on $[0,1]$, independent. For a rational interval $Q$ let $\theta$ be the place of the maximum of $W$ on $Q$. As $r\to\infty$
$$\bigl(\sqrt r(W(\theta)-W(\theta+\tfrac\cdot r)),\ \{r\theta\}\bigr)\to(R,U)\quad\text{in law, jointly with every bounded }\sigma(W)\text{-measurable }Y,$$
and $Y$ is independent of $(R,U)$ in the limit. Also $\lim_{\rho\to\infty}\limsup_r\mathbb P(\min_{\rho/r\le|x|\le\delta}(W(\theta)-W(\theta+x))\le yr^{-1/2})=0$ for each $y$ and small $\delta$ on $\{(\theta-\delta,\theta+\delta)\subset Q\}$.

*Proof.* By Denisov's theorem the two sides of $\theta$ are independent Brownian meanders, given $\theta$. A meander is a Bessel process of dimension 3 with a density that depends on its end value only. Let $\mathcal A_\delta$ be generated by $\theta$, $W(\theta)$ and $W$ outside $(\theta-\delta,\theta+\delta)$. Given $\mathcal A_\delta$, the path inside consists of two Bessel bridges from $0$. Scaled by $r$ they converge to $R$, for every end value. The last claim holds for these bridges too. The $\sigma$-fields $\mathcal A_\delta$ generate $\sigma(W)$ as $\delta\to0$, so $Y$ may be taken $\mathcal A_\delta$-measurable. For an integer $m\ne0$, $\mathbb E[Ye^{2\pi imr\theta}\mathbb E(\Phi|\mathcal A_\delta)]\to\mathbb E\Phi(R)\cdot\lim\mathbb E[Ye^{2\pi imr\theta}]=0$, by the lemma of Riemann and Lebesgue, since $\theta$ has a density. $\square$

Every $p\in\mathcal K$ with $\kappa_p>0$ is $\theta_Q$ for some rational $Q$, and with $\kappa_p<0$ the same for $-W$. So Lemma 13 applies to it, with $Y$ any bounded function of $W$ that contains the indicator $\{\theta_Q\in\mathcal K\}$. Let
$$\gamma=\mathbb E\min_{n\in\mathbb Z}R(n-U)<\infty .$$

## 8. Theorem H, lower half

Let $K_r$ be the minimizer of $F$ on $[0,\ell]$ with knots in $\frac1r\mathbb Z$, $\ell\in\frac1r\mathbb N$, $\ell\ge r$. By Lemma 9 with $\vartheta_j=1/r$ it is near $K_0(W)$ around most places. $W$ is extended to $\mathbb R$.

**Lemma 14 (gain at a kink).** Let $p\in\mathcal K$ with $\kappa=\kappa_p>0$ and neighbours $p^\pm$ in $K_0$. For every $\zeta'>0$ there is $\zeta>0$, depending on $p$ and the path, with the following property. Let $K$ be a partition whose knots in $(p^--\zeta,p^++\zeta)$ lie within $\zeta$ of $p^-$, $p$ or $p^+$. Let $k_1\le\dots\le k_m$, $m\ge1$, be those near $p$. Let there be knots near $p^-$ and near $p^+$. If $k_1,\dots,k_m$ are replaced by $p$, the cost falls by at least $2(\kappa-\zeta')\max(W(p)-W(k_1),W(p)-W(k_m))$.

*Proof.* Let $A$ and $B$ be the knots before $k_1$ and after $k_m$. Put $y=W(p)-W(k_1)$, $y'=W(p)-W(k_m)$, $d=\max_j|k_j-p|$, attained at $k_1$ or $k_m$. Let $s_l,s_r$ be the slopes from $A$ to $p$ and from $p$ to $B$. They are near $s_0(p\pm)$ for small $\zeta$. The old cost of the two bins next to the cluster is at least $N-2s_ly+2s_ry'-Cd$, where $N$ is the new cost of $[A,p]$ and $[p,B]$. If $m\ge2$, the cluster costs at least $(y-y')^2/2d$ more. So the gain is at least
$$2s_ry'-2s_ly+\frac{(y-y')^2}{2d}-Cd\ \ge\ 2(s_r-s_l)y-C'd,$$
since $2|s_r||y'-y|\le(y-y')^2/2d+2s_r^2d$. The same holds with $y'$ in place of $y$. By Lemma 10 the larger one of $y,y'$ is at least $d^{0.6}$, so $C'd\le C'd^{0.4}\max(y,y')$. $\square$

*Proof of the lower half.* Fix $\varepsilon>0$ and let $\mathcal K_\varepsilon\subset\mathcal K$ be the points with $|\kappa_p|\ge\varepsilon$ and $p^\pm$ at distances in $[\varepsilon,1/\varepsilon]$. Fix $\zeta'$ and a small $\zeta$. Call $p\in\mathcal K_\varepsilon$ *regular* if the property of Lemma 14 holds for this $\zeta$ and $K_r$ satisfies its assumptions. By Lemma 9 the mean number of points of $\mathcal K_\varepsilon$ that are not regular, per unit length, tends to a limit $e(\zeta)$ as $r\to\infty$ along any sequence, and $e(\zeta)\to0$ as $\zeta\to0$.

Replace the clusters of $K_r$ at all regular $p\in[1,\ell-1]$ by $p$, one after the other. The assumptions of Lemma 14 stay true, since a replaced knot moves by at most $\zeta$. All knots of $K_r$ are in the mesh. So the gain at $p$ is at least $2(|\kappa_p|-\zeta')a_p$, where $a_p$ is the least distance in height between $W(p)$ and $W$ on the mesh points within $\zeta$ of $p$. The result is a free partition. Hence
$$\mathbb EF(K_r)-\mathbb E\inf F\ge\mathbb E\sum_{p\text{ regular}}2(|\kappa_p|-\zeta')a_p .$$
Let $\ell\to\infty$ fast enough with $r$, use a random mesh point as origin and Lemma 13, with the mesh $\frac1r\mathbb Z$. By Fatou's lemma
$$\liminf_r\sqrt r(\varphi(r)-C)\ge2\gamma\,\mathbb E\sum_{p\in\mathcal K_\varepsilon\cap[0,1)}(|\kappa_p|-\zeta')-Ce'(\zeta),\qquad e'(\zeta)\to0 .$$
(Truncate $\sqrt ra_p$ at a large number before removing the points that are not regular.) Let $\zeta\to0$, $\zeta'\to0$, then $\varepsilon\to0$. $\square$

## 9. Theorem H, upper half

**Changes to section 4 of mesh-excess.md.** That section has $\varepsilon=\frac1{2r}$ and $\ell\in[\sqrt r,4\sqrt r]$. Here $\varepsilon=\epsilon_0/r$ with a fixed $\epsilon_0\in(0,1]$, and $\ell=u\lceil r\rceil$. The proof stays the same with constants $K(\epsilon_0)$.

* Lemma 3 gives $L_iL_{i+1}\ge\sqrt{2\epsilon_0}\,r^{-1/2}$, and (4.1) becomes $L_i\ge\sqrt{2\epsilon_0}\,r^{-5/8}$, $|s_i|\le K(\epsilon_0)r^{11/32}$. Lemma 8 holds with $K(\epsilon_0)$.
* There are at most $Kr^2$ cells and $(\mathbb EQ^2)^{1/2}\le Kr^3$. For $K_1\ge50$ still $\mathbb P(\mathcal G^c)\le Kr^{-20}$. The bad events then contribute at most $Kr^{-4}$. The range $\theta\le r^{-4}$ becomes $\theta\le r^{-7}$.
* By Lemma 4 and Lemma 5 there, $\ell\varphi(r)\le f(0)$ and $f(1)\le\ell\varphi(qr)+K+K\sqrt{\epsilon_0}\,\ell r^{-1/2}$. Now $K/\ell=O(r^{-1})$.

Steps 5 to 7 there bound each scale $m$ separately. So with $f(\theta)=\mathbb EV(W;S_\theta)$, $-f'(\theta)=\sum_c\mathbb EG_c$ and $m(c)$ the index of the wildest level at the cell $c$,
$$\frac{\sqrt r}\ell\sum_c\mathbb EG_c\le K(\epsilon_0)\Bigl(1+\frac{r^{-1/8}}\theta\Bigr)+o(1),\qquad
\frac{\sqrt r}\ell\sum_c\mathbb E[G_c;\,m(c)\ge m_0\text{ or }\mathcal G^c]\le\omega_{\epsilon_0}(m_0)+\frac{K(\epsilon_0)r^{-1/8}}\theta+o(1)\tag{9.1}$$
for $\theta\ge r^{-7}$, with $\omega_{\epsilon_0}(m_0)\to0$ as $m_0\to\infty$. The second bound is the tail of the series $\sum p_mn_{m+1}^2\rho_{m+2}^2$.

Choose $q=q_r\to\infty$ so fast that $\sqrt r(\varphi(q_rr)-C)\to0$, and that the maximum over the fine points in a cell may be replaced by the maximum over the cell in all limits below. Let $\theta_0>0$. By (9.1)
$$\limsup_r\sqrt r(\varphi(r)-C)\le K\sqrt{\epsilon_0}+K(\epsilon_0)\theta_0+\int_{\theta_0}^1\limsup_r\frac{\sqrt r}\ell\sum_c\mathbb EG_c\,d\theta .\tag{9.2}$$
The interchange is Fatou's lemma with the bounded majorant from (9.1).

**Fix $\theta\in[\theta_0,1]$.** $G_c$ does not depend on whether $c\in S_\theta$. This event has probability $\theta$ and is independent of $G_c$. So $\sum_c\mathbb EG_c=\frac1\theta\mathbb E\sum_{c\in S}G_c$ with $S=S_\theta$. For $c\in S$, $G_c=V(W;S\setminus c)-V(W;S)$. It is $0$ unless the optimal partition $P=P(W;S)$ has a knot inside $c$. On $\mathcal G$ there is then only one knot $k_i$ near $c$. Split the sum over $c\in S$ into three parts.

*Part 1: $m(c)\ge m_0$ or $\mathcal G^c$.* At most $\omega_{\epsilon_0}(m_0)/\theta$ in the limit, by (9.1).

*Part 2: $m(c)<m_0$ and $\lambda_i=L_i+L_{i+1}<\varepsilon$.* On this part $W$ oscillates by at most $K(m_0)r^{-1/2}$ on $c$. Move $k_i$ to an end of $c$. By Lemma 8 of mesh-excess.md $G_c\le K(m_0,\epsilon_0)\lambda_ir^{-1/2}$. The chord curve of $P$ has a zero of $W-c_P$ at each knot, and energy at most $4\ell$ with high probability. For $w=4^{-k}$ an interval of the grid $w\mathbb Z$ contains at most $6$ knots with $\lambda_i\ge w$. So by Lemma 5
$$\mathbb E\sum_{\lambda_i<\varepsilon}\lambda_i\le\sum_{w=4^{-k}\leq\varepsilon}4w\cdot6\cdot Cw^{-1/2}\ell\le C\varepsilon^{1/2}\ell .$$
Part 2 is at most $K(m_0,\epsilon_0)\varepsilon^{1/2}/\theta$ in the limit.

*Part 3: $m(c)<m_0$, on $\mathcal G$, and $\lambda_i\ge\varepsilon$.* Again $G_c\le K\lambda_ir^{-1/2}$. A unit interval has at most $C/\varepsilon$ such knots, and $\sum L^3$ has bounded mean per unit length. So $\sqrt r$ times this part is uniformly integrable over a random unit window, and limits in probability suffice. $\mathbb EF(P)\le f(0)\le(C+o(1))\ell$, by (9.1) and the bound for $f(1)$. So Lemma 9 applies: around a random mesh point $P\to K_0(W)$. $S$ is independent of $W$.

One of the two bins at $k_i$ is at least $\varepsilon/2$ long. So in the limit $k_i$ is near an end $p\in K_0$ of a gap of length at least $\varepsilon/2$. There are finitely many such $p$ in a window.

* *$p$ is an accumulation point of $K_0$*, say from the right. By Lemma 11 $\kappa_p=0$. All bins of $P$ in $(k_i,p+\delta_1)$ have length at most $\delta_1+o(1)$. By Lemma 3 the slopes of $P$ vary by at most $2\delta_1+o(1)$ in $(k_i,p+\delta_1)$. The mean slopes there and on the left converge to those of $c_0$. So $|\kappa_i|\le|\kappa_p|+C\delta_1+o(1)$ for every small $\delta_1$, that is $\kappa_i\to0$. Lemma 3 at $k_{i+1}$ gives $L_{i+1}L_{i+2}\ge\sqrt{2\epsilon_0}r^{-1/2}$, and $L_{i+2}\to0$. So $\sqrt rL_{i+1}\to\infty$. Move $k_i$ to an end of $c$, with a change $x$ of height, $|x|\le K(m_0)r^{-1/2}$. The cost grows by at most $2|\kappa_ix|+Cx^2(\frac1\varepsilon+\frac1{L_{i+1}})+Kr^{-5/8}=o(r^{-1/2})$.
* *$p$ is isolated.* By Lemmas 11 and 12 $\kappa_p\ne0$, say $\kappa_p>0$, and $W(t)\le W(p)-|t-p|^{0.6}$ near $p$. Let $k_1,\dots,k_m$ be the knots of $P$ near $p$ and $d=\max|k_j-p|$. There is a mesh point $t_0$ with $|t_0-p|\le\rho/r$ and $W(p)-W(t_0)\le Yr^{-1/2}$, $Y$ tight. Replace the knots near $p$ by $t_0$. By the proof of Lemma 14 and optimality $\kappa_pd^{0.6}\le CYr^{-1/2}+Cr^{-1}\rho$. So $d\le K_Yr^{-5/6}$. Different knots have distance at least $\sqrt{2\epsilon_0}r^{-5/8}$. So $m=1$ with probability tending to $1$. Both bins at $k_i$ tend to the gaps next to $p$, and $\kappa_i\to\kappa_p$.

 For a set $S$ of cells let $M_S$ be the maximum of $W$ over the allowed points within $\rho/r$ of $p$, and $c^*$ the cell in which it is attained, if it is in the interior of a cell of $S$. Moving $k_i$ to the best allowed point for $S\setminus c$ gives
 $$G_c\le2\kappa_p\bigl(M_S-M_{S\setminus c}\bigr)+o(r^{-1/2}).$$
 This is $o(r^{-1/2})$ if $c\ne c^*$.

So by Lemma 13 part 3 has upper limit at most
$$\frac1\theta\,\mathbb E\sum_{p\in\mathcal K\cap[0,1)}2|\kappa_p|\cdot\mathbb E\bigl[(m_{S\setminus c^*}-m_S)1_{c^*\in S}\bigr]=2\beta g(\theta),\qquad g(\theta)=\sum_c\mathbb E\bigl[m_{S\setminus c}-m_{S\cup c}\bigr].$$
Here $m_S$ is the minimum of $R$ over the lattice $\mathbb Z-U$ and over the cells of the lattice that are in $S$. Each cell is in $S$ with probability $\theta$. ($\rho\to\infty$ is allowed by the last claim of Lemma 13.)

**The integral of $g$.** Let $\gamma(\theta)=\mathbb Em_{S_\theta}$. For finitely many cells $-\gamma'(\theta)=g(\theta)$, since $\gamma$ is a polynomial. The sum over all cells is dominated by $\sum_c\mathbb E(m_\emptyset-\min_cR)^+<\infty$. So $\int_0^1g=\gamma(0)-\gamma(1)=\gamma-0$.

**Conclusion.** Insert the three parts in (9.2). First $\varepsilon\to0$, then $m_0\to\infty$, then $\theta_0\to0$, then $\epsilon_0\to0$:
$$\limsup_r\sqrt r(\varphi(r)-C)\le2\beta\int_0^1g(\theta)\,d\theta=2\gamma\beta .$$
With section 8, $c_H=2\gamma\beta$. $c_H>0$ by (Q3), so $\beta>0$. $\square$

## 10. Numbers

These are checks, not proofs. One core, a few seconds each. The scripts were small and are not kept.

*The sandwich.* 12 random paths of length 6, linear between 256 points per unit, three prices. $K_0$ and $K_s$ are the optima over mesh knots, and $Z$ is the exact zero set. Two path by path statements were tested, from which Lemma 1 follows. The best thinned set $K\subset Z(W-c_{K_0})$ costs at most $F(K_0)+M_s$. And $F(Z(W-c_{K_s}))+M_s\le F(K_s)+s|K_s|$. Both held in all 36 cases. Example with $s=0.01$: the priced optimum is $0.146$ above $F(K_0)$, and $M_s$ is $0.153$ for the curve of $K_0$ and $0.150$ for that of $K_s$. The minima are over mesh knots only, so $0.146$ is not the exact excess over the free infimum.

*The constant $c^*$.* The zero set was simulated from its gaps, whose number longer than $x$ per unit of local time is Poisson with mean $\sqrt{2/\pi x}$. Gaps below a cutoff were replaced by their mean. 20 runs of local time 2000. $c^*=1.571(5),1.564(6),1.565(5),1.562(5)$ for cutoffs $0.03,0.01,0.003,0.001$. The number of bins per unit of local time was $1.302$ at the smallest cutoff. By scaling it must be $\frac56c^*=1.302$.

*$c_P$.* With $\kappa_{\rm bin}\approx0.52\pm0.04$ ([local-model.md](local-model.md)) this gives $c_P\approx0.81\pm0.06$. The table in bin-budget.md, section 8, has $0.88$ to $0.97$ for $s$ between $0.001$ and $0.1$, and the second estimate falls from $0.94$ to $0.91$ for the smallest prices. The value $0.95$ guessed there is above the prediction. The mesh must be finer than $s^{4/3}$ for a fair test. This excludes $s\le0.001$ in that table. So the data neither confirm nor refute the number.

*$c_H$.* The values $\beta(r)=0.294,0.269,0.246,0.227$ for $r=16,64,256,1024$ (menu-plan.md) fit $0.129+0.233\,r^{-1/8}$ with errors below $0.0006$. The exponent $\frac18$ is what heuristics give: on a mesh of width $1/r$ small bins stop at length $r^{-1/4}$, and the clusters cost $r^{-5/8}$. With exponent $\frac15$ the intercept is $0.177$. With $\gamma\approx0.583$ (a simulation gave $0.585(2)$) this gives $c_H\approx0.15$ for exponent $\frac18$, and $0.21$ for $\frac15$. The measured $c(r)$ is $0.194$ at $r=1024$ (menu-plan.md) and between $0.11$ and $0.17$ at $r=16384$ (kinks.txt, ten paths, large errors). So the slow convergence has an explanation. The value is rough.

## 11. Attempts that failed

* **A soft renormalization inequality.** $F(s)\le F(s')(1+\text{small})$ with $F(s)=s^{-5/6}(P(s)-C)$ needs a comparison of two prices along one curve. The free curve and the priced curve are different, and there is no a priori bound for the difference. Lemma 1 avoids this, because each bound uses its own curve.
* **Local problem along the parabolic curve $u$.** Adding the zeros of $W-u_s$ as knots does not lower the cost at all. The gain appears only if the heights also move to the chord. With the chord curve this is automatic.
* **Upper bound of the lower-order terms by dropping a bias term.** Thinning $K_0$ costs $|B|^3/12-\int_B(u_0'-\bar u_0')^2$. It is not clear at first that the last term may be replaced by $\sum|g|^3/12$. It may, by the inequality of Cauchy and Schwarz.
* **Truncating the peaks of $W$ to the mesh level.** The path stays the same on the mesh, and the free optimum of the new path is a lower bound for the mesh optimum. But then knots in the truncated parts must be moved back, at a cost that is hard to control for tiny bins. It is simpler to improve $K_r$ itself (section 8).
* **Rounding the knots of the free optimum, for the upper half of H.** For knots with small bins this loses a factor $\sqrt{\log r}$, since the knots could sit in wild cells. The interpolation over random cells in mesh-excess.md is still needed there.
* **Counting flat isolated knots.** The expected number of cells that look like a flat isolated knot does not tend to $0$. So a first moment bound cannot prove Lemma 12. The proof varies the height of the path instead.

## 12. Check of the proof

Points where I tried to break it.

* **Is the sandwich circular?** No. Lemma 1 holds for each path. The curve in (a) knows nothing about $s$. The curve in (b) depends on $s$, and only its energy and its local limit are used.
* **Dependence of the curve on the whole path.** Lemmas 2 to 5 are uniform over all curves of bounded energy. The union bound is over deterministic lists. The levels are bounded only for active leaves, and only these are listed. The random size $S^*_\tau$ of the square function is handled by dyadic ranges.
* **Circularity in Lemma 3.** The bound at $\tau/4$ uses $S_w$ for $w\ge\tau$ and $S_{\tau/4}$ with a factor $C\tau^{1/20}$, which is absorbed for small $\tau$. $S_{\tau/4}\le2\tau^{-1/2}$ is finite, so this is allowed.
* **Small bins at all scales.** In P they are inside $M_s$ and $c^*$. In Lemma 4 the energy may concentrate. Hölder's inequality with fourth moments gives the factor $2^{-i/2}$.
* **Order of limits in P.** First $\ell\to\infty$, then $s\to0$ for fixed $N_0,\tau_0$, then $N_0\to\infty$, $\tau_0\to0$. $\omega(N_0)$ does not depend on $\tau_0$.
* **$Z$ may be larger than $K_s$ or not null.** The proof of Lemma 1(b) does not need that $Z$ is null.
* **Ties at block ends.** A zero of $W-u$ at a grid point belongs to two blocks. This changes $M_s$ by no more than Step 1 allows.
* **The chord curve against the parabolic curve.** Only for the formula with $\kappa_{\rm bin}$ are both needed. They have the same zero set.
* **Sign of the kink.** $\kappa_p>0$ means that $c_0$ has a corner that points down. A greater height at $p$ lowers the cost. So $W$ must have a maximum there. In the example of mesh-excess.md, section 5, $W$ touches down between two excursions. There $\kappa_p<0$ and $W$ has a minimum.
* **Lemma 11 at a point with accumulation on one side and a gap on the other.** The cubes on the gap side grow by order $|u|$, not $o(x)$. This is why $C_1$ must be large.
* **Lemma 12, the density argument.** (1) is used at $g_{i+1}$ and leads to $g_i$. Both are in $\Gamma$. (2) is used only at $g$, with $h=g'-g$. The points $a,b$ do not change with $g$, because $\psi$ vanishes near them.
* **The range between $\rho/r$ and $r^{-5/6}$.** The bound $|t-p|^{0.6}$ says nothing about heights of order $r^{-1/2}$ there. The last claim of Lemma 13 covers it.
* **Wild cells.** Part 1 uses that the bound in mesh-excess.md is a sum over $m$ with a convergent series. I read steps 5 to 7 there again with $\epsilon_0/r$ in place of $1/(2r)$.

**The weakest points**, in this order.

1. *Section 9 depends on the proof of section 4.4 of mesh-excess.md with changed parameters.* That proof was refereed for the old parameters. The upper bound in Lean has another proof, so Lean does not cover this use. A referee should check (9.1).
2. *Lemma 12.* It is new and delicate, and only needed for the upper half of H.
3. *Lemma 2.* It is the engine of Theorem P. The counting of active leaves is the step to check.
4. *Uniqueness of the ground state* (Q1). Both theorems use it. It is refereed, not in Lean.

## 13. What remains open

* A second reader, for all of this note.
* Rates of convergence. The heuristic next term in H is of relative order $r^{-1/8}$. For P I have no candidate.
* Good values of $\kappa_{\rm bin}$, $\beta$, $c_P$, $c_H$.
* M10 of menu-plan.md, where $G/T\to\infty$ together with $n$. Theorem H does not give it.
