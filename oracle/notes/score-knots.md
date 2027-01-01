# Knots placed by an estimated score

**Status.** Complete proofs on paper. Two other agents read them as referees: [report A](../reviews/score-knots-referee-a.md) (sections 0, 2, 5) and [report B](../reviews/score-knots-referee-b.md) (sections 0, 3, 4, 6, 7). Neither found a fatal error. Their repairs are made here, see the table. No human has read the proofs. The parts marked "new" in the table were written after the reports and have no second reader. In Lean are Theorem 1, the results marked so, and Theorem 11 for deterministic densities of knots and for the rule from the sample (see the end of section 5). Simulations are marked and prove nothing.

| Repair | Place | Done |
|---|---|---|
| A 3.1: placements with $o(T)$ nats of information | 2.2, Corollary 2.1 | yes |
| A 3.2: sets from an independent sample | 2.2, Corollary 2.1 | yes |
| A 3.3: the two definitions of $\psi$ agree | 2.3, Lemma 4.1 | yes |
| A 3.4: the simulated excess and $r^{-5}$ | 2.3, after the table | yes |
| A 3.5: `grid_critical_risk` | table of dependencies | yes |
| A 4.1 to 4.4: $s>0$ in $R_*$, convexity of $\varphi_*$, points at the ends of a block, measurability | 2.1, 2.2, Theorem 2, steps 2 and 3 | yes |
| A 4.5, 4.6: range of $\lambda$, sequences $\lambda_n$ | Theorem 11 and remarks | yes |
| A 4.7 to 4.9: three claims in the header | header | yes |
| B1: the bias error belongs into the perturbation lemma | Lemma 5.1(c), 3.2 | yes, new text |
| B2: the jump of $v_j$ | Lemma 5.4 | yes |
| B3: choice of $K_0$ | 3.3 | yes |
| B4: the additional knots $\pm2^i$ and (R1) | Theorem 13, the middle | yes |
| B5: $J<\infty$ and $G/T\to\lambda$ | Proposition 12(a) | yes |
| P1: dropped points | Lemma 5.1(a) | yes |
| P2: $\eta_1$ in the lists of parameters | 3.2, 3.3 | yes |
| P3: the same number $k$ of phases in every block | 3.1, 3.2, 3.3 | yes |
| P4: $A\ge1$ | Lemma 7 | yes |
| P5: inner points of a chain | 2.1 | yes |
| P6: Theorem 5 on $[-K,K]$ | Theorem 13, the middle | yes |
| P7: lower bounds on the line | Theorem 13, last part | yes, new text |
| P8: status of (E) | below (E) | yes |
| P9: placements of Theorem 4 are not locally regular | after Corollary 9 | yes |
| N1 to N3: limits, effect of the fixed $n$, the cut of the pilot, script | 7, [sim/placement](../sim/placement/README.txt) | yes, all numbers new |
| Addition: no fixed density other than $\rho^*$ reaches the constant $cJ^{3/2}$ | Theorem 11(c) | new |

*The question.* We may allow about $\lambda n^{1/3}$ knots. Where should they be, and can the places be computed from the same sample?

*Proved here, with no input from unfinished notes.*

* **Theorem 2.** A lower bound $R_*(\lambda)$ for placements that do not depend on the sample, for a choice from the sample among $e^{o(n^{1/3})}$ fixed sets, and (Corollary 2.1) for all placements with $o(n^{1/3})$ nats of information about the sample.
* **Proposition 3.** For nonuniform $f$ every such placement has excess risk at least of order $\lambda^{-1/2}$.
* **Theorem 5.** If the gaps of $S$ have locally the length $1/(Ts(x))$, the risk converges to the formula with $\varphi$, uniformly over all such $S$. So $S$ may depend on the sample in any way.
* **Corollaries 6, 8, 9, Lemmas 7, 10.** The best limit among locally regular rules. Two rules computed from the sample. The cross-validated spline is good enough for both.
* **Proposition 12, Theorem 13.** The line.

*Depends on other notes.*

| result | needs | from |
|---|---|---|
| Theorem 4(a) | count and risk on critical grids | `grid_critical_count`, `grid_critical_risk`, Lean |
| Theorem 4(b) | the lattice problem and $\psi(\theta)\to0$ as $\theta\to0$, and (E) | [grid-law.md](grid-law.md) section 3, [mesh-excess.md](mesh-excess.md) |
| Theorem 11(a), upper bound | (E) | [mesh-excess.md](mesh-excess.md), Theorem 2, upper half (its section 4) |
| Theorem 11(b), (c) | (H) | [phi-law-finite.md](phi-law-finite.md), Lean `phi_limit` |
| Lemma 10 | risk $o(n^{-2/3})$ of the spline | [general-pilots.md](general-pilots.md), Lean `cvSpline_risk` |

The only inequality needed from mesh-excess.md is
$$\varphi(r)-C\le c_2r^{-1/2}\qquad\text{for all real }r\ge1,\text{ with a finite }c_2.\tag{E}$$
It is proved there on paper. [A referee](../reviews/mesh-excess-referee.md) found the proof correct, and the points of that report are repaired. It is in Lean too (`mesh_excess_upper`). (Theorem 1 of that note, $\varphi(r)>\varphi(2r)\ge C$, is in Lean. It is not needed here.) The lower half of Theorem 2 there is not needed. Proposition 3 gives it again, and for unequal spacing. Nothing is used from [placement.md](placement.md).

*For which rules is optimality claimed?*

1. **Placements with $o(T)$ nats of information about the sample** (Theorem 2, Corollary 2.1). The lower bound is $R_*(\lambda)$.
2. **Locally regular placements**, with any dependence on the sample (Corollary 6). The lower bound is $\inf_\rho R(\lambda,\rho)$. The rule recommended below is in this class.
3. **Not for all placements that see the sample.** For $\lambda\ge\lambda_0(f)$ they can beat every fixed $\rho$ (Theorem 4). Such a placement is the oracle with a limited number of bins.

*The rule.* Knots are the quantiles of $(1-\varepsilon)\hat\rho+\varepsilon$ on $[0,1]$, $\hat\rho\propto\hat g_+^{1/3}|\hat g'|^{2/3}$, $\hat g$ the cross-validated linear spline. For large $\lambda$ its excess risk has the best order in both classes, given (E), also for a fixed $\varepsilon<1$. If $\varepsilon=\varepsilon_\lambda\to0$ slowly, it has the best constant in class 2, given (H). For fixed $\varepsilon$ the constant is larger by a factor of at most $(1-\varepsilon)^{-1/2}$.

## 0. Notation

$T=n^{1/3}$. $f\in H^1[0,1]$ is a density, $J=\int f^{1/3}|f'|^{2/3}$, $\rho^*=f^{1/3}|f'|^{2/3}/J$ if $f$ is not uniform. With the score $\psi_f=f'/f$ this is $f|\psi_f|^{2/3}/J$. $P_n$ is the empirical measure, $P$ the law, $E=P_n-P$, $N(I)=nP_n(I)$. $H$ is a histogram with empirical bin masses, $L=\int(H-f)^2$, and $L_S$ the least $L$ with knots in the finite set $S$. Always $0,1\in S$. *Local length* means length times $T$. For $D\subset[0,1]$ let $\omega(\vartheta)=\sup_{|D|\le\vartheta}\int_Df'^2$. It tends to $0$ with $\vartheta$.

On an interval $I$ let ${\rm bias}(I)=\int_I(f-\bar f_I)^2$. The loss of a bin $I$ is ${\rm bias}(I)+E(I)^2/|I|$. We always count $n$ times the loss. Note $nL/T=n^{2/3}L$.

*The model.* $W$ is a Brownian motion. For $a,b\ge0$ the cost of a step $[u,v]$, $w=v-u$, is $\frac{a^2w^3}{12}+b\frac{(W_v-W_u)^2}w$. For a finite set $t$ with least and greatest points $t_0,t_m$ let $V_{a,b}(t)$ be the least cost of a chain in $t$ from $t_0$ to $t_m$. For $t=\{0,\delta,\dots,m\delta\}$ write $V_m$, and
$$c(a,b,\delta)=\inf_m\frac{\mathbb EV_m}{m\delta}=\lim_m\frac{\mathbb EV_m}{m\delta},\qquad\varphi(r)=c(1,1,1/r),\qquad C=\inf_r\varphi(r).$$
Facts from [grid-general.md](grid-general.md), Lemma A1 (Lean): $c(a,b,1/s)=(ab)^{2/3}\varphi(s(b/a^2)^{1/3})$ for $a,b>0$. $\varphi$ is continuous, $\varphi(kr)\le\varphi(r)$ for integers $k\ge1$, $\varphi(r)\to C$ as $r\to\infty$, and $\frac1{12r^2}\le\varphi(r)\le\frac1{12r^2}+r$. Put
$$\kappa(x,s)=c(|f'(x)|,f(x),1/s),\qquad R(\lambda,\rho)=\int_0^1\kappa(x,\lambda\rho(x))\,dx .$$

*Placing $G$ cells by a density $\rho$* means: the knots are $0,1$ and the quantiles $F_\rho^{-1}(j/G)$, $0<j<G$, $F_\rho(x)=\int_0^x\rho$. Near $x$ they are almost equally spaced with gap $1/(G\rho(x))$.

**Two standard bounds.** *(M1)* If $P(W)\le\frac12$ for an interval $W$, then $\mathbb E\sup_{I\subset W}|N(I)-nP(I)|^2\le32\,nP(W)$ ([any-knots.md](any-knots.md), Lemma). The same proof with Doob's inequality in $L^4$ gives $\mathbb E\sup|\cdot|^4\le K(n^2P(W)^2+nP(W))$. Both hold also for a Poisson number of observations. *(M2)* For a finite measure $\sigma$ on $[0,1]$, $|\{x:\sup_{I\ni x}\sigma(I)/|I|>\eta\}|\le K\sigma([0,1])/\eta$.

*Poisson.* Let the number of observations be Poisson with mean $n$. Then the counts in disjoint sets are independent. Conditioned on the number being $n$ we have the sample. This has probability at least $1/(K\sqrt n)$. So an event has under the sample law at most $K\sqrt n$ times its Poisson probability.

## 1. The cited limit

**Theorem 1 (Lean, `placed_risk`, `placed_uniform` in `GridGeneral/PlacedLimit.lean`).** Let $G/T\to\lambda>0$, $c_0>0$, $\rho_n\ge c_0$ deterministic densities on $[0,1]$ with $\rho_n\to\rho$ in $L^1$. Then $n^{2/3}\mathbb EL_{S_n}\to R(\lambda,\rho)$ for the $\rho_n$-quantiles $S_n$, uniformly over deterministic $\rho_n$ in small $L^1$ balls around $\rho$.

For a density computed from the same sample one needs the supremum over the ball **inside** the expectation. That is Theorem 5. Its proof does not use Theorem 1.

## 2. Lower bounds

### 2.1 Blocks with free ends

Fix $q\ge1$. Cut $[0,1]$ into blocks $Q_J=[Jq/T,(J+1)q/T)$, $J<N=\lfloor T/q\rfloor$, and a rest. For a finite set $S$ let $V_J^\circ(S)$ be the least cost of a chain from the left to the right end of $Q_J$ whose inner points lie in $S$ and in the open block, where the first and the last step pay only $n\,{\rm bias}$, and the other steps also $nE^2/|I|$. If there is only one step, it pays only its bias. In the model $V^\circ_{a,b}(t)$ is defined in the same way for $t\subset[0,q]$, with inner points in $t\cap(0,q)$.

**(2.1)** For every histogram $H$ with knots in $S$, $n\int_{Q_J}(H-f)^2\ge V_J^\circ(S)$. *Proof.* Use the chain through all knots of $H$ in $Q_J$. Inner steps are bins of $H$. On the first and last step $H$ is constant, and no constant has a smaller loss than the bias. $\square$

**(2.2)** $0\le V_J^\circ(S)\le n\,{\rm bias}(Q_J)\le Tq^2\int_{Q_J}f'^2$, by the chain with one step and Poincaré's inequality. This bound is not random.

### 2.2 Unequal spacing

Let $\kappa_*(a,b,s)$ be the infimum of $\mathbb EV_{a,b}(t)/(t_m-t_0)$ over all finite $t$ with $m\le s\,(t_m-t_0)$. Let $\varphi_*(r)=\kappa_*(1,1,r)$. By Brownian scaling $\kappa_*(a,b,s)=(ab)^{2/3}\varphi_*(s(b/a^2)^{1/3})$. Clearly $\varphi_*\le\varphi$, and $\varphi_*$ is nonincreasing. It is convex, for the following reason. Put copies of two patterns with numbers of cells per unit at most $s_1$ and $s_2$ next to each other. The share $\theta$ of the length that the first one gets can be any number of a dense subset of $[0,1]$. For another $\theta$ take such $\theta_k\to\theta$ with $\theta_ks_1+(1-\theta_k)s_2\le\theta s_1+(1-\theta)s_2$, and use that $\varphi_*$ is nonincreasing. Also $\varphi_*(r)\ge\frac1{12r^2}$, by convexity of $w^3$, and $\varphi_*\ge C$. (Adding points lowers the cost. By continuity of paths the least cost over all partitions of $[0,\ell]$ is the limit over fine meshes. So its mean is at least $C\ell$.) Let
$$R_*(\lambda)=\inf\Bigl\{\int_0^1\kappa_*(|f'|,f,s(x))\,dx:\ s>0,\ \int s\le\lambda\Bigr\}.$$
Where $f'=0$ the integrand is zero for every $s>0$, since one long step costs almost nothing per unit.

**Theorem 2.** Let $f\in H^1[0,1]$ be a density, $\lambda>0$, and let $\mathcal F_n$ be deterministic families of finite sets with $\max_{S\in\mathcal F_n}|S|\le(\lambda+o(1))T$ and $\log|\mathcal F_n|=o(T)$. Then
$$\liminf_{n\to\infty}n^{2/3}\,\mathbb E\min_{S\in\mathcal F_n}L_S\ge R_*(\lambda).$$
So this holds for one deterministic sequence of sets, and for every choice from the sample among the members of $\mathcal F_n$.

*Proof.* Work first under the Poisson law. Fix $q,K,\mu>0$. Keep only the blocks with $\frac Tq\int_{Q_J}f'^2\le K$. Call the set of them $\mathcal J_n$. $J(x)$ is the block that contains $x$.

*Step 1, one block.* Let $f$ be differentiable at $x$ with $f'(x)^2<K$, $a=|f'(x)|$, $b=f(x)$. Then $J(x)\in\mathcal J_n$ for large $n$ if $x$ is also a Lebesgue point of $f'^2$. I claim
$$\liminf_n\inf_S\bigl(\mathbb EV^\circ_{J(x)}(S)+\mu|S\cap Q_{J(x)}|\bigr)\ge\inf_{t\subset[0,q]}\bigl(\mathbb EV^\circ_{a,b}(t)+\mu|t|\bigr).$$
Use local coordinates $y=T(\cdot-z)\in[0,q]$, $z$ the left end of the block. By (2.2) with $S\cap Q_J=\emptyset$ only sets with at most $M=M(K,q,\mu)$ points in the block matter. If the claim is false, there are sets $t^n$ with a fixed number $k\le M$ of points, along a subsequence, that violate it. Pass to a subsequence with $t^n_i\to t_i$. Some limits may coincide with each other or with $0,q$. Let $Z_n(y)=T^{-1}(N-nP)[z,z+y/T)$. The cost of a step $[u,v]$ is $n\,{\rm bias}$ and $(Z_n(v)-Z_n(u))^2/(v-u)$. By differentiability $n\,{\rm bias}\to a^2(v-u)^3/12$, uniformly in $u<v$. The vector $(Z_n(t^n_i))_i$ converges in law to $(\sqrt bW(t_i))_i$: the increments are independent centred Poisson variables divided by $T$, with variances tending to $b(t_{i+1}-t_i)$. By Skorokhod's representation let the convergence be almost sure. For each chain the lower limit of its cost is at least the cost of the limit chain, where steps whose ends coincide are dropped, since they cost at least zero. If the first or last step collapses, the next step pays its variance, and in $V^\circ$ it would not. This is again in the right direction. There are finitely many chains. So $\liminf V^\circ\ge V^\circ_{a,b}(\{t_i\})$, and Fatou's lemma gives a contradiction.

*Step 2, the ends are cheap.* Let $D(x,\mu)=\inf_{s>0}(\kappa_*(a,b,s)+\mu s)$. Let $t\subset[0,q]$ have $k$ points. Let the first and the last step also pay their variance. This adds at most the maximum of $bW_y^2/y$ over at most $k+1$ points $y>0$ (inner points and the other end), and the same at the other end. The mean of the maximum of $k+1$ variables $\chi^2_1$ is at most $4\log(k+1)+2$. Now $V_{a,b}(t\cup\{0,q\})$ has at most $k+1$ cells. So
$$\mathbb EV^\circ_{a,b}(t)+\mu k\ge qD(x,\mu)-\mu-4b\,(2\log(k+1)+1).$$
Only $k\le1+a^2q^3/(12\mu)$ matters. So the right side of step 1, divided by $q$, has a lower limit at least $D(x,\mu)$ as $q\to\infty$.

*Step 3, sum.* For $S\in\mathcal F_n$, since $\sum_J|S\cap Q_J|\le(\lambda+o(1))T$,
$$\frac1T\sum_{J\in\mathcal J_n}\mathbb EV_J^\circ(S)\ge\int_0^1\frac1q\mathbf 1_{J(x)\in\mathcal J_n}\inf_{S'}\bigl(\mathbb EV^\circ_{J(x)}(S')+\mu|S'\cap Q_{J(x)}|\bigr)dx-\mu(\lambda+o(1)),$$
up to the rest. The right side does not depend on $S$. (Measurability: the infimum over $t$ in step 1 is an infimum of continuous functions of $(a,b)$, so it is upper semicontinuous in $(f'(x),f(x))$. For fixed $n$ the integrand is constant on blocks.) Use Fatou's lemma for $n\to\infty$, then for $q\to\infty$, then $K\to\infty$. So for each $\varepsilon>0$ there are $q,K$ such that for large $n$ the left side is at least $\int D(x,\mu)dx-\mu\lambda-\varepsilon$ for all $S\in\mathcal F_n$.

*Step 4, duality.* There is $\mu\ge0$ with $\int D(x,\mu)dx-\mu\lambda=R_*(\lambda)$. Indeed $R_*$ is finite, convex and nonincreasing on $(0,\infty)$. Let $-\mu$ be a slope of a supporting line at $\lambda$. Then $\int(\kappa_*(|f'|,f,s)+\mu s)\ge R_*(\lambda)+\mu\lambda$ for all bounded measurable $s>0$. The infimum over $s$ of the left side is $\int D(x,\mu)dx$: choose near-minimizers among the positive rationals, which is measurable, on a large set, and $s=1$ elsewhere. If $\mu=0$, use a small $\mu>0$ instead, with an arbitrarily small loss.

*Step 5, all sets at once.* Under the Poisson law the $V_J^\circ(S)$, $J\in\mathcal J_n$, are independent and lie in $[0,q^3K]$. By Hoeffding's inequality their sum is more than $\varepsilon T$ below its mean with probability at most $e^{-cT}$, $c=c(\varepsilon,q,K)>0$. So under the sample law
$$\Pr\Bigl(\min_{S\in\mathcal F_n}n^{2/3}L_S<R_*(\lambda)-3\varepsilon\Bigr)\le K'\sqrt n\,|\mathcal F_n|\,e^{-cT}\to0 .$$
Since $L_S\ge0$, the claim follows. $\square$

**Corollary 2.1 (placements with little information).** Let $S_n$ be random finite sets with $|S_n|\le(\lambda+o(1))T$ with probability tending to one. Let their mutual information with the sample $X$ satisfy $I(S_n;X)=o(T)$. Then $\liminf n^{2/3}\,\mathbb EL_{S_n}\ge R_*(\lambda)$.

In particular this holds for sets from an independent sample, where $I=0$. A choice among $e^{o(T)}$ fixed sets has $I(S_n;X)\le\log|\mathcal F_n|$, so it is also a special case.

*Proof.* There are $\delta_n\to0$ with $\Pr(|S_n|\le(\lambda+\delta_n)T)\to1$. If $S_n$ is larger, replace it by $\{0,1\}$. This is a function of $S_n$, so the information does not grow. Fix $\varepsilon>0$ and let $\mathcal A$ be the set of pairs $(S,X)$ with $n^{2/3}L_S(X)<R_*(\lambda)-3\varepsilon$. The bound in step 3 is the same for all $S$ with $|S|\le(\lambda+\delta_n)T$. So step 5 for one set gives, for all these $S$ at once,
$$\Pr\{(S,X)\in\mathcal A\}\le q_n:=K'\sqrt n\,e^{-cT}.$$
Hence $\mathcal A$ has a probability $q\le q_n$ under the product of the laws of $S_n$ and $X$. Let $p$ be its probability under the joint law. Mutual information is the relative entropy of the joint law to the product law. By the data processing inequality for the indicator of $\mathcal A$
$$I(S_n;X)\ge p\log\frac pq+(1-p)\log\frac{1-p}{1-q}\ge p\log\frac1{q_n}-\log2 .$$
So $p\le(I(S_n;X)+\log2)/\log(1/q_n)\to0$. Since $L\ge0$, and the replacement was made with probability tending to zero, the claim follows. $\square$

**Proposition 3 (no fixed pattern has a small excess).** There is a universal $c_*>0$ with $\varphi_*(r)-C\ge c_*r^{-1/2}$ for all $r>0$. Hence for nonuniform $f$
$$R_*(\lambda)-C\int(f|f'|)^{2/3}\ \ge\ c_*J^{3/2}\lambda^{-1/2}\qquad\text{for every }\lambda>0 .$$

*Proof of the second claim.* Let $\int s\le\lambda$ and $r=s(f/f'^2)^{1/3}$. Then $(f|f'|)^{2/3}r^{-1/2}=f^{1/2}|f'|s^{-1/2}$. By Hölder's inequality $J=\int(f^{1/2}|f'|s^{-1/2})^{2/3}s^{1/3}\le(\int f^{1/2}|f'|s^{-1/2})^{2/3}\lambda^{1/3}$. $\square$

*Proof of the first claim.* Here $a=b=1$. For $r\le r_1$ small use $\varphi_*(r)\ge\frac1{12r^2}$. If the claim holds for $r\ge1$, it holds for $r\in[r_1,1]$ with another constant, since $\varphi_*$ is nonincreasing. So let $r\ge1$, and let $t\subset[0,\ell]$ contain $0,\ell$ and have at most $r\ell$ cells. By repetition of a pattern we may take $\ell$ as large as we like. Let $V_{\rm free}$ be the infimum of the cost over all partitions of $[0,\ell]$. Then $\mathbb EV_{\rm free}\ge C\ell$.

*The intervals.* Let $g_0$ be a small constant. Every gap of $t$ of length at most $g_0$ gives one open interval $I$. A longer gap gives as many disjoint open intervals of length $g_0$ as fit. No $I$ contains a point of $t$. Gaps shorter than $1/(2r)$ have total length at most $\ell/2$. So the $I$ of length $g_I\ge\min(\frac1{2r},g_0)$ have total length at least $\ell/4$, and $\sum_Ig_I^{3/2}\ge c\,\ell r^{-1/2}$.

*A local event.* Constants: $\theta=\frac15$, $B=24$, $T_0=20$. Then $\varrho$, $\eta$, $g_0$ are small, chosen in this order. Let $e$ be the centre of $I$, $g=g_I$, and $\omega(y)=W_{e+y}-W_e$. The event $A_I$, for $[e-T_0,e+T_0]\subset[0,\ell]$, says

1. $\omega(\pm g/2)\in[1,2]\sqrt g$, and $\omega(y)\ge\frac12\sqrt g+B|y|$ for $\frac g2\le|y|\le\varrho$;
2. $\omega\ge5$ for $\varrho\le|y|\le1-\varrho$, $\ -\theta-\eta\le\omega$ for $1-\varrho\le|y|\le1$, and $\omega\le7$ for $\frac g2\le|y|\le1$;
3. $|\omega+\theta|\le\eta$ for $1\le|y|\le T_0$, and $|\omega+\theta|\le\eta+|y|-T_0$ for $|y|\ge T_0$.

*Its probability is at least $c\,g$.* The two sides are independent. On one side $\omega(g/2)\in[1,2]\sqrt g$ has a fixed probability. Then $\omega(y)-\frac12\sqrt g-By$ starts at a height $y_0\ge\frac14\sqrt g$. A Brownian motion from $y_0$ stays positive for a time $t_1$ and ends in $[1,2]\sqrt{t_1}$ with probability at least $c(t_1)y_0$, by the reflection principle. The drift changes this by a bounded factor. The part that also exceeds height $6$ before $t_1$ has probability at most $\frac{y_0}6e^{-c/t_1}$, which is smaller if $t_1$ is small. From there on the path has to stay in a fixed open tube and then in a cone, which has positive probability. So one side has probability at least $c\sqrt g$.

*Two events are far apart.* Let $A_I,A_{I'}$ hold, with centres $e<e'$, $s=e'-e$. Then $s\ge g/2$, since the intervals are disjoint. If $s\le1-\varrho$, then $W_{e'}>W_e$ and by symmetry $W_e>W_{e'}$. If $1-\varrho\le s\le T_0-\frac12$, then $W_{e'}\ge W_e-\theta-\eta$, and $W_{e'}+5\le W_{e'+1/2}\le W_e-\theta+\eta$. Both are impossible. So $s>T_0-\frac12$.

*The gain.* Given $W$, let $\mathcal I$ be the set of $I$ for which $A_I$ holds. Consider partitions of $[0,\ell]$ with no knot in $\bigcup\mathcal I$. The chains in $t$ are of this kind. Let $\mathcal P$ be such a partition, with cost within $\varepsilon'$ of the infimum. I show that for each $I\in\mathcal I$ the knots near $e$ can be replaced by $e$ itself, and that this lowers the cost by at least $\frac1{20}\sqrt g$. Put $e=0$.

*(a) $\mathcal P$ has knots in $[-T_0,-1]$ and in $[1,T_0]$.* Suppose a bin $[u_0,v_0]$ covers $[-T_0,-1]$. Insert a knot at $-10.5$, with $\alpha,\beta\ge9.5$ on its sides, $w=\alpha+\beta$. The heights at $u_0$ and $v_0$ differ from $-\theta$ by at most $\eta+\alpha$ and by at most $\max(8,\eta+\beta)$. So the distance of $\omega(-10.5)$ from the chord is at most $\Delta=\frac{2\alpha\beta}w+9$. The gain is $\frac w{\alpha\beta}\bigl(\frac{\alpha^2\beta^2}4-\Delta^2\bigr)$. Since $\alpha\beta\ge90$ and $w\ge19$, $\Delta\le0.21\,\alpha\beta$, and the gain is more than one. This is impossible for $\varepsilon'<1$. The other side is the same.

*(b) An upper bound.* Let $A^-$ be the last knot $\le-1$, $A^+$ the first knot $\ge1$, $x=-1-A^-$, $x'=A^+-1$. Let $\Gamma$ be the cost of $\mathcal P$ between them. Then $\Gamma\le\frac16+2\theta^2+\epsilon=0.2467+\epsilon$, where $\epsilon$ denotes numbers that are small if $\varrho,\eta,g_0,\varepsilon'$ are. *Proof.* Compare with the knots $-1$, $g/2$, $1$. The bins next to $g/2$ cost at most $\frac1{12}+\theta^2+\epsilon$ each. If $x\ge\sqrt\eta$, cut $[A^-,-1]$ into bins of length about $\sqrt\eta$. The heights there differ by at most $2\eta$, so this costs at most $K\eta x$. If $x<\sqrt\eta$, leave out the knot $-1$. The same on the right.

*(c) Where the knots are.* A knot at $y$ with $\varrho<|y|<1-\varrho$ has height at least $5$. If $y<0$, the cost from $A^-$ to it is at least $\frac{x^3}{12}+\frac{25}{1+x}>8$. This is excluded by (b). The same on the right. If no knot is in $Z_0=\{\frac g2\le|y|\le\varrho\}$, a bin covers $[-1+\varrho,1-\varrho]$ and costs at least $\frac8{12}-\epsilon$, which is excluded. So let $p\le p'$ be the first and the last knot in $Z_0$, $u$ the knot before $p$ and $v$ the knot after $p'$. Then $u=A^-$ or $u\in(-1,-1+\varrho]$, and similarly for $v$.

*(d) The neighbours are low.* Let $\Gamma_-$ be the cost from $A^-$ to $p$. The first bin has length at least $x$, and the bin $[u,p]$ at least $1-2\varrho$. If they are the same bin, its length is at least $1+x-\varrho$. The path rises by at least $\theta-\eta$ over a distance at most $1+x+\varrho$. So
$$\Gamma_-\ge\frac1{12}+\frac{x^3}{12}+\frac{\theta^2}{1+x}-\epsilon\ge0.1163-\epsilon,$$
with the minimum at $x(1+x)=2\theta$. The same holds for the right part. By (b) $\Gamma_-\le0.1304+\epsilon$. So $\frac{x^3}{12}$ plus the squares on the left are at most $0.0471+\epsilon$. In particular $x\le0.84$. Let $h_u=\omega(u)$. If $u\ne A^-$, the squares are at least $(h_u+\theta-\eta)^2/(x+\varrho)$. If $h_u>-0.05$, then with $k=0.15^2$
$$\frac{x^3}{12}+\frac kx\ge0.94\,k^{3/4}>0.054,$$
which is too much. So $h_u\le-0.05$. If $u=A^-$ this is clear. In the same way $\omega(v)\le-0.05$. The bins $[u,p]$ and $[p',v]$ have lengths in $[1-2\varrho,1.9]$.

*(e) Replacement.* Replace all knots in $Z_0$ by $0$. Consider the left bin, of length $\alpha$, and let $h=\omega(p)\ge\frac12\sqrt g+B|p|$. The new bin $[u,0]$ has length at most $\alpha+|p|$. The cube part grows by at most $|p|$. The square changes from $(h-h_u)^2/\alpha$ to $h_u^2/(\alpha-p)$. The change is at most $0.1|p|-2h|h_u|/\alpha\le0.1|p|-0.05h$. So the cost of the left bin changes by at most $1.1|p|-0.05(\frac12\sqrt g+24|p|)\le-\frac1{40}\sqrt g$. The same on the right. Bins between $p$ and $p'$ disappear.

*Sum.* The changes for different $I\in\mathcal I$ are in disjoint places, since the centres are more than $19$ apart. (In (b) the cut points can avoid the other intervals of $\mathcal I$.) So $V(t)\ge V_{\rm free}+\frac1{20}\sum_{I\in\mathcal I}\sqrt{g_I}-\varepsilon'$, and
$$\mathbb EV(t)-C\ell\ge\frac1{20}\sum_I\sqrt{g_I}\,\Pr(A_I)\ge c\sum_Ig_I^{3/2}\ge c'\ell r^{-1/2},$$
where the intervals within $T_0$ of $0$ or $\ell$ are left out. This costs $O(1)$. Divide by $\ell$ and let $\ell\to\infty$. $\square$

**Is equal spacing best?** That is, $\varphi_*=\varphi$? This is open. *Simulation* (600 units, 200 paths, gaps alternate between $(1+t)/r$ and $(1-t)/r$; the entry is the cost minus the cost for equal gaps on the same paths, standard error of the last digit in brackets):

| $r$ | equal gaps | $t=0.25$ | $t=0.5$ | $t=0.9$ |
|---|---|---|---|---|
| 0.55 | 0.764 | +0.043(1) | +0.177(2) | +0.517(1) |
| 1 | 0.569 | +0.010(1) | +0.043(1) | +0.148(1) |
| 2 | 0.434 | +0.0045(4) | +0.019(1) | +0.077(1) |
| 8 | 0.310 | +0.0012(1) | +0.0050(2) | +0.023(1) |

If it is true, then $R_*(\lambda)=\inf_\rho R(\lambda,\rho)$.

### 2.3 Knots chosen freely from the sample

If the knots may depend on the sample without restriction, one can take the knots of a very good histogram. So the bound of Theorem 2 fails.

**Lemma 4.1 (one function $\psi$).** The function $\psi$ of `grid_critical_count` is $\limsup_R\Pr(B_R^+)$ ([grid-general.md](grid-general.md), 3.1). It is equal to $\Pr(0\in K_\theta)$, where $K_\theta$ is the optimal set on $\mathbb Z$ ([grid-law.md](grid-law.md), Theorem 0). Hence $\psi(\theta)\to0$ as $\theta\to0$ (grid-law.md, section 3).

*Proof.* The costs in the two notes are the same. Let $R\ge4$. By ergodicity the following has probability tending to one as $R\to\infty$: there are forced sites in the sense of grid-law.md in $[-2R,-R]$ and in $[R,2R]$. They belong to $K_\theta$, and between them $K_\theta$ is the least-cost chain. Its bins there have at most $4R\le R^2$ cells. Let $d_1,d_2$ be the $R^2$-forced sites in the definition of $B_R^+$. A bin of $K_\theta$ with $d_i$ in its interior could be split there with a strict gain. So $K_\theta$ passes $d_1$ and $d_2$, and between them it is a least-cost chain. On $B_R^+$ it therefore passes $0$. So $\Pr(B_R^+)\le\Pr(0\in K_\theta)+o(1)$. In the same way $\Pr(B_R^-)\le\Pr(0\notin K_\theta)+o(1)$. Since $\Pr(B_R^+)+\Pr(B_R^-)\to1$, both are equalities up to $o(1)$. $\square$

**Theorem 4.** Let $f\in H^1[0,1]$ be a nonuniform density with $|\{f=0\}|=0$. Let $\Psi(\lambda')=\lambda'\int_{\{f'\ne0\}}\psi(f'^2/(\lambda'^3f))dx$ be the limit of the number of bins divided by $T$ on the uniform grid with $G/T\to\lambda'$ (`grid_critical_count`, Lean).

*(a)* If $\lambda>\Psi(\lambda')$, there are sets $S_n(X)$, functions of the sample, with at most $\lambda T$ points and $\limsup n^{2/3}\,\mathbb EL_{S_n(X)}\le R(\lambda',1)$.

*(b)* Assume (E). There is $\lambda_0(f)$ such that for every $\lambda\ge\lambda_0$ there are sets $S_n(X)$ with at most $\lambda T$ points and
$$\limsup_nn^{2/3}\,\mathbb EL_{S_n(X)}<R_*(\lambda)\le\inf_\rho R(\lambda,\rho).$$
So they beat every fixed $\rho$ and every fixed pattern with the same number of knots. The ratio of the two excess risks tends to zero as $\lambda\to\infty$.

*Proof.* (a) Let $S_n$ be the knots of a best histogram on the grid with $\lfloor\lambda'T\rfloor$ cells. The theorem counts the bins that contain observations: their number divided by $T$ tends to $\Psi(\lambda')$ in $L^1$. A bin without observations contains a cell without observations. The mean number of such cells is $o(T)$, because $f>0$ almost everywhere. So $|S_n|/T\to\Psi(\lambda')$ in probability. If $|S_n|>\lambda T$, use a uniform grid with $\lfloor\lambda T\rfloor-1$ cells instead. The loss $n^{2/3}L$ of the partition into single cells of this grid has bounded second moments by (M1) and Poincaré, so by Cauchy and Schwarz this event adds $o(1)$ to the mean. On the other event the loss is that of the best grid histogram, with limit $R(\lambda',1)$ (`grid_critical_risk`).

(b) Let $r=\lambda'(f/f'^2)^{1/3}$. For $r\ge1$ use (E), for $r<1$ use $\varphi(r)\le2r^{-2}$. This gives
$$R(\lambda',1)-C\int(f|f'|)^{2/3}\le c_2\lambda'^{-1/2}\int f^{1/2}|f'|+2\lambda'^{-2}\int f'^2 .$$
Take $\lambda'=M\lambda$. For $M$ large and $\lambda\ge1$ this is less than half of the lower bound $c_*J^{3/2}\lambda^{-1/2}$ in Proposition 3. Since $\psi(\theta)\to0$ as $\theta\to0$ (Lemma 4.1) and $\psi\le1$, $\Psi(M\lambda)/(M\lambda)\to0$ as $\lambda\to\infty$. So $\Psi(M\lambda)<\lambda$ for $\lambda\ge\lambda_0(M)$, and (a) applies. $M$ is arbitrary, which gives the last claim. $\square$

*How large is the gain?* For $f=\frac12+x$ the least number of bins within $\delta n^{-2/3}$ of the oracle is of order $T\delta^{-1/5}$ [Q, [tolerance.md](tolerance.md), Theorem 1]. So the excess of the best $\lambda T$ knots that see the sample is of order $\lambda^{-5}$, against $\lambda^{-1/2}$ for fixed knots. *Simulation.* Let $\varphi_{\rm free}(r)$ be the least cost with $r$ knots per unit chosen after the path is seen (mesh 96, 40 paths of length 300, standard error 0.006, the same paths for all $r$):

| $r$ | 0.565 | 0.75 | 1.05 | 1.42 | 1.60 |
|---|---|---|---|---|---|
| $\varphi_{\rm free}(r)$ | 0.410 | 0.319 | 0.269 | 0.253 | 0.250 |
| $\varphi(r)$ (section 7) | 0.75 | 0.65 | 0.55 | 0.49 | 0.47 |

The value at $r=\infty$ on this mesh is $0.248$. With it, $r^5$ times the excess is between $0.02$ and $0.03$ for $1.05\le r\le1.6$, and only $0.009$ and $0.017$ at $r=0.565$ and $0.75$. The mesh is too coarse for larger $r$. So the table agrees with the power $r^{-5}$ on a short range only and does not confirm it. The power comes from tolerance.md.

*What such sets need.* Along every subsequence the sets in (b) have at least $cT$ nats of information about the sample, by the proof of Corollary 2.1: there $p$ is bounded below by Markov's inequality. In practice this means solving the problem on a finer grid first. Then the restriction to few knots saves nothing.

## 3. Placements computed from the sample

For a finite set $S\ni0,1$ and $x\in[0,1]\setminus S$ let $I_S(x)$ be the gap of $S$ that contains $x$. Let $s:[0,1]\to(0,\infty)$ be measurable, the wanted number of knots per local unit. For $\eta>0$, $A>0$ consider

* (R1) $\ \bigl|\{x:\ |T|I_S(x)|\,s(x)-1|>\eta\}\bigr|\le\eta$,
* (R2) $\ $ every gap of $S$ has length at most $A/T$.

**Theorem 5.** Let $f\in H^1[0,1]$ be a density and $R_s=\int_0^1\kappa(x,s(x))dx\in[0,\infty]$.

*(i) Lower bound.* For every $R'<R_s$ there are $\eta>0$ and events with probability tending to one on which $n^{2/3}L_S\ge R'$ for **all** $S$ with (R1) at once.

*(ii) Upper bound.* Let $s\ge1/A$. Then $R_s<\infty$, and for every $\varepsilon>0$ there are $\eta>0$ and random variables $U_n$ with $\limsup\mathbb EU_n\le R_s+\varepsilon$ and $n^{2/3}L_S\le U_n$ for **all** $S$ with (R1) and (R2) at once.

*(iii)* Let $s\ge1/A$, and let $S_n$ be random sets, with any dependence on the sample, that satisfy (R2), and (R1) with probability tending to one for each $\eta>0$. Then $n^{2/3}L_{S_n}\to R_s$ in $L^1$.

The points of $S$ may be observations. The number of points of $S$ is not restricted in (i).

The idea: near a typical point such a set looks like a lattice with known mesh and unknown phase. Only the phase can be chosen after seeing the data. On a long block all phases have almost the same least cost, by the law of large numbers.

### 3.1 Four lemmas

*Lattices.* For $\delta>0$ and $\theta\in[0,\delta)$ let $\Gamma=\Gamma_{\delta,\theta}=(\theta+\delta\mathbb Z)\cap[0,q]$. Let $\tau\le\delta/16$. A finite set $t\subset[0,q]$ is **$\tau$-matched** to $\Gamma$ if every point of $t$ is within $\tau$ of $\Gamma\cup\{0,q\}$ and every point of $\Gamma$ is within $\tau$ of $t\cup\{0,q\}$.

If $t$ is $\tau$-matched to $\Gamma_{\delta,\theta}$ for some $\theta$, then it is $2\tau$-matched to $\Gamma_{\delta,\theta_j}$ for some $\theta_j=j\delta/k$, $0\le j<k$, for every integer $k\ge\delta/\tau$. (A lattice point that leaves $[0,q]$ or enters it is within $\tau$ of an end.)

**Lemma 5.1 (perturbation).** Let $Z$ be any function on $[0,q]$, $a\ge0$, and let steps cost $\frac{a^2w^3}{12}+\frac{(\Delta Z)^2}w$. Let $t$ be $\tau$-matched to $\Gamma$, $\tau\le\delta/16$, $0<\varkappa\le1$, and $o(\gamma)=\sup_{|y-\gamma|\le\tau,\,y\in[0,q]}|Z(y)-Z(\gamma)|$. There is a universal $K$ with the following properties. (Inner points of chains are in $(0,q)$.)

*(a)* For the costs $V^\circ$ with free ends
$$V^\circ(\Gamma)\le(1+\varkappa)\Bigl(1+\frac{K\tau}\delta\Bigr)V^\circ(t)+\frac K{\varkappa\delta}\sum_{\gamma\in\Gamma}o(\gamma)^2+\frac{Ka^2\tau^3}{\varkappa^2}.$$
*(b)* Let $\gamma^-<\gamma^+$ be points of $\Gamma$ with distance more than $\tau$ from $0$ and $q$. There are $y^\pm\in t$ with $|y^\pm-\gamma^\pm|\le\tau$ such that the least full cost of a chain in $t$ from $y^-$ to $y^+$ is at most $(1+\varkappa)(1+\frac{K\tau}\delta)$ times the least full cost of a chain in $\Gamma$ from $\gamma^-$ to $\gamma^+$, plus $\frac K{\varkappa\delta}\sum_\gamma o(\gamma)^2$.

*(c)* Let the first term of the cost of a step be not $\frac{a^2w^3}{12}$ but a number $\ge0$ that differs from it by at most $\epsilon$. Then (a) and (b) hold with the additional error $K(\frac q\delta+2)\epsilon$.

*Proof.* (a) Take the best chain for $t$, with inner points $y_1<\dots<y_k$. Replace each $y_i$ by the point of $\Gamma$ within $\tau$, which is unique. If there is none, $y_i$ is within $\tau$ of $0$ or $q$, and we drop it. The dropped points form an initial and a final piece of the chain: if $y_{i'}<y_i\le\tau$ and $y_{i'}$ has the partner $\gamma$, then $\gamma$ is within $\tau$ of $y_i$ too. Then remove repetitions. This is a chain with inner points in $\Gamma$. An inner step $[\gamma,\gamma']$ of it comes from a step $[y,y']$ of the old chain, with $w=y'-y\ge\delta-2\tau\ge\frac78\delta$ and new length $w'$, $|w'-w|\le2\tau\le\frac{16\tau}{7\delta}w$. The increment changes by at most $o(\gamma)+o(\gamma')$. Use $(d+e)^2\le(1+\varkappa)d^2+(1+\varkappa^{-1})e^2$ and $w'\ge\delta$. Each $\gamma$ occurs in at most two steps. The first new step pays only bias. The old chain has a step that covers it up to $2\tau$. If its old length is $w$, use $(w+2\tau)^3\le(1+\varkappa)w^3+K\varkappa^{-2}\tau^3$. The same for the last step. If all points are dropped, the one step $[0,q]$ is covered in the same way by an old step. Old steps without a counterpart cost at least zero.
(b) Every point of $\Gamma$ in $[\gamma^-,\gamma^+]$ has a point of $t$ within $\tau$. Different points have different partners in the same order. Lengths are at least $\delta$ before and $\frac78\delta$ after. Estimate as in (a).
(c) The old chain in (a) may have many more than $\frac q\delta+2$ steps, if $t$ has many points near one point of $\Gamma$. But the proofs compare each new step with one old step, and each old step is used at most once. In (a) the new chain, in (b) the old one is in $\Gamma$. So at most $\frac q\delta+2$ pairs occur, and the cost is replaced in these only. All other steps cost at least zero. $\square$

**Lemma 5.2 (the phase is worth nothing).** Let $a,b\ge0$, $\delta>0$, $k\ge1$, $\theta_j=j\delta/k$, and let $q\to\infty$. In the model
$$\frac1q\,\mathbb E\min_{j<k}V^\circ_{a,b}(\Gamma_{\delta,\theta_j})\to c(a,b,\delta).$$
Let $v_j$ be the least full cost of a chain in $\Gamma_{\delta,\theta_j}$ from its first point $\ge\frac32A$ to its last point $\le q-\frac32A$. Then $\frac1q\,\mathbb E\max_{j<k}v_j\to c(a,b,\delta)$.

*Proof.* Write $c=c(a,b,\delta)$. *First,* $V_m/(m\delta)\to c$ in $L^1$. Let $\varepsilon>0$ and $l$ with $\mathbb EV_l\le(c+\varepsilon)l\delta$. By subadditivity $V_{ml}$ is at most a sum of $m$ independent copies of $V_l$. By the law of large numbers in $L^1$, $\mathbb E(V_{ml}/(ml\delta)-c-\varepsilon)^+\to0$ as $m\to\infty$. For lengths between multiples of $l$ add single cells. So $\limsup\mathbb E(V_m/(m\delta)-c)^+\le\varepsilon$ for each $\varepsilon$. Since $\mathbb EV_m\ge cm\delta$, the negative part has a mean at most that of the positive part. *Second,* $v_j$ has the law of $V_m$ with $m\delta=q+O(1)$. So $v_j/q\to c$ in $L^1$, and the maximum and minimum of $k$ such variables also converge, since $|\min_jx_j-c|\le\sum_j|x_j-c|$. *Third,* let $v_j'$ be the least full cost between the first and last point of $\Gamma_{\delta,\theta_j}$. As in step 2 of Theorem 2, $v_j'\le V^\circ(\Gamma_{\delta,\theta_j})+\xi_j$ with $\mathbb E\xi_j\le Kb\log(2+q/\delta)$. So $\liminf\frac1q\mathbb E\min_jV^\circ\ge c$. The upper bound is clear from $V^\circ\le v_j'+O(a^2\delta^3)$. $\square$

**Lemma 5.3 (geometry).** Fix $K_0\ge1$, $q\ge1$ and $\tau\le1/(32K_0)$. Let $s_J$ be the mean of $\min(s,K_0)$ over $Q_J$ and $\delta_J=1/s_J$. There are $\eta_1>0$ and deterministic sets $\mathcal J_n$ of blocks such that

1. the union of the blocks in $\mathcal J_n$ has a measure whose lower limit is at least $|\{\frac2{K_0}<s<K_0,\ f'^2<K_0\}|$. For $J\in\mathcal J_n$ we have $s_J\in[\frac1{K_0},K_0]$ and $\frac Tq\int_{Q_J}f'^2\le K_0$. For almost every $x$ with $\frac2{K_0}<s(x)<K_0$ and $f'(x)^2<K_0$, $J(x)\in\mathcal J_n$ for large $n$ and $s_{J(x)}\to s(x)$;
2. for every $\vartheta>0$ there is $\eta>0$ such that for all $n$ and all $S$ with (R1) the following holds. The blocks $J\in\mathcal J_n$ for which $S\cap Q_J$, in local coordinates, is **not** $\tau$-matched to a lattice $\Gamma_{\delta_J,\theta}$ have total length at most $\vartheta$.

*Proof.* Let $J\in\mathcal J_n$ if $s_J\ge1/K_0$, the bound on $f'^2$ holds, and
$$\bigl|\{y\in Q_J:\ s(y)>K_0\text{ or }|s(y)-s_J|>\eta_1\}\bigr|\le\eta_1|Q_J| .$$
At almost every $x$ as in 1 the point $x$ is a Lebesgue point of $\min(s,K_0)$ and $f'^2$, and a point of density of $\{s<K_0\}$. This gives 1.

For 2 let $D_S$ be the exceptional set in (R1), $|D_S|\le\eta$. The blocks with $|D_S\cap Q_J|>\eta_1|Q_J|$ have total length at most $\eta/\eta_1$. Let $J\in\mathcal J_n$ be one of the others. Call $y\in Q_J$ *normal* if $y\notin D_S$, $s(y)\le K_0$ and $|s(y)-s_J|\le\eta_1$. In local units the points that are not normal have measure at most $2\eta_1q$. A gap of $S$ that contains a normal point is called normal. Its local length is $\delta_J$ up to $\zeta$, where $\zeta\to0$ as $\eta,\eta_1\to0$, for fixed $K_0$. Let $\zeta\le\frac1{4K_0}$. The other gaps have in $[0,q]$ a total length at most $2\eta_1q$. Let the normal gaps that meet $[0,q]$ be $(l_i,r_i)$, $1\le i\le m$, from left to right. Then $m\le2K_0q+2$ and $l_{i+1}-r_i\le2\eta_1q$. So $r_i$ and $l_{i+1}$ differ from $r_1+(i-1)\delta_J$ by at most $\tau':=(m+1)(\zeta+2\eta_1q)$. Also $l_1$ differs from $r_1-\delta_J$ by at most $\zeta$. The points of $S$ in $[0,q]$ are end points of normal gaps, or lie between $r_i$ and $l_{i+1}$, or are within $2\eta_1q$ of $0$ or $q$. So each is within $2\tau'$ of $r_1+\delta_J\mathbb Z$ or of an end. Now let a point of $r_1+\delta_J\mathbb Z$ lie in $[0,q]$. If it is one of $r_1-\delta_J,\dots,r_1+(m-1)\delta_J$, it is within $\tau'$ of a point $l_1$ or $r_i$ of $S$. If that point of $S$ is outside $[0,q]$, the lattice point is within $\tau'$ of an end. There is no other one, because $l_1\le2\eta_1q$ and $r_m\ge q-2\eta_1q$, and $\delta_J>4\tau'$. Finally a point of $S$ within $2\tau'$ of a lattice point outside $[0,q]$ is within $2\tau'$ of an end. So $S\cap Q_J$ is $2\tau'$-matched. Choose first $\eta_1$ and then $\eta$ so small that $2\tau'\le\tau$ and $\eta/\eta_1\le\vartheta$. $\square$

**Lemma 5.4 (one block of the sample).** Let $x$ be a point where $f$ is differentiable, $a=|f'(x)|$, $b=f(x)$, $J=J(x)$, and let $\delta_n\to\delta>0$. Let $Z_n$ be the local count process of $Q_J$ as in Theorem 2. For finitely many $\theta_j$ the costs of all chains in the lattices $\Gamma_{\delta_n,\theta_j\delta_n/\delta}$ converge jointly in law to those of the model, together with their means. For the $v_j$ this holds up to an error with mean at most $K(a^2\delta^3+b)$, which does not grow with $q$ and vanishes after division by $q$. This holds under the sample law and under the Poisson law. Moreover $\mathbb E\sup_{|y-y_0|\le\tau}|Z_n(y)-Z_n(y_0)|^2\le K(\sup f)\,\tau$ for large $n$.

*Proof.* The biases converge as in Theorem 2, step 1. The increments of $Z_n$ between finitely many points converge jointly to independent normal variables, by the central limit theorem for multinomial or Poisson vectors with means of order $T^2$. A lattice point close to $q$ may enter or leave $[0,q]$. For free ends this does not matter in the limit: a chain that uses such a point costs, up to $o(1)$, at least as much as the chain without it, whose last step pays no variance. For $v_j$ the first or the last allowed point may jump by one mesh. This changes the mean cost in the model by at most $K(a^2\delta^3+b)$ for every $q$. *Proof of this.* Let the first point move from $p$ to $p+\delta$. The old cost is at most the new one plus the cost of the cell $[p,p+\delta]$, which has mean $\frac{a^2\delta^3}{12}+b$. Conversely let $[p,\gamma]$ be the first step of the best old chain. If $\gamma=p+\delta$, drop it. If not, let $u=\gamma-p-\delta\ge\delta$, and let $Y$ and $U_u$ be the increments of $\sqrt bW$ over $[p,p+\delta]$ and $[p+\delta,\gamma]$. Replace the step by $[p+\delta,\gamma]$. The bias falls, and
$$\frac{U_u^2}u-\frac{(U_u+Y)^2}{u+\delta}\le\frac{U_u^2\delta}{u(u+\delta)}+\frac{2|U_uY|}{u+\delta}\le2\delta\sup_{u\ge\delta}\frac{U_u^2}{u^2}+\frac{Y^2}\delta .$$
By time inversion and Doob's inequality $\mathbb E\sup_{u\ge\delta}U_u^2/u^2\le4b/\delta$. So the mean of the right side is at most $9b$. The last point is treated in the same way. The costs of lattice chains are bounded by $K(1+\sum(\Delta Z_n)^2)$ over the finitely many increments. The fourth moments of the increments are bounded, so the means converge. The last claim is (M1). $\square$

### 3.2 Proof of (i)

Let $R'<R_s$. The parameters are chosen in the order $K_0,\varkappa,\tau,q,\eta_1,\vartheta,\eta$, with $\eta_1$ from Lemma 5.3. The sets $\mathcal J_n$ depend on $\eta_1$, but the limits below do not. Work under the Poisson law first. Since $\delta_J\ge1/K_0$ and $\tau\le1/(32K_0)$, Lemma 5.1 applies with $2\tau$ in place of $\tau$. For $J\in\mathcal J_n$ let $a_J$ be the absolute value of the mean of $f'$ over $Q_J$, $k=\lceil K_0/\tau\rceil$ and $\theta_j=j\delta_J/k$, $0\le j<k$. This is allowed, since $\delta_J\le K_0$. Let $\epsilon_J$ be the supremum of $|n\,{\rm bias}[u,v]-a_J^2(v-u)^3/12|$ over steps in the block, in local units. Lemma 5.1(a) and (c), with $2\tau$ in place of $\tau$, give
$$V_J^\circ(S)\ \ge\ \Lambda_J:=\min\Bigl\{\Bigl[\frac{\min_{j<k}V_J^\circ(\Gamma_{\delta_J,\theta_j})-\mathrm{err}_J}{(1+\varkappa)(1+K\tau/\delta_J)}\Bigr]^+,\ Tq^2\int_{Q_J}f'^2\Bigr\},$$
$$\mathrm{err}_J=\frac K{\varkappa\delta_J}\max_{j<k}\sum_{\gamma\in\Gamma_{\delta_J,\theta_j}}o(\gamma)^2+\frac{Ka_J^2\tau^3}{\varkappa^2}+K(qK_0+2)\epsilon_J,$$
for every $S$ that is $\tau$-matched in the block. $\Lambda_J$ does not depend on $S$. For a block that is not matched, $V_J^\circ(S)\ge0\ge\Lambda_J-Tq^2\int_{Q_J}f'^2$. So by (2.1) and Lemma 5.3, for all $S$ with (R1),
$$n^{2/3}L_S\ \ge\ L_n^-:=\frac1T\sum_{J\in\mathcal J_n}\Lambda_J-q^2\omega(\vartheta).\tag{3.1}$$

*The error term.* The number $k$ of phases is fixed once $\tau$ is. In $\mathrm{err}_J$ the windows have radius $2\tau$. A bound by the sum over the phases would lose the factor $k$. Instead,
$$\mathbb E\max_{j<k}\sum_\gamma o(\gamma)^2\le\max_j\mathbb E\sum_\gamma o(\gamma)^2+\mathbb E\max_j\Bigl|\sum_\gamma\bigl(o(\gamma)^2-\mathbb Eo(\gamma)^2\bigr)\Bigr| .$$
Under the Poisson law, for fixed $j$, the terms with $\gamma$ in the same lattice are independent, because the windows of radius $2\tau$ around lattice points are disjoint. Their second moments are at most $K_f$. So the last term is at most $(k\cdot K_f(q/\delta_J+1))^{1/2}$, which is $o(q)$ for fixed $\tau$. The first term is at most $K_f\tau(q/\delta_J+1)$. Hence
$$\limsup_{q\to\infty}\limsup_n\frac1q\,\mathbb E\,\mathrm{err}_{J(x)}\le\frac{K_f\tau}{\varkappa\,\delta(x)^2},\qquad\delta(x)=1/s(x).\tag{3.2}$$

*The mean.* Let $x$ be as in Lemma 5.3, part 1, and a point where $f$ is differentiable. Then $a_{J(x)}\to a$, $\epsilon_{J(x)}\to0$ and $\delta_{J(x)}\to\delta(x)$. By Lemma 5.4, Lemma 5.2 and (3.2),
$$\liminf_{q\to\infty}\liminf_{n\to\infty}\frac1q\,\mathbb E\Lambda_{J(x)}\ \ge\ \frac{\kappa(x,s(x))-K_f\tau/(\varkappa\delta(x)^2)}{(1+\varkappa)(1+K\tau/\delta(x))}.$$
Here the cut at $Tq^2\int_{Q_J}f'^2$ does nothing in the first step: it is at least $V^\circ_J(\Gamma)$ by (2.2). We have $\frac1T\sum_{J\in\mathcal J_n}\mathbb E\Lambda_J=\int\frac1q\mathbf 1_{J(x)\in\mathcal J_n}\mathbb E\Lambda_{J(x)}dx$. Apply Fatou's lemma for $n\to\infty$ and for $q\to\infty$. Then let $\tau\to0$, $\varkappa\to0$ and $K_0\to\infty$. So for suitable $K_0,\varkappa,\tau,q$ the lower limit of this mean is larger than $R'+2\varepsilon$, for some $\varepsilon>0$. Now choose $\vartheta$ with $q^2\omega(\vartheta)\le\varepsilon/2$ and $\eta$ from Lemma 5.3.

*Concentration.* $\Lambda_J$ depends only on the observations in $Q_J$ and lies in $[0,q^3K_0]$. By Hoeffding's inequality the Poisson probability of $L_n^-<R'$ is at most $e^{-cT}$. So the probability under the sample law tends to zero. $\square$

### 3.3 Proof of (ii)

Let $s\ge1/A$ and $A\ge1$. Then $\kappa(x,s(x))\le\frac{A^2f'^2}3+\frac{2f}A$: choose an integer $i$ with $i/s\in[A,2A]$ and use $c(a,b,\delta)\le c(a,b,i\delta)\le\frac{a^2(i\delta)^2}{12}+\frac b{i\delta}$. So $R_s<\infty$. Take $K_0>2A$ with $|\{s=K_0\}|=|\{f'^2=K_0\}|=0$, which excludes countably many values, and $q\ge40A$.

*Crude cost.* Cut the local line $[0,T]$ into cells of length $A$. For cell $i$ let $\widetilde W_i$ be the interval of local length $8A$ that starts at its left end, and
$$\Xi_i=\frac T{An}\sup_{I\subset\widetilde W_i}|N(I)-nP(I)|^2 .$$
A bin with local length in $[A,6A]$ that starts in cell $i$ costs at most $36A^2T\int_{\rm bin}f'^2+\Xi_i$. By (M1) $\mathbb E\Xi_i\le K_f$ and $\mathbb E\Xi_i^2\le K_f$. At most two such bins of a partition start in the same cell. By (R2) every closed interval of local length $A$ contains a point of $S$. So from every point of $S$ one can go to the right in steps with lengths in $[A,2A]$.

*The partition for a given $S$.* In every block it starts at a point of $S$ in the local range $[A,3A]$ and ends at a point in $[q-3A,q-A]$. The last point of a block and the first point of the next are joined by one bin, with length in $[2A,6A]$. The first bin starts at $0$. In the rest after the last block use steps in $[A,3A]$. Inside a block there are two cases.

* *$J\in\mathcal J_n$ and $S\cap Q_J$ is $\tau$-matched.* Use the best chain in $S$ with the allowed start and end points.
* *All other blocks.* Use steps with lengths in $[A,2A]$.

*Cost of the matched blocks.* By Lemma 5.1(b) and (c), with $2\tau$ for $\tau$, it is at most
$$U_J=\min\Bigl\{(1+\varkappa)\Bigl(1+\frac{K\tau}{\delta_J}\Bigr)\max_{j<k}v_{J,j}+\mathrm{err}_J,\ 36A^2T\int_{Q_J}f'^2+2\sum_{i:\,\text{cell }i\text{ meets }Q_J}\Xi_i\Bigr\},$$
where $v_{J,j}$ is the quantity $v_j$ of Lemma 5.2 for the sample in $Q_J$ and the mesh $\delta_J\le A$. The points $\gamma^\pm$ there lie in $[\frac32A,\frac52A]$ and $[q-\frac52A,q-\frac32A]$, so their partners in $S$ are allowed. As in 3.2, for almost every $x$ with $s(x)<K_0$, $f'(x)^2<K_0$,
$$\limsup_{q\to\infty}\limsup_n\frac1q\,\mathbb EU_{J(x)}\le(1+\varkappa)\Bigl(1+\frac{K\tau}{\delta(x)}\Bigr)\kappa(x,s(x))+\frac{K_f\tau}{\varkappa\delta(x)^2}.$$
(The estimate of the maximum over phases in $\mathrm{err}_J$ used independence. Under the sample law use instead that a nonnegative function of the observations in a set of mass at most $\frac12$ has a mean at most $K$ times its Poisson mean.) Moreover $\frac1q\mathbb EU_{J(x)}\le36A^2\frac Tq\int_{Q_{J(x)}}f'^2+K_f$. This majorant converges almost everywhere and in $L^1$ as $n\to\infty$, to a limit that does not depend on $q$. Almost every other $x$ has $s(x)>K_0$ or $f'(x)^2>K_0$. By Lebesgue's density theorem such an $x$ is in no block of $\mathcal J_n$ for large $n$. So by the reversed Fatou lemma (Pratt) the limits may be taken under the integral over $x$.

*Cost of everything else, divided by $T$.*

1. *Joining bins.* They lie within local distance $3A$ of block ends, a set of measure at most $6A/q$. Each starts in one of at most $4$ cells per block. Mean at most $36A^2\omega(6A/q)+\frac{4K_f}q$.
2. *Blocks outside $\mathcal J_n$.* This set of blocks is deterministic, with measure at most $\vartheta_0+o(1)$, $\vartheta_0=|\{s\ge K_0\}|+|\{f'^2\ge K_0\}|$, since $s\ge\frac1A>\frac2{K_0}$. Mean at most $36A^2\omega(2\vartheta_0+o(1))+K_f\vartheta_0+o(1)$. (If $\vartheta_0=0$ this is $o(1)$.)
3. *Blocks in $\mathcal J_n$ that are not matched.* Which ones depends on $S$. Their total length is at most $\vartheta$. So they meet at most $m=\frac{\vartheta T}A+\frac{2\vartheta T}q+2$ cells. By Cauchy and Schwarz the sum of $\Xi_i$ over **any** $m$ cells is at most $(m\sum_i\Xi_i^2)^{1/2}$. The mean of this is at most $K_f\sqrt\vartheta\,T$ for large $n$. The bias part is at most $36A^2T\omega(\vartheta)$.
4. *The rest.* At most one block more, $o(1)$ after division by $T$.

Let $U_n$ be the sum of $\frac1T\sum_{J\in\mathcal J_n}U_J$ and these bounds, with the random terms as they stand. It does not depend on $S$. Choose $K_0$ large, then $\varkappa$ and $\tau$ small, then $q$ large, then $\eta_1$ by Lemma 5.3, then $\vartheta$ small, then $\eta$ by Lemma 5.3. This gives $\limsup\mathbb EU_n\le R_s+\varepsilon$. $\square$

### 3.4 Proof of (iii)

Let $X_n=n^{2/3}L_{S_n}$. By (i) $X_n\ge R_s-\varepsilon$ with probability tending to one, for each $\varepsilon>0$. For the mean, use $X_n\le U_n$ if (R1) holds with the $\eta$ of (ii). If not, (R2) alone gives the crude bound $X_n\le U_n^0:=36A^2\int f'^2+\frac2T\sum_i\Xi_i$, and $\mathbb E(U_n^0)^2\le K$. So this event adds at most $(K\Pr({\rm not\ (R1)}))^{1/2}\to0$. Hence $\limsup\mathbb EX_n\le R_s+\varepsilon$. Finally $\mathbb E|X_n-R_s|=\mathbb E(X_n-R_s)+2\mathbb E(R_s-X_n)^+$, and $(R_s-X_n)^+$ is at most $R_s$ and tends to zero in probability. $\square$

*Remark.* If $S\supset S'$ then $L_S\le L_{S'}$. So additional knots never spoil the upper bound.

### 3.5 The best limit in the class

**Corollary 6.** Let $S_n$ be random sets with at most $(\lambda+o(1))T$ points with probability tending to one. Suppose there is a measurable $s>0$ such that (R1) holds with probability tending to one for every $\eta>0$. Then $\int s\le\lambda$ and
$$\liminf_nn^{2/3}\,\mathbb EL_{S_n}\ge R_s\ge\inf_\rho R(\lambda,\rho),$$
the infimum over all densities $\rho>0$ on $[0,1]$.

*Proof.* The number of gaps is $\int_0^1dx/|I_S(x)|$. By (R1) $1/(T|I_{S_n}|)\to s$ in measure, in probability. So Fatou's lemma gives $\int s\le\lambda$. Theorem 5(i) gives the first inequality. If $\int s<\lambda$, put the missing mass on a set $D$ of small measure. On $D$ the new value $s'$ is at least $1$ if $|D|$ is small, and there $\kappa(x,s')\le K(f'^2+f)$ by the crude bound at the start of 3.3. So the integral grows by at most $K\int_D(f'^2+f)$, which tends to zero with $|D|$. Now $s'/\lambda$ is a density. $\square$

*Existence and uniqueness of the best $\rho$* for fixed $\lambda$ are treated in placement.md, section 1, and in Lean (`exists_best_place`). They are not used here.

## 4. Two rules

**Lemma 7 (quantiles of a random measure).** Let $\varepsilon>0$, $\rho\ge\varepsilon$ a density on $[0,1]$, and $\hat\nu\ge\varepsilon\,dx$ random probability measures on $[0,1]$. Suppose for all $\eta>0$ and $0<k<K$
$$\Bigl|\Bigl\{x:\ \sup_{I\ni x,\ k\le T|I|\le K}\Bigl|\frac{\hat\nu(I)}{|I|}-\rho(x)\Bigr|>\eta\Bigr\}\Bigr|\to0\quad\text{in probability},\tag{Q}$$
the supremum over open and closed intervals $I\subset[0,1]$. Let $G/T\to\lambda>0$, and let $S_n$ consist of $0$, $1$ and the points $\inf\{x:\hat\nu[0,x]\ge j/G\}$, $0<j<G$. Then $n^{2/3}L_{S_n}\to R(\lambda,\rho)$ in $L^1$.

*Proof.* Let $p<p'$ be neighbours in $S_n$. Then $\hat\nu((p,p'))\le\frac1G\le\hat\nu([p,p'])$. The first inequality gives $\varepsilon(p'-p)\le1/G$, so (R2) holds with $A=\max(1,2/(\varepsilon\lambda))$ for large $n$. Also $s=\lambda\rho\ge1/A$. For (R1) let $x$ be outside the set in (Q), with $\rho(x)\le K_1$, and let $I=(p,p')\ni x$. If $T|I|<k$, take a closed interval $I'\supset[p,p']$ of local length $k$. Then $\frac1G\le\hat\nu(I')\le(\rho(x)+\eta)\frac kT$, which is false for large $n$ if $k(K_1+1)<\frac1{2\lambda}$. So $k\le T|I|\le A$, and (Q) applies to $(p,p')$ and to $[p,p']$. It gives $(\rho(x)-\eta)|I|\le\frac1G\le(\rho(x)+\eta)|I|$. Since $\rho\ge\varepsilon$ and $G/T\to\lambda$, this is (R1) for $\eta$ small. The set $\{\rho>K_1\}$ has small measure. Use Theorem 5(iii). $\square$

Put $\rho_\varepsilon=(1-\varepsilon)\rho^*+\varepsilon$.

**Corollary 8 (smooth rule, recommended).** Let $f\in H^1[0,1]$ be a nonuniform density, $0<\varepsilon<1$, $G/T\to\lambda$. Let $\hat g$ be absolutely continuous pilots, computed from the same sample, with $\|\hat g-f\|_{L^1}+\|\hat g'-f'\|_{L^1}\to0$ in probability. Let $\hat h=\hat g_+^{1/3}|\hat g'|^{2/3}$ and $\hat\rho=(1-\varepsilon)\hat h/\int\hat h+\varepsilon$, or $\hat\rho=1$ if $\hat h=0$ almost everywhere. For the $\hat\rho$-quantiles $S_n$
$$n^{2/3}L_{S_n}\to R(\lambda,\rho_\varepsilon)\quad\text{in }L^1 .$$

*Proof.* Let $h=f^{1/3}|f'|^{2/3}$, so $\int h=J>0$. By $|u^p-v^p|\le|u-v|^p$ for $u,v\ge0$, $0<p\le1$, and Hölder's inequality,
$$\int|\hat h-h|\le\int|\hat g-f|^{1/3}|\hat g'|^{2/3}+\int f^{1/3}|\hat g'-f'|^{2/3}\le\|\hat g-f\|_1^{1/3}\|\hat g'\|_1^{2/3}+\|\hat g'-f'\|_1^{2/3}\to0 .$$
So $\|\hat\rho-\rho_\varepsilon\|_1\to0$ in probability. (Q) follows: $\hat\nu(I)/|I|-\rho_\varepsilon(x)$ is the mean of $\hat\rho-\rho_\varepsilon$ over $I$, handled by (M2), plus the mean of $\rho_\varepsilon-\rho_\varepsilon(x)$, which tends to zero uniformly over $I\ni x$ with $|I|\le K/T$ at each Lebesgue point. $\square$

**Corollary 9 (weighted sample quantiles).** Let $f,\varepsilon,G$ be as before and $w=|f'/f|^{2/3}$ on $\{f>0\}$. Let $\hat w_i\ge0$ be weights computed from the whole sample with
$$\frac1n\sum_{i=1}^n|\hat w_i-w(X_i)|\to0\quad\text{in probability}.\tag{W}$$
Let $\hat\nu=(1-\varepsilon)\sum_i\hat w_i\delta_{X_i}/\sum_i\hat w_i+\varepsilon\,dx$. For the $\hat\nu$-quantiles $S_n$, $n^{2/3}L_{S_n}\to R(\lambda,\rho_\varepsilon)$ in $L^1$.

*Proof.* $\mathbb Ew(X_1)=J<\infty$. By (W) and the law of large numbers $\frac1n\sum\hat w_i\to J$. So the total variation distance of $\hat\nu$ and $\nu_n=(1-\varepsilon)J^{-1}wP_n+\varepsilon\,dx$ tends to zero in probability. By (M2) it is enough to show (Q) for $\nu_n$ and $\rho_\varepsilon$. Let $w_K=\min(w,K)$. The measure $(w-w_K)P_n$ has mean mass $\int(w-w_K)f\to0$ as $K\to\infty$. Use (M2) again, and $\int(w-w_K)f\to0$ for the limit. So it is enough to treat $w_KP_n$ with limit $w_Kf$. Let $x$ be a Lebesgue point of $w_Kf$ and $h>0$ small. The points $x+ih/T$ with $|i|\le K'/h+1$ cut a window into finitely many cells of mass at most $Kh/T$. The variance of $(w_KP_n)(\text{cell})$ is at most $K^2\sup f\,h/(nT)$. So its standard deviation divided by the length $h/T$ tends to zero. Hence $(w_KP_n)(\text{cell})T/h\to w_Kf(x)$ in probability for each cell. An interval of local length at least $k$ lies between two unions of cells whose lengths differ by at most $2h/T$. Let $h\to0$. This gives convergence in probability of the supremum in (Q) at almost every $x$. By Fubini the measure of the exceptional set tends to zero in mean. $\square$

**Is a knot at an observation different from an independent knot?** Not to first order. Between two neighbouring knots there are of order $T^2$ observations. So the local gaps are determined up to a factor $1+O_P(1/T)$, and one observation more in a bin changes its count error by much less than its standard deviation. The sets of Theorem 4(b) are of another kind. By Corollary 6 they are not locally regular for any $s$, since their limit is below $\inf_\rho R(\lambda,\rho)$.

**Lemma 10 (the cross-validated spline).** Let $\hat g$ be continuous and linear on the dyadic cells of length $h=2^{-j}$, where $j$ may depend on the sample and $h\ge c_0/T$. Let $T\|\hat g-f\|_2\to0$ in probability. This holds for the cross-validated linear spline of [general-pilots.md](general-pilots.md) with at most $T$ dyadic cells (`cvSpline_risk`, Lean). Then

*(a)* $\|\hat g'-f'\|_2\to0$ and $\sqrt T\,\|\hat g-f\|_\infty\to0$ in probability. So Corollary 8 applies.

*(b)* The weights $\hat w_i=|\hat g'(X_i)|^{2/3}\max(\hat g(X_i),\kappa_n)^{-2/3}$ with $\kappa_n=2T^{-1/2}$ satisfy (W). The same proof works for $\kappa_n=c_1T^{-1/2}$ with any fixed $c_1>0$.

*Proof.* (a) Let $I_hf$ interpolate $f$ at the nodes. $(I_hf)'$ is the projection of $f'$ on functions constant on cells, and $\|f-I_hf\|_2\le h\|f'-(I_hf)'\|_2$ by Poincaré's inequality. For piecewise linear $v$, $\|v'\|_2\le Kh^{-1}\|v\|_2$. So
$$\|\hat g'-(I_hf)'\|_2\le\frac Kh\|\hat g-f\|_2+K\|f'-(I_hf)'\|_2 .$$
The first term is at most $\frac K{c_0}T\|\hat g-f\|_2\to0$. The second tends to zero if $h\to0$ in probability. If $f$ is itself linear on the dyadic cells of some level $j_*$, the second term is zero for $j\ge j_*$. The spaces of the finitely many levels below a given level, or below $j_*$, do not contain $f$ and so have a positive distance from it. Hence such levels are chosen with probability tending to zero. This proves the first claim. For the second, $\|u\|_\infty^2\le K\|u\|_2(\|u\|_2+\|u'\|_2)$ with $u=\hat g-f$.

(b) On events with probability tending to one $\|\hat g-f\|_\infty\le\kappa_n/2$. Fix $\alpha\in(0,1)$.

*Where $f(X_i)\ge\alpha$.* For large $n$, $\hat g\ge\alpha/2$ there, and $|\hat w_i-w(X_i)|\le|\frac{\hat g'}{\hat g}-\frac{f'}f|^{2/3}\le K_\alpha(|\hat g'-f'|^{2/3}+\kappa_n^{2/3}|f'|^{2/3})$ at $X_i$. The mean over $i$ of the second term tends to zero. For the first let $\bar f'_j=(I_hf)'$. The function $u=\hat g'-\bar f'_j$ is constant on cells and $\|u\|_2\to0$. So
$$\frac1n\sum_i|u(X_i)|^{2/3}\le\max_{\rm cells}\frac{P_n(\text{cell})}{|\text{cell}|}\int|u|^{2/3}\to0,$$
because the maximum over all dyadic cells of length at least $c_0/T$ is at most $K_f$ with probability tending to one. Indeed there are at most $KT$ such cells, $n|\text{cell}|\ge c_0T^2$, and by Chernoff's bound $P_n(\text{cell})>2(\sup f)|\text{cell}|$ has probability at most $e^{-cT^2}$ for each. For $\bar f'_j-f'$ let $D_i=\sup_{j\ge i}|\bar f'_j-f'|$. It is at most twice the dyadic maximal function of $f'$, which is in $L^2$, and $D_i\to0$ almost everywhere. So $\mathbb E\frac1n\sum D_i(X_l)^{2/3}=\int D_i^{2/3}f\to0$ as $i\to\infty$. The chosen level is at least $i$ with probability tending to one, or $f$ is linear on its cells.

*Where $f(X_i)<\alpha$.* The mean of $\frac1n\sum w(X_i)\mathbf 1_{f(X_i)<\alpha}$ is $\int_{\{0<f<\alpha\}}f^{1/3}|f'|^{2/3}\to0$ as $\alpha\to0$. For $\hat w_i$ note $\max(\hat g,\kappa_n)\ge\frac12\max(f,\kappa_n)$. Let $b_c$ be the value of $\hat g'$ on the cell $c$, and $A_c=\frac1n\sum_{X_i\in c,f(X_i)<\alpha}\max(f(X_i),\kappa_n)^{-2/3}$. By Hölder's inequality
$$\frac1n\sum_{f(X_i)<\alpha}\hat w_i\le2\sum_c|b_c|^{2/3}A_c\le2\,\|\hat g'\|_2^{2/3}\Bigl(\sum_c|c|\Bigl(\frac{A_c}{|c|}\Bigr)^{3/2}\Bigr)^{2/3}.$$
For a fixed level, $\mathbb EA_c\le\int_cf^{1/3}\mathbf 1_{f<\alpha}\le\alpha^{1/3}|c|$ and $\operatorname{Var}A_c\le\frac1n\int_c\max(f,\kappa_n)^{-1/3}\le\kappa_n^{-1/3}|c|/n$. So $(A_c/|c|)^{3/2}\le K\alpha^{1/2}+K(|A_c-\mathbb EA_c|/|c|)^{3/2}$, and the last term has mean at most $K(\kappa_n^{-1/3}/(n|c|))^{3/4}$. With $n|c|\ge c_0T^2$ this mean, summed over the at most $K\log T$ levels, tends to zero. So the bracket is at most $K\alpha^{1/2}+o_P(1)$ for all levels at once. Let $\alpha\to0$. $\square$

**Remarks on the rule.**

1. *Which rule.* Both have the same limit. The smooth rule needs no division by $\hat g$, no cut $\kappa_n$, and (Q) is almost immediate. In the simulation of section 7 the weights with $\kappa_n=2T^{-1/2}$ are much worse at moderate $n$. On a cell where $\hat g\ge0$ has slope $\sigma\ne0$, $\int\hat g^{1/3}|\hat g'|^{2/3}=\frac34|\sigma|^{-1/3}|\Delta\hat g^{4/3}|$. So the quantiles are explicit.
2. *The share must be uniform on $[0,1]$, not equal weights.* If $f(x)\sim x^\alpha$ at $0$, $\alpha>\frac12$, a grid of equal probability has a first gap of length $b$ with $b^{\alpha+1}$ of order $1/T$. Its bias alone gives $nL\ge cT^3b^{2\alpha+1}=c'T^{1+1/(\alpha+1)}$. This is far more than $T$.
3. *Some share is needed.* $\kappa(x,\lambda\rho^*)\ge\frac{J^2}{12\lambda^2}|f'/f|^{2/3}$. This need not be integrable, for example if $f(x)=e^{-1/x}$ near $0$.
4. *Mix the measures, not the grids.* The union of two grids is not locally regular in general, so Theorem 5 does not give its limit.

## 5. Many knots

Here $\lambda\to\infty$ after $n\to\infty$. Consider the hypothesis
$$r^{1/2}(\varphi(r)-C)\to c\in(0,\infty)\qquad(r\to\infty).\tag{H}$$
It holds: `phi_limit` in [LawFinal](../lean/PhiFinite/LawFinal.lean), with $c=$ `lawC` $>0$.

**Theorem 11.** Let $f\in H^1[0,1]$ be a nonuniform density, $O=C\int(f|f'|)^{2/3}$ the limit for the free oracle. Let $\varepsilon_\lambda\to0$ with $\varepsilon_\lambda^2\lambda^{3/2}\to\infty$, for example $\varepsilon_\lambda=\lambda^{-1/2}$, and let $\lambda$ be so large that $\varepsilon_\lambda<1$.

*(a) Order.* Given (E),
$$c_*J^{3/2}\lambda^{-1/2}\ \le\ R_*(\lambda)-O\ \le\ \inf_\rho R(\lambda,\rho)-O\ \le\ R(\lambda,\rho_{\varepsilon_\lambda})-O\ \le\ c_2J^{3/2}\lambda^{-1/2}(1+o(1)).$$
The lower bound holds for every $\lambda>0$ and does not need (E). So the rules of Corollaries 8 and 9 with $\varepsilon=\varepsilon_\lambda$ have the best possible order among all placements in Theorem 2 and among all locally regular placements. The factor between the bounds is $c_2/c_*$ for every $f$. The term $o(1)$ depends on $f$: the last bound is $(1-\varepsilon_\lambda)^{-1/2}c_2J^{3/2}\lambda^{-1/2}+2\varepsilon_\lambda^{-2}\lambda^{-2}\int f'^2$.

*(b) Constant.* Given (H), also
$$\inf_\rho R(\lambda,\rho)-O=cJ^{3/2}\lambda^{-1/2}(1+o(1)),\qquad R(\lambda,\rho_{\varepsilon_\lambda})-O=cJ^{3/2}\lambda^{-1/2}(1+o(1)).$$
So the rule has the best constant among locally regular placements. If (H) holds for $\varphi_*$ with the same $c$, this is also true among all placements in Theorem 2.

*(c) No other fixed density.* Given (H), let $\rho\ge0$ be a density on $[0,1]$ that does not depend on $\lambda$ and differs from $\rho^*$ on a set of positive measure. Then
$$\liminf_{\lambda\to\infty}\lambda^{1/2}\bigl(R(\lambda,\rho)-O\bigr)\ \ge\ c\int_{\{f'\ne0\}}f^{1/2}|f'|\rho^{-1/2}\,dx\ >\ cJ^{3/2} .$$
Here $\kappa(x,0)=\infty$ if $f'(x)\ne0$ and $\kappa(x,0)=0$ if $f'(x)=0$, and the middle term is $\infty$ if $\rho=0$ on a part of $\{f'\ne0\}$ with positive measure. For $\rho^*$ itself $\lambda^{1/2}(R(\lambda,\rho^*)-O)\to cJ^{3/2}$ if $\int_{\{f'\ne0\}}|f'/f|^{2/3}dx<\infty$. If this integral is infinite, $R(\lambda,\rho^*)=\infty$ for every $\lambda$, and then no fixed density reaches the constant $cJ^{3/2}$. The densities $\rho_{\varepsilon_\lambda}$ in (b) always do.

*Proof.* *Upper bounds.* Let $\varepsilon=\varepsilon_\lambda$ and $r=\lambda\rho_\varepsilon(f/f'^2)^{1/3}$ on $\{ff'\ne0\}$. Then $r\ge(1-\varepsilon)\lambda f^{2/3}/J$ and $r\ge\varepsilon\lambda(f/f'^2)^{1/3}$. Where $r\ge1$, $\varphi(r)-C\le c_2r^{-1/2}$ and
$$(f|f'|)^{2/3}r^{-1/2}\le(1-\varepsilon)^{-1/2}\lambda^{-1/2}J^{1/2}f^{1/3}|f'|^{2/3}.$$
The integral of the right side is $(1-\varepsilon)^{-1/2}J^{3/2}\lambda^{-1/2}$. Where $r<1$, $\varphi(r)\le2r^{-2}$, and the contribution is at most $2\varepsilon^{-2}\lambda^{-2}\int f'^2=o(\lambda^{-1/2})$. This is (a). Under (H), (E) holds for $r\ge r_0$, and for $r\in[1,r_0]$ since $\varphi$ is bounded there. Then $\lambda^{1/2}(f|f'|)^{2/3}(\varphi(r)-C)\mathbf 1_{r\ge1}$ is dominated by $Kf^{1/3}|f'|^{2/3}$ and converges to $cJ^{1/2}f^{1/3}|f'|^{2/3}$ pointwise, since $\rho_\varepsilon\to\rho^*$.

*Lower bound in (a).* Proposition 3, and $\varphi_*\le\varphi$.

*Lower bound in (b).* Let $\rho$ depend on $\lambda$. We may assume that $\lambda^{1/2}(R(\lambda,\rho)-O)$ is bounded. Fix $\delta>0$ and $r_\delta$ with $\varphi(r)-C\ge(c-\delta)r^{-1/2}$ for $r\ge r_\delta$. By Proposition 3 $\varphi(r)-C$ is at least a positive number for $r<r_\delta$. So the set $B$ where $r<r_\delta$ has $\int_B(f|f'|)^{2/3}\to0$. Hence also $\int_Bf^{1/3}|f'|^{2/3}\to0$, since the two integrands are positive on the same set. On the complement of $B$ use Hölder's inequality as in Proposition 3. It gives the lower bound $(c-\delta)\lambda^{-1/2}(J-\int_Bf^{1/3}|f'|^{2/3})^{3/2}$. Let $\lambda\to\infty$, then $\delta\to0$. The case of $\varphi_*$ is the same.

*Part (c).* Let $D=\{f'\ne0\}$. Since $f\ge0$ is absolutely continuous, $f>0$ almost everywhere on $D$. Off $D$ both $\kappa$ and the integrand of $O$ are zero, for every value of $\rho$. (The conventions agree with the limits: $\kappa(x,s)\ge\frac{f'^2}{12s^2}$, and $\kappa(x,s)=0$ for $s>0$ if $f'(x)=0$.)

*Case 1: $\rho=0$ on a subset of $D$ with positive measure.* Then $R(\lambda,\rho)=\infty$ for every $\lambda$.

*Case 2: $\rho>0$ almost everywhere on $D$.* Let $r=\lambda\rho(f/f'^2)^{1/3}$. For almost every $x\in D$ it tends to infinity, so by (H)
$$\lambda^{1/2}(f|f'|)^{2/3}(\varphi(r)-C)=(f|f'|)^{2/3}\Bigl(\frac\lambda r\Bigr)^{1/2}r^{1/2}(\varphi(r)-C)\to c\,f^{1/2}|f'|\rho^{-1/2}.$$
The left side is nonnegative. Fatou's lemma gives the first inequality. Let $A$ be the integral of $f^{1/2}|f'|\rho^{-1/2}$ over $D$. If $A=\infty$ we are done. If not, by Hölder's inequality with exponents $\frac32$ and $3$
$$J=\int_D\bigl(f^{1/2}|f'|\rho^{-1/2}\bigr)^{2/3}\rho^{1/3}\le A^{2/3}\Bigl(\int_D\rho\Bigr)^{1/3}\le A^{2/3}.$$
Suppose $A=J^{3/2}$. Then both inequalities are equalities. The second one gives $\int_D\rho=1$, so $\rho=0=\rho^*$ almost everywhere off $D$. The first one gives $f^{1/2}|f'|\rho^{-1/2}=k\rho$ almost everywhere on $D$ with a constant $k>0$, so $\rho=k^{-2/3}f^{1/3}|f'|^{2/3}$ there. Since $\int\rho=1$, $\rho=\rho^*$ almost everywhere. This was excluded.

*The density $\rho^*$.* Here $r=\lambda f^{2/3}/J$. Where $r\ge1$ the integrand is dominated by $Kf^{1/3}|f'|^{2/3}$ as in the upper bounds, and the limit of the integral is $cJ^{3/2}$. Where $r<1$ it is at most $2(f|f'|)^{2/3}r^{-2}=2J^2\lambda^{-2}|f'/f|^{2/3}$. This gives the first claim. The second one is remark 3 in section 4. $\square$

* *The limits are iterated.* For each fixed $\lambda$ Corollary 8 gives the limit in $n$. So there is a sequence $\lambda_n\to\infty$ for which the statements hold along $n$, if it grows slowly enough. This is right for one rule, and for the lower bound of Corollary 2.1 along a sequence of placements. For families $\mathcal F_n$ or placements with $o(T)$ nats the allowed speed depends on the family or placement. No rate is claimed.
* *A fixed $\varepsilon$.* Given (H), $\lambda^{1/2}(R(\lambda,\rho_\varepsilon)-O)\to c\int f^{1/2}|f'|\rho_\varepsilon^{-1/2}$, by the dominated convergence in the proof of (b). By (c) this is larger than $cJ^{3/2}$, unless $\rho^*=1$. It is at most $(1-\varepsilon)^{-1/2}cJ^{3/2}$.
* *If only the order of $\varphi(r)-C$ is known,* then $\rho^*$ has the best order, but it is not proved that $\rho^*$ is asymptotically the best density.
* *Another power.* If $r^p(\varphi(r)-C)\to c$ for some $p>0$, the same Hölder argument gives $\rho\propto f^{\frac1{1+p}-\frac13}|f'|^{2/3}$ and the least excess $c\lambda^{-p}\bigl(\int f^{\frac1{1+p}-\frac13}|f'|^{2/3}\bigr)^{1+p}$. By (E) and Proposition 3 only $p=\frac12$ is possible.

**In Lean.** `menu_score_lower`, `menu_score_attains`, `menu_score_unique` and `menu_sample_sharp` in [LawFinal](../lean/PhiFinite/LawFinal.lean), for nonuniform $f\in H^1[0,1]$, without the hypotheses (E) and (H). The limits are iterated: first $n\to\infty$ for fixed $\lambda$, then $\lambda\to\infty$. The lower bound compares densities of knots that do not depend on the sample. The proof differs from the one above in two places:

* Young's inequality at each point, with a price per knot, replaces Hölder's inequality. With $w=f^{1/3}|f'|^{2/3}$, $s$ knots per unit length and $A=\sqrt{J/\lambda}$ it is $w^{3/2}s^{-1/2}+\frac12A^3s\ge\frac32Aw$, with equality only for $s=w/A^2$.
* The integral $\int(f'^2/f)^{1/3}$ need not be finite, so the error for small $r$ cannot be integrated directly. The bound $\varphi(r)-C\ge\kappa(r+M)^{-1/2}$ for all $r>0$ is used. The shift $M$ costs a factor $(1-A^2Mf^{-2/3}/3)_+$, which tends to one by dominated convergence.

## 6. The line

Let $f\in H^1(\mathbb R)$ be a density, $J=\int f^{1/3}|f'|^{2/3}$, $\mathcal I=\int f'^2/f$. Partitions are locally finite with bounded bins.

**Proposition 12.** *(a)* $J\le\mathcal I^{1/3}$. But the limiting risk for quantiles of $\rho^*$ alone is infinite for the normal, Laplace and $t$ densities, for every $\lambda$. Here $G/T\to\lambda>0$. More generally, if $J<\infty$, $G/T\to\lambda$, $f'\ne0$ almost everywhere and $\int|f'/f|^{2/3}dx=\infty$, then $n^{2/3}\mathbb EL_{S_n}\to\infty$ for them.

*(b)* If $\int|f'|^{2/3}dx=\infty$, then $n^{2/3}\,\mathbb EL_{S_n}\to\infty$ for every deterministic sequence of sets with $O(T)$ points. Finite Fisher information does not exclude this case.

*Proof.* Theorems 2 and 5(i) hold on a fixed interval $[-K,K]$, for the loss on this interval. Their proofs use only $f\in H^1$ there, not that the mass is one.
(a) The first claim is Jensen's inequality for $\mathbb E|f'(X)/f(X)|^{2/3}$. At Lebesgue points with $\rho^*(x)>0$ the gap at $x$ has local length tending to $1/(\lambda\rho^*(x))$, by the argument in Lemma 7. (If $T|I|$ were larger than a large $K$, a part of local length $K$ around $x$ would have too much mass.) So (R1) holds on $[-K,K]$, and Theorem 5(i) gives a lower limit at least
$$\int_{-K}^K\kappa(x,\lambda\rho^*)dx\ge\int_{-K}^K\frac{f'^2}{12\lambda^2\rho^{*2}}dx=\frac{J^2}{12\lambda^2}\int_{-K}^K\Bigl|\frac{f'}f\Bigr|^{2/3}dx .$$
For the three densities $|f'/f|$ is $|x|$ up to a factor, constant, or of order $1/|x|$ for large $|x|$.
(b) $\kappa_*(a,b,s)\ge\frac{a^2}{12s^2}$. By Hölder $\int_{-K}^K|f'|^{2/3}\le(\int_{-K}^Kf'^2s^{-2})^{1/3}\lambda^{2/3}$ if $\int s\le\lambda$. So by Theorem 2 the lower limit is at least $\frac1{12\lambda^2}(\int_{-K}^K|f'|^{2/3})^3$ for each $K$. For the last claim let $f(x)=c|x|^{-5/4}(2+\sin x)$ for $|x|\ge1$, continued smoothly and positively. Then $f'^2/f\le K|x|^{-5/4}$ is integrable, and $|f'|^{2/3}\ge c'|x|^{-5/6}|\cos x|^{2/3}-K|x|^{-3/2}$ is not. $\square$

**Theorem 13 (a rule on the line).** Let $f\in H^1(\mathbb R)$ be a density with $\int(1+|x|)^4f'^2dx<\infty$. Let $\tau(x)=\frac12(1+|x|)^{-2}$, $0<\varepsilon<1$ and $G/T\to\lambda>0$. Let $\hat\rho^*$ be random densities on $\mathbb R$, computed from the sample in any way, with $\|\hat\rho^*-\rho^*\|_{L^1(\mathbb R)}\to0$ in probability. Let $S_n$ consist of the quantiles of $(1-\varepsilon)\hat\rho^*+\varepsilon\tau$ at $j/G$, $0<j<G$, and the points $\pm2^i$, $i\ge0$. Then with $\rho_\varepsilon=(1-\varepsilon)\rho^*+\varepsilon\tau$
$$n^{2/3}L_{S_n}\to\int_{\mathbb R}\kappa(x,\lambda\rho_\varepsilon(x))\,dx<\infty\quad\text{in }L^1 .$$
The statements of Theorem 11 about $R(\lambda,\rho_{\varepsilon_\lambda})$ and the lower bounds hold on the line with these $\rho_\varepsilon$.

The normal, Laplace and Cauchy densities and all $t$ densities with more than half a degree of freedom satisfy the condition. It implies $\int|f'|<\infty$, $\int|f'|^{2/3}<\infty$ and $J<\infty$, by Hölder's inequality. Finite Fisher information is not needed. The additional points inside the range of the sample number at most $2+2\log_2^+\max_i|X_i|$.

*Proof.* $f$ is bounded and tends to zero at infinity. $\kappa(x,\lambda\rho_\varepsilon)\le\frac{f'^2}{12\lambda^2\varepsilon^2\tau^2}+\lambda\rho_\varepsilon f$ is integrable. Let $K=2^{i_0}$ be large, with $\Pr(|X|>K/2)\le\frac14$.

*The middle.* On $[-K,K]$ the proof of Lemma 7 works with $\varepsilon\tau\ge\varepsilon\tau(K)$ in place of $\varepsilon$. That argument does not cover gaps that end at one of the additional knots $\pm2^i$. There are at most $4(i_0+1)$ of them in $[-K,K]$, each of length at most $A/T$. So their total length is $O(1/T)$, and they may be put into the exceptional set of (R1). So (R1) and (R2) hold on $[-K,K]$, and $\pm K\in S_n$. Theorem 5 is used on this interval, where $f$ has a mass below one. As in Proposition 12 this makes no difference: the proofs use only $f\in H^1$ there, and (M1) for short intervals. It gives that the least loss on $[-K,K]$, times $n^{2/3}$, tends to $\int_{-K}^K\kappa$ in $L^1$. For the lower bound note that (2.1) is a bound for every $H$.

*The shells.* Let $D_i=[2^i,2^{i+1})$, $i\ge i_0$. There $\tau\ge2^{-2i-5}$. The last quantile is at least $\varepsilon G/2-1$, since $\varepsilon\tau$ has mass $\varepsilon/(2(1+b))$ beyond $b$. So for large $n$ and $2^{i+1}\le\varepsilon G/2-1$ the gaps of $S_n$ in $D_i$ have local length at most $\ell_i=C_04^i$, $C_0=64/(\varepsilon\lambda)$. Let $i_n$ be the largest $i$ with $\ell_i/T\le2^i/8$. So $T/(8C_0)\le2^{i_n+1}\le T/(4C_0)=\varepsilon\lambda T/256$, and all $D_i$ with $i\le i_n$ are before the last quantile. For $i_0\le i\le i_n$ cut $D_i$ at points of $S_n$ into bins of local length in $[\ell_i,3\ell_i]$. The bias part of the cost of $D_i$ is at most $9\ell_i^2T\int_{D_i}f'^2\le9C_0^2T\int_{D_i}(1+x)^4f'^2$. The variance part is at most $\frac T{\ell_in}$ times a sum of $\sup_I|N(I)-nP(I)|^2$ over windows of local length $4\ell_i$ that overlap at most five times. By (M1) its mean is at most $\frac{KT}{\ell_i}P(D_i)\le\frac{KT}{C_0}P(D_i)$. The windows can be kept inside $D_i$.

*Beyond.* For $i>i_n$ use the bins $D_i$. Let $b=2^{i_n+1}$. The variance part has mean at most $\sum_{i>i_n}P(D_i)2^{-i}\le1/b\to0$. The bias part is at most $n\int_b^\infty f^2$. By Cauchy and Schwarz
$$f(x)^2\le\Bigl(\int_x^\infty|f'|\Bigr)^2\le m(x)\int_x^\infty(1+y)^{-4}dy\le\frac{m(x)}{3(1+x)^3},\qquad m(x)=\int_x^\infty(1+y)^4f'^2 .$$
So $n\int_b^\infty f^2\le\frac{T^3m(b)}{6b^2}\le KC_0^2\,m(b)\,T=o(T)$.

*Together.* The left half line is the same. After division by $T$ the tails have a mean whose upper limit is at most $K'(\int_{|x|>K}(1+|x|)^4f'^2+\Pr(|X|>K))$, with $K'$ independent of $K$. Let $K\to\infty$. For the lower bound drop the tails. $L^1$ convergence follows as in 3.4.

*Theorem 11.* The upper bounds hold with $r\ge\varepsilon\lambda\tau(f/f'^2)^{1/3}$, which gives $2\varepsilon^{-2}\lambda^{-2}\int f'^2\tau^{-2}$ for the part $r<1$. For the lower bounds let $R_*(\lambda)$ and $D(x,\mu)$ be defined as in 2.2 and in the proof of Theorem 2, with integrals over $\mathbb R$.

* *Theorem 2 and Corollary 2.1 on the line.* A placement with at most $(\lambda+o(1))T$ points has at most so many in $[-K,K]$. By step 3 of the proof on $[-K,K]$ the lower limit is at least $\int_{-K}^KD(x,\mu)dx-\mu\lambda$ for each $\mu>0$. The integrand is nonnegative. Let $K\to\infty$. Then step 4 gives $\int_{\mathbb R}D(x,\mu)dx-\mu\lambda\ge R_*(\lambda)-\varepsilon$ for a suitable $\mu$. Its hypotheses hold: $R_*(\lambda)<\infty$ for every $\lambda>0$, since $\kappa(x,\lambda\tau)$ is integrable, and outside a large set use $s$ equal to a small multiple of $\tau$ in the choice of near-minimizers.
* *Corollary 6 on the line.* Use Theorem 5(i) on $[-K,K]$ and let $K\to\infty$. The integrand $\kappa(x,s(x))$ is nonnegative.
* *The excess.* $\varphi_*(r)-C\ge c_*r^{-1/2}$ holds at each point, and Hölder's inequality in Proposition 3 and in the lower bounds of Theorem 11 holds on $\mathbb R$, since $J<\infty$. So nothing changes. $\square$

*The estimate $\hat\rho^*$.* Let $M_n\to\infty$ and let $\hat g$ satisfy $\int_{-M_n}^{M_n}(|\hat g-f|+|\hat g'-f'|)\to0$ in probability. Then $\hat\rho^*\propto\hat g_+^{1/3}|\hat g'|^{2/3}\mathbf 1_{[-M_n,M_n]}$ is allowed, by the proof of Corollary 8. If $\|\hat g-f\|_{H^1(\mathbb R)}\to0$ in probability, such $M_n$ exist, by Cauchy and Schwarz. *Not treated:* a data-driven $M_n$, and an estimated centre and scale of $\tau$.

**What survives on the line.** $J<\infty$ follows from finite Fisher information, and the excess $cJ^{3/2}\lambda^{-1/2}$ needs no range. But at a fixed $\lambda$ the condition is on $\int|f'|^{2/3}$, the rule $\rho^*$ alone fails, and a share with heavy tails is needed.

## 7. Simulation of the rules

Truncated normal density on $[0,1]$, mean $\frac12$, standard deviation $0.15$, $\varepsilon=0.1$. All losses come from an exact dynamic program. The scripts and their output are in [sim/placement](../sim/placement/README.txt): `phi_fine.cpp`, `phifun.py`, `limits.py`, `rules.py`.

**The limits.** $\varphi$ is simulated at 44 values of $r\in[0.1,150]$, with standard error at most $0.0005$ for $r\le40$ and $0.001$ above, from the difference of the costs of a long and a short interval of the same path. This removes the effect of the ends. Between the values $\log\varphi$ is interpolated by a cubic spline in $\log r$. For $r>25$ the form $C+br^{-1/2}$ is fitted. (Linear interpolation between few values is not good enough here, since $\varphi$ is steep for small $r$.) The limits are

| $G/T$ | uniform grid | $\rho_\varepsilon$ |
|---|---|---|
| 2 | 2.317 | 2.006 |
| 8 | 1.283 | 1.158 |

**Deterministic placements and the fixed sample size.** For a fixed partition the variance part of $n^{2/3}\,\mathbb EL$ is $\frac1T\sum_IP(I)(1-P(I))/|I|$. For a Poisson number of observations with mean $n$, and bins of height $N(I)/(n|I|)$, it is $\frac1T\sum_IP(I)/|I|$. So the fixed sample size lowers the mean by $\frac1T\sum_IP(I)^2/|I|\approx\frac1T\int f^2$. Here $\int f^2=1.884$. For the best partition this is only a heuristic. But it explains almost the whole difference to the limit. Standard errors are at most $0.002$ for $n\ge10^4$ and $0.003$ for $n=10^3$.

| $G/T$, placement | $n$ | mean of $n^{2/3}L_S$ | plus $\int f^2/T$ | Poisson | limit |
|---|---|---|---|---|---|
| 2, uniform | $10^3$ | 2.077 | 2.265 | 2.266 | 2.317 |
| | $10^4$ | 2.214 | 2.302 | 2.300 | |
| | $10^6$ | 2.296 | 2.315 | 2.314 | |
| | $10^7$ | 2.306 | 2.314 | 2.315 | |
| 2, $\rho_\varepsilon$ | $10^3$ | 1.793 | 1.981 | 1.976 | 2.006 |
| | $10^4$ | 1.899 | 1.987 | 1.984 | |
| | $10^6$ | 1.982 | 2.001 | 1.999 | |
| | $10^7$ | 1.993 | 2.002 | 2.001 | |
| 8, uniform | $10^3$ | 1.087 | 1.275 | 1.269 | 1.283 |
| | $10^4$ | 1.189 | 1.277 | 1.276 | |
| | $10^6$ | 1.262 | 1.281 | 1.283 | |
| 8, $\rho_\varepsilon$ | $10^3$ | 0.969 | 1.157 | 1.151 | 1.158 |
| | $10^4$ | 1.064 | 1.151 | 1.152 | |
| | $10^6$ | 1.137 | 1.156 | 1.155 | |

**The rules.** The pilot is a dyadic linear spline chosen by cross-validation on the same sample. Pilot (a) has $2\le2^j<2T$ cells, and its weights use $\max(\hat g,0.02)$. **This is not the cut of Lemma 10(b).** Pilot (b) has $1\le2^j\le T$ cells, and its weights use $\max(\hat g,\kappa_n)$ with $\kappa_n=2T^{-1/2}$, exactly as in Lemma 10. Entries are means of $n^{2/3}L_S$ minus the mean for the known $\rho_\varepsilon$ on the same samples, with standard errors in brackets. The proofs give the limit zero for the true weights and for both columns (b). Columns (a) are not covered word for word: `cvSpline_risk` has at most $T$ cells, and near the ends $f$ falls to $0.010$, below the cut $0.02$. The cut alone changes the limit by less than $0.0002$. The samples number 2000, 2000, 1000, 480.

| $G/T$ | $n$ | uniform grid | sample quantiles, true weights | (a) smooth rule | (a) weights, cut 0.02 | (b) smooth rule | (b) weights, cut $\kappa_n$ |
|---|---|---|---|---|---|---|---|
| 2 | $10^3$ | 0.288(7) | 0.037(5) | 0.148(5) | 0.178(6) | 0.136(5) | 0.534(7) |
| 2 | $10^4$ | 0.318(5) | 0.010(3) | 0.078(4) | 0.087(4) | 0.072(4) | 0.264(4) |
| 2 | $10^5$ | 0.318(5) | 0.006(3) | 0.030(4) | 0.033(4) | 0.029(4) | 0.147(3) |
| 2 | $10^6$ | 0.317(5) | 0.003(2) | 0.009(3) | 0.011(4) | 0.009(3) | 0.083(3) |
| 2 | limit | 0.311 | 0 | (0) | (0.000) | 0 | 0 |
| 8 | $10^3$ | 0.123(2) | 0.011(2) | 0.039(2) | 0.048(2) | 0.034(2) | 0.053(2) |
| 8 | $10^4$ | 0.126(2) | 0.002(1) | 0.022(1) | 0.023(1) | 0.020(1) | 0.024(1) |
| 8 | $10^5$ | 0.125(2) | $-0.001$(1) | 0.009(1) | 0.010(1) | 0.008(1) | 0.010(1) |
| 8 | $10^6$ | 0.124(1) | $-0.001$(1) | 0.002(1) | 0.002(1) | 0.002(1) | 0.004(1) |
| 8 | limit | 0.125 | 0 | (0) | (0.000) | 0 | 0 |

The recommended rule is (b), smooth. The cut $\kappa_n=2T^{-1/2}$ is $0.63$, $0.43$, $0.29$, $0.20$ for the four $n$. This is far too large at moderate $n$: with $G/T=2$ and $n=10^3$ the weights are worse than the uniform grid.

**What this does not test.**

* *The supremum over $S$ in Theorem 5.* The tables have one placement per rule. A small test: take 16 shifts of the uniform grid with $G/T=2$ on the same sample, and the least of the 16 losses. Its mean is below that of a fixed shift by $0.40$, $0.29$, $0.20$, $0.14$, $0.10$ for $n=10^3,\dots,10^7$. This is $1.3$ to $1.5$ times $T^{-1/2}$. So it is consistent with Theorem 5, but the convergence over all $S$ is much slower than that for one placement.
* *Other densities.* There is one density, which is smooth and has $\inf f>0$. Zeros of $f$, rough $f'$, and the line are not tested.
* *The lower bounds, the class of all placements in Corollary 2.1, large $\lambda$, and (H).*

## 8. Open, and where to look first

1. $\varphi_*=\varphi$, that is, equal spacing is best at every $r$. To first order as $r\to\infty$ this is proved ([uneven-menus.md](uneven-menus.md), in Lean on a mesh), so the lower bounds $R_*(\lambda)$ and $\inf_\rho R(\lambda,\rho)$ have the same first order excess.
2. Rates in $n$, so that $\lambda$ may grow at a given speed.

**A next reader should start with** the parts that no one else has read: Theorem 11(c), Lemma 5.1(c) as stated here, and the lower bounds on the line at the end of Theorem 13.
