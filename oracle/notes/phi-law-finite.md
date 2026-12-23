# The limit of $\sqrt r(\varphi(r)-C)$ with finite Gaussian chains only

**Status.** Paper plan, written by one agent. No referee has read it, no human has read it, and nothing of it is in Lean. It is not yet a finished proof. Lemmas 1, 6 and 7 and sections 3 and 8 are written out. The band bound in Lemma 8(c), steps (7.6) and (7.7), and the bookkeeping in 9.4 to 9.7 are sketches. Constants are only named. Section 11 lists what I did not check. The result is the last hypothesis of the Lean project, `ScoreWeight.PhiLaw`.

**Statement.** There is $c_H>0$ with $\sqrt r\,(\varphi(r)-C)\to c_H$ as $r\to\infty$ over the real numbers.

**Answer to the question.** I found no obstruction. The proof below uses no ground state, no Brownian motion on the line, no Bessel process and no value of $c_H$. The two price trick is replaced by a comparison of $r$ and $2r$. The unknown density $\beta$ cancels, because two nearly optimal chains have nearly the same total variation of the slope. The proof is not short. My estimate for Lean is 11000 to 17000 lines (section 10). The hardest part is Lemma 9, a finite form of Lemma 12 of [limit-constants.md](limit-constants.md). It is needed for the bound of $D(r)$ from above, and for the comparison of the kinks.

## 1. The five ideas

1. *One halving at a time.* Let $D(r)=\sqrt r(\varphi(r)-\varphi(2r))$. It is enough that $D(r)$ converges. Fine and coarse mesh differ only in the odd points, so the lost height at a knot is one normal step.
2. *The local constant is an alternating series.* The mean of (maximum of a walk) minus (maximum over even times) tends to $\gamma_2=\frac1{\sqrt{2\pi}}\sum_{k\ge1}\frac{(-1)^{k+1}}{\sqrt k}=0.2413$. The same holds for a walk with a fixed end, by the same formula. So no law of the path near a maximum is needed.
3. *Independence by windows.* Cut the line into windows of $N$ fine cells, $N$ fixed. Given the path outside one window and the increment over it, the slopes are fixed and the inside is a Gaussian bridge. After its first passage of the threshold the bridge starts afresh. This replaces the independence of $\kappa_p$ and the missed height.
4. *The kinks are compared by total variation.* $\sum|\kappa_p|$ is the total variation of the slope of the chain. The slope averages over cells of a fixed length $r_1$ are nearly the same for all nearly optimal chains. This is `slope_compare` with `second_mean`, which are in Lean. The curves themselves are not compared.
5. *First moment counts.* What can go wrong (clusters, near ties, knots at the end of a window) is counted by the probability that a walk stays on one side of a level. One case, flat isolated clusters, cannot be counted this way. There the height of the path is varied, with finitely many scales.

## 2. Model and constants

Let $\delta=\frac1{2r}$ be the fine mesh. $W$ is a walk on $\delta\mathbb Z\cap[0,\ell]$ with steps $\sqrt\delta g_k$. Points $k\delta$ with $k$ even form the coarse mesh. A chain has bins of length $L$, slopes $s$, and at a knot $p$ the kink $\kappa_p=s'-s$ and $\lambda_p=L+L'$. The cost is $F=\sum(\frac{L^3}{12}+\frac{(\Delta W)^2}L)$.

*Modified cost.* Fix $e\in(0,1]$ and let $\chi_k=1$ if $|g_{k-1}|>8$, else $0$. Put
$$F_*=F+e\delta\sum\frac1L+\sqrt{e\delta}\sum L(\chi_{\rm left}+\chi_{\rm right}).$$
This is the penalty and the tax of [wip/mesh-upper.md](wip/mesh-upper.md) with a small factor.

*Windows.* Fix an even $N$. Window $c$ consists of $N$ fine cells. A set $S$ of windows is *coarse*: in these the odd points are forbidden. $V(S)$ is the least $F_*$ over allowed chains and $P(S)$ the optimal chain. All bounds below hold for every fixed $S$, uniformly. Lean can write a forbidden point as a point with a large site cost, which does not depend on $W$.

**Lemma 1 (optimal knots, price).** At every interior knot of $P(S)$
$$LL'\ge\tfrac12\sqrt{e\delta},\qquad|\kappa|\le\tfrac32\lambda,\qquad\tfrac1L+\tfrac1{L'}\le\frac{2\lambda}{\sqrt{e\delta}} .$$
Also $0\le V(S)-\min F\le K\sqrt{e\delta}\,\ell+\frac{e\delta}\ell$, where the minimum is over the same allowed chains.

*Proof.* Remove the knot. As in Lemma 2 of mesh-upper.md
$$\frac{LL'}\lambda\kappa^2+\frac34\frac{e\delta\lambda}{LL'}\le\frac{LL'\lambda}4+\sqrt{e\delta}\,\lambda .$$
With $LL'=x\sqrt{e\delta}$ this is $\frac34\le\frac{x^2}4+x$, so $x\ge\frac12$. Then $\kappa^2\le\frac{\lambda^2}4+\frac{\sqrt{e\delta}\lambda^2}{LL'}\le\frac94\lambda^2$. The price is Lemma 3 there with the factor $e$. A site cost only falls when a knot is removed. $\square$

**Lemma 2 (large steps are rare).** $\mathbb E\sum_{p\in P(S)}\lambda_p(1+g_{p-1}^4)\le K_e\ell$ for $\delta\le\delta_e$.

*Proof.* Proposition 7 of mesh-upper.md has $g^2$ and no site cost. The site cost is the same for both paths in the swap, so Lemma 6 there does not change. The factor $e$ gives $K_e$. For $g^4$ use the levels $|g|\le2^{L/2}$ in cases 2 and 3. Then $g^4\le(\delta\lambda)^2$ in units of cells in case 2, and the tail in case 3 is still smaller than every power of $\delta$. In case 4 replace $1+q_{h'}$ by its square. $\square$

**The good knots.** Constants are fixed in this order, each one small or large depending on the ones before: $e,\zeta,\rho,\sigma,N$. Then $\delta$ is small depending on all of them, and $\ell$ is large depending on $\delta$. Item 1 of section 11 has the full list.
A knot $p$ is *good* if both bins are at least $\rho$, $|\kappa_p|\ge\sigma$, and $|s|,|s'|,\lambda_p\le Y$, with $Y=Y(\zeta)$. The *mass* of a set of knots is $\mathbb E\sum\lambda_p/\ell$. The total mass is at most $2$. The mass of the knots with a slope or $\lambda$ above $Y$ is at most $KY^{-1}$, from the bound for $\mathbb EF$.

## 3. Reduction

**Proposition 3 (main step).** There is a number $b_*\ge0$ with the following property. For every $\epsilon>0$ there is $R$ such that $|D(r)-b_*|\le\epsilon$ for $r\ge R$.

*The statement follows.* $\varphi(2^jr)\to C$ and $|D|\le K$ by `mesh_excess_upper`. So
$$\sqrt r(\varphi(r)-C)=\sum_{j\ge0}2^{-j/2}D(2^jr)\longrightarrow\frac{b_*}{1-2^{-1/2}} .$$
The limit is positive by `mesh_excess_lower`. $\square$

*Real $r$.* It is enough that $|D(r)-D(r')|\le\epsilon$ for $r,r'\ge R$ with a rational ratio. $\varphi$ is continuous on $(0,\infty)$ (`phi_cont`), so $D$ is, and the bound passes to all pairs. This is a Cauchy criterion, so $b_*$ exists. For a rational ratio both meshes lie in one common finer mesh. The two chains are then two partitions for the same path.

**Proposition 4 (local law).** Let $\beta(S)=\frac1\ell\mathbb E\sum_{p\in P(S)}|\kappa_p|$. For all $\epsilon>0$ there is $e_0$ such that for $e\le e_0$, small $\delta$ and large $\ell$
$$\Bigl|D(r)-2\sqrt{\tfrac12}\,\gamma_2\int_0^1\mathbb E\beta(S_\theta)\,d\theta\Bigr|\le\epsilon ,$$
where each window is in $S_\theta$ with probability $\theta$, independently. (Here $\sqrt\delta=\sqrt{1/2}\,r^{-1/2}$.)

**Proposition 5 (the kinks agree).** For all $e,\epsilon$ there is $R$ such that $|\beta(S)-\beta(S')|\le\epsilon$ for the chains of any two $r,r'\ge R$ with a rational ratio, any $S,S'$, and $\ell\ge\ell_0(r,r')$.

Propositions 4 and 5 give the Cauchy criterion. The unknown value of $\beta$ cancels.

## 4. The local constant

**Lemma 6 (rotation).** Let $x_1,\dots,x_k$ be real, $S_j$ the partial sums, $S_j^{(i)}$ those of the $i$th cyclic shift. Then
$$\sum_{i=1}^k\Bigl(\min_{1\le j\le k}S^{(i)}_j\Bigr)^+=S_k^+ .$$
*Proof.* If $S_k\le0$ both sides are $0$. If $S_k>0$, extend $S$ to all integers by $S_{j+k}=S_j+S_k$, and let $I_i=\min_{j\ge i}S_j$. Then $I_{i+1}-I_i=(\min_{j>i}S_j-S_i)^+$. Since $S_{j+k}>S_j$, the minimum over $j>i$ is attained for $j\le i+k$. The sum over one period is $S_k$. $\square$

*Consequences.* Let the increments be exchangeable. This includes a drift, and a walk conditioned on $S_n=x$. Let $M_n=\max_{0\le j\le n}S_j$.

* $\mathbb E(\min_{1\le j\le k}S_j)^+=\frac1k\mathbb ES_k^+$. By reversal $\mathbb EM_n=\sum_{k\le n}\frac1k\mathbb ES_k^+$.
* For even $n$ let $M_n^e$ be the maximum over even times and $D_n=M_n-M_n^e$. Pairs of steps are exchangeable too. So
$$\mathbb ED_n=\sum_{k=1}^n\frac{(-1)^{k+1}}k\,\mathbb ES_k^+ .\tag{4.1}$$
* Given $S_n=x$, $\frac1kS_k$ is normal with mean $\frac xn$ and variance $\frac1k-\frac1n$. So the terms in (4.1) decrease in absolute value. The sum lies between $0$ and $1+\frac{|x|}n$, and
$$\bigl|\mathbb E[D_n\mid S_n=x]-\gamma_2\bigr|\le\frac{K(1+|x|/\sqrt n)}{\sqrt n} .\tag{4.2}$$
 *Proof of (4.2).* The derivative of $\mathbb E(m+vg)^+$ in $v$ lies in $[0,\frac1{\sqrt{2\pi}}]$, and that in $m$ in $[0,1]$. The difference between the term and $\frac1{\sqrt{2\pi k}}$ is a function of $k$ that is monotone or of bounded variation $\frac K{\sqrt n}(1+\frac{|x|}{\sqrt n})$. The alternating sum of such a function is bounded by its variation.
* *Odd start.* Let $n$ be odd. Suppose the walk starts at a height $o\ge0$ over a level, and only the times $1,3,\dots,n$ count for the coarse maximum. Let $M_n^o=\max_{j\text{ odd}}S_j$. The loss is $o+M_n-\max(0,o+M_n^o)=M_n-M_n^o-(o+M_n^o)^-$. Now $M_n^o=S_1$ plus the maximum over even times of a walk with $n-1$ steps. So given $S_n=x$
$$\mathbb E(M_n-M_n^o)=\sum_{k=1}^n\frac{(-1)^{k+1}}k\,\mathbb ES_k^+-\frac xn ,$$
 and $\mathbb E(o+M_n^o)^-\le\mathbb E(M_n^o)^-\le K(1+\frac{|x|}{\sqrt n})n^{-1/2}$ by (4.3). So (4.2) holds for the odd start too, for every $o$. The limit does not depend on the phase.
* *Staying on one side.* Let $|\mu|\sqrt J\le1$. For a walk with drift $\mu$ and start $y\ge0$
$$\mathbb P(y+S_j\ge0\text{ for }1\le j\le J)\le\frac{K(1+y)}{\sqrt J}.\tag{4.3}$$
 *Proof.* $\mathbb E(\min_{j\le J+1}S_j)^+=\frac1{J+1}\mathbb ES_{J+1}^+\le\frac2{\sqrt{J+1}}$. Let $y\le1$. If the first step is in $[2,3]$ and the walk after it stays above $-y$ relative to its new start, then the minimum is at least $\frac12$. The first step is independent of the rest. For $y>1$ look only at the multiples of $\lceil y^2\rceil$. In the units of these blocks $y$ is at most $1$ and there are about $J/y^2$ steps. $\square$

**Lemma 7 (threshold).** Let $S$ be a walk with $N$ steps, $N$ even, conditioned on $S_N=x$, and $m\ge\max(0,x)$. Let $\tau$ be the first time with $S_\tau>m$. Then
$$\Bigl|\mathbb E[(M_N\vee m)-(M_N^e\vee m)]-\gamma_2\mathbb P(\tau\le N)\Bigr|\le\mathbb E\bigl[q(N-\tau,x-S_\tau);\tau\le N\bigr],$$
with $q(n,y)=\min(K+\frac{K|y|}{n\vee1},\frac{K(1+|y|/\sqrt n)}{\sqrt n})$. Moreover $\mathbb P(M^e_N\le m<M_N)\le\mathbb E[q(N-\tau,x-S_\tau);\tau\le N]$.

*Proof.* Given the walk up to $\tau$, the rest is a walk with $N-\tau$ steps conditioned on its end. Use (4.2), or the odd start with $o=S_\tau-m$. For the last claim: $\tau$ is odd and all later even points stay below $m$. Use (4.3) for the first half of the rest. $\square$

Numbers, from a small script that is not kept. Lemma 6 held for 2000 random sequences up to rounding. (4.1) was compared with $10^5$ bridges for $n=8,64,256$ and $x/\sqrt n=-2,0,2$. Eight of nine values agreed within two standard errors. For $n=256$, $x=0$ the simulation gave $0.2381\,(0.0011)$ and the formula $0.2416$, a difference of $3.2$ standard errors. A second run with $6\cdot10^5$ bridges and another seed gave $0.2414\,(0.0005)$, so this was chance. The ratio in Lemma 7 for a free walk is $0.236,0.236,0.239$ (errors $0.002$ to $0.01$) at $N=1024$ for $m/\sqrt N=\frac14,1,2$. The limit is $0.2413$.

## 5. Shapes of the path near a cluster

A *cluster* at threshold $\rho$ is a maximal run of knots with bins shorter than $\rho$ between them. Its size $d$ is the distance of its first and last knot. Its net kink $\kappa_C$ is the slope after it minus the slope before it. It is *isolated* if both outer bins are at least $\rho$. A single knot with two long bins is an isolated cluster of size $0$.

**(5.1) One side.** Let $q$ be an allowed coarse point in a bin of length at least $\rho$, at distance $u$ from the near end, $u\le\frac\rho2$. Insertion must not help. So the distance of $W(q)$ from the chord is at least $c\rho u$, if $u\ge K_{e,\rho}\sqrt\delta$. As $\delta\to0$ the steps are smaller than this gap for all $u\ge d_0$, for each fixed $d_0>0$. So $W$ minus the chord has a constant sign on $[d_0,\frac\rho2]$.

**(5.2) Extremum.** Let $C$ be an isolated cluster with $\kappa_C\ge\tau$, say, and size $d$. Replace it by one coarse point $t$ near it. This costs at most
$$-2\kappa_C\,(W(t)-W(i))+K_{\tau,\rho}\bigl(d+|t-i|+\sqrt\delta\bigr)+K_\rho(W(t)-W(i))^2$$
for any of its knots $i$. The first bracket contains the cubes, and the tax of $t$. So
$$W(t)\le W(i)+K(d+\sqrt\delta+|t-i|)\qquad(|t-i|\le\rho'),$$
with $\rho'=\rho'(\tau,\rho)$. For $\kappa_C\le-\tau$ take $-W$.

**(5.3) Kink at the end of a run.** Let $p$ have the bins $n<n'$, $\kappa_p\ge\tau$, $n'\ge\rho_1$, and let the run on the side of $n$ have length at least $d_0$ and bins at most $\rho_2$, with $\rho_2\le c\tau$. Then on both sides, for $u\le cd_0$, the height of $W$ over the line through $p$ with the slope of that side is not in $[0,c\tau\max(u,n)]$. *Proof.* Move $p$ by $u$, and drop the knots of the run that are closer than $2u$. The kink term gains $\frac{u\kappa^2}4$, the cubes lose at most $K\rho_2^2u$. For the height $y$ the change is at most $-\frac{u\kappa^2}4-y\kappa+\frac{4y^2}{u\vee n}+K\rho_2^2u$.

## 6. Counts

All counts are expected numbers per unit length. $K$ depends on $\rho$ and on the thresholds named, not on $\delta$, $\ell$, $S$. Only coarse points are used for the conditions, so $S$ does not matter.

**(6.1) Good knots.** Let $A$ be a set of fine points that does not depend on $W$. The expected number of good knots in $A$ is at most $K_{\rho,\sigma}\,\delta\,|A|$. *Proof.* (5.2) with $d=0$, and (4.3) on both sides: $\mathbb P\le K\frac\delta{\rho'}$ for each point. The factor $\mathbb E[1+g_{p-1}^4]$ may be included. The same bound holds if the condition is only asked up to $a\sqrt\delta$, with $K$ times $(1+a)^2$ and points replaced by blocks of $a^2$ points.

**Lemma 8 (few short bins).** (a) *The total length of the bins shorter than $\rho$ is at most $\omega(\rho)\ell$ in the mean, with $\omega(\rho)\to0$ as $\rho\to0$, uniformly in $\delta$ and $S$.*

(b) *Let $\tau,\rho$ be fixed. The number of isolated clusters with at least two knots, $|\kappa_C|\ge\tau$ and size at most $d_0$ is at most $K_{\tau,\rho}(\sqrt{d_0}+K_e\delta^{1/4})$.*

(c) *Let $\tau,\rho_1,\rho_2,d_1$ be as in (5.3). The number of knots $p$ as there with $n\le d_0$ is at most $K(\sqrt{d_0}+K_e\delta^{1/4})$.*

*Proof.* (a) Let $A\ge1$. *Long runs.* Suppose the bins on $[y,y+A\rho]$ are all shorter than $\rho$. By Lemma 1 the slope varies by at most $KA\rho$ there. So the second difference of the chain over this interval is at most $KA^2\rho^2$. Each of the three points is within $\rho$ of a knot. If the slope is at most $Y$, the second difference of $W$ is at most $4\,{\rm osc}_\rho(W)+4Y\rho+KA^2\rho^2$. It is normal with variance $A\rho$. So the probability is at most $KA^{-1/4}+K\sqrt{A\rho}\,(Y+A^{3/2}\rho)$. *Short runs.* They are next to a bin that is not shorter than $\rho$. Take scales $\rho_1>\rho_2>\dots>\rho_J$ with $\rho_{j+1}\le\rho_j/A^2$. For some $j$ the bins with lengths in $[\rho_{j+1},\rho_j)$ have total length at most $\frac\ell J$. Runs of bins below $\rho_{j+1}$ of length at most $A\rho_{j+1}$ next to such a bin have length at most $\frac{2A}J\ell$, and those next to longer bins at most $\frac2A\ell$. Take $A$ large, then $J\ge A^2$. The quantity is monotone in $\rho$, so the bound at $\rho_{j+1}$ holds at $\rho_J$.

(b) Let $d\in[D,2D]$. By Lemma 1 a bin next to a bin of length at most $Y$ is at least $\frac{\sqrt{e\delta}}{2Y}$, so $D\ge c_e\sqrt\delta$. Let $a=\max(D,\sqrt\delta)$ and use cells of length $a^2$. By (5.2) the path stays below $W(i)+Ka$ on the left up to $\rho'$, on the right, and between the first and the last knot. The two ends differ by at most $Ka$. By (4.3) the outer parts have probability $\frac{Ka}{\sqrt{\rho'}}$ each. The middle part has probability $K(\frac a{\sqrt D})^3$: stay on one side in the first third, the same in the last third, and hit a window of width $Ka$ with the middle third. There are $\frac1{a^2}\cdot\frac D{a^2}$ pairs of cells. The product is $\frac{K}{\rho'}\cdot\frac a{\sqrt D}$. This is $K\sqrt D$ for $D\ge\sqrt\delta$ and $K\sqrt{\delta/D}\le K_e\delta^{1/4}$ below. Both sum over dyadic $D$.

(c) The same count. By (5.3) the path is on one side of the line through $p$ from the scale $a$ on, on both sides. The step between $p$ and the next knot is again a middle part. After it the path stays on one side up to $cd_1$. The product is $\frac K{\sqrt{\rho_1d_1}}\cdot\frac a{\sqrt D}$. For $n<K\sqrt\delta$ the walk can jump over the forbidden band. The band has width $c\tau n\ge c'\sqrt\delta$. The probability to avoid a band of fixed width $b$ (in steps) for $J$ steps is still at most $\frac{K_b}{\sqrt J}$, by the last visit to the band: $\sum_{j\le J}\mathbb P(S_j\in\text{band})\inf\mathbb P(\text{avoid it for }J\text{ steps})\le1$. $\square$

**Lemma 9 (flat isolated clusters are rare).** Fix $\rho$. The number of isolated clusters with size at most $d_0$ and $|\kappa_C|\le\sigma$ is at most $\omega_\rho(d_0,\sigma)+o(1)$ as $\delta\to0$, with $\omega_\rho\to0$ as $d_0,\sigma\to0$.

A first moment bound gives only $K_\rho$ here. This is the point where all simple counts stop. The proof is section 7.

**Corollary 10 (kinks with a short bin).** Let $\mathcal M(\rho_0)=\frac1\ell\mathbb E\sum_p|\kappa_p|1\{p\text{ has a bin shorter than }\rho_0\}$. Then $\mathcal M(\rho_0)\le\omega(\rho_0)+o(1)$ as $\delta\to0$, with $\omega(\rho_0)\to0$ as $\rho_0\to0$.

*Proof.* Let $n\le n'$ be the bins of $p$, $n<\rho_0$. If $n'<\rho_1$, then $|\kappa_p|\le3\rho_1$ and $\lambda_p<2\rho_1$, and the sum of these $\lambda_p$ is at most twice the length of the bins shorter than $\rho_1$. This is Lemma 8(a). There are at most $2/\rho_1$ knots with $n'\ge\rho_1$ per unit length. Those with $|\kappa_p|\le\tau$ give at most $2\tau/\rho_1$. Let $|\kappa_p|\ge\tau$, and take $\rho_2\le c\tau$ small. Consider the cluster of $p$ at threshold $\rho_2$. If its size is at most $d_1$, it is isolated and has at least two knots. Lemma 8(b) or Lemma 9 applies, with $\rho=\rho_2$. If not, Lemma 8(c) applies. $|\kappa_p|$ is at most $\frac32\lambda_p$, and $\sum\lambda_p^3$ has bounded mean, so small numbers give small sums. The order is $\rho_1,\tau,\rho_2,d_1,\rho_0$. $\square$

## 7. Proof of Lemma 9

Fix an interval $J$ of length $\frac\rho8$. Let $J_0$ be its middle third, $\psi=1$ on $J$, $\psi=0$ outside the $\frac\rho8$-neighbourhood, linear between. For $\theta\in[0,1]$ let $W^\theta=W+\theta\psi$ and let $v(\theta)$ be the least $F$ for $W^\theta$ over allowed chains. Let $\Gamma$ be the set of $\theta$ for which the optimal chain of $F_*$ for $W^\theta$ has a cluster as in Lemma 9 inside $J_0$, with slopes at most $Y$. The laws of $W^\theta$ and $W$ have densities with bounded second moments (`dens_second`). So it is enough to bound $\mathbb E|\Gamma|$. The parts $F_*-F$ of the bins that change are at most $K_{e,\rho}\sqrt\delta$, and we have $\delta\to0$ first. I leave these errors out.

**(7.1)** *$v''\le K_\rho$ in the sense of semiconcavity.* For a fixed chain the cost is quadratic in $\theta$ with second derivative $2\sum\frac{(\Delta\psi)^2}L\le2\int\psi'^2$.

**(7.2)** *If $\theta\in\Gamma$, then $v(\theta-h)\le v(\theta)+2\sigma h+K_\rho h^2$ for $h>0$.* Use the same chain. Only the two outer bins change. So the left derivative of $v$ at $\theta$ is at least $-2\sigma$.

By (5.1) the path minus the chord has a sign on each side of the cluster at distances in $[d_0,\frac\rho2]$.

**(7.3)** *Same signs, say negative.* Call the cluster *regular at scale $h$* if on both sides the path first reaches the depth $h$ under the chord at a distance in $[bh^2,\frac{h^2}b]$. In this case $v(\theta+h)\le v(\theta)-c\rho^2bh^2$, if $d_0$ and $\sigma$ are small compared with $h^2$. *Proof.* $W^{\theta+h}$ meets the old line on the left and on the right at distances at least $bh^2$. Use these two points in place of the cluster. The squares change by $O(\sigma+d_0)$, the cubes fall by at least $c\rho^2bh^2$.

**(7.4)** *A gap.* If $\theta\in\Gamma$ is regular at $h$, then some interval $I\subset[\theta,\theta+2h]$ of length $c_1h$ does not meet $\Gamma$, with $c_1=c_1(\rho,b)$. *Proof.* By (7.3) $v'\le-2c_2h$ at some point $t\in[\theta,\theta+h]$. By (7.1) $v'\le-c_2h$ on $[t,t+c_1h]$. By (7.2) $v'\ge-2\sigma$ at points of $\Gamma$, and $2\sigma<c_2h$.

**(7.5)** *Gaps at many scales give small measure.* Let $h_j=B^{-j}$, $1\le j\le M$, with a large integer $B=B(c_1)$. Suppose every point of $\Gamma'\subset\Gamma$ has a gap as in (7.4) at $\frac M2$ of the scales. Then $|\Gamma'|\le K(1-c_1')^{M/K}$. *Proof.* Take nested grids with cells of length $4h_j$, and the same grids shifted by a third of a cell (choose $B\equiv1$ mod $3$). For one of the two grids the gap at $\theta$ lies in the cell of $\theta$ at $\frac M4$ of the scales. Let $\theta$ be uniform and look at its cells one after the other. Each time a cell contains a gap, $\theta$ falls into the gap with conditional probability at least $c_1'$. Points of $\Gamma'$ never do.

**(7.6)** *Most clusters are regular at most scales.* Cut $J$ into cells of length $d_0$. By (5.1) the cell of the cluster has the property $\mathcal I$: on both sides, at distances in $[d_0,\rho']$, the path is under its value in the cell, up to $K\sqrt{d_0}\,a+Y|t|$, $a\ge1$. By (4.3) the expected number of cells with $\mathcal I$ is at most $K_\rho a^2$, and the oscillation in cells above $a\sqrt{d_0}$ costs $Ke^{-ca^2}$. Given $\mathcal I$ the path is irregular at the scale $h$ with probability at most $\omega(b)$, $\omega(b)\to0$ as $b\to0$, for $h^2\ge Kd_0$. The reason: before the time $bh^2$ it must rise by $h$, and it must not stay under the depth $h$ until $\frac{h^2}b$. Both are products of (4.3) and one further factor, by the Markov property. So the expected measure of the $\theta$ that are irregular at $\frac M2$ scales is at most $K_\rho a^2\omega(b)$.

**(7.7)** *Opposite signs.* Then $W+Yt$ has an approximate point of increase in $J$: a cell such that the path is below its value there on the left and above it on the right, up to $a\sqrt{d_0}$, at distances up to $\rho'$. The probability is at most $\frac{K_{\rho,a}}{\log(\rho'/d_0)}$. *Proof* (Dvoretzky, Erdős and Kakutani, in the form of Peres). Let $T$ be the first such cell. The event $\{T=q\}$ is an event of the path up to $q$ and the event that the path after $q$ stays above. So after $T$ the path is a walk conditioned to stay above its start. The expected number of approximate points of increase after $T$, with larger constant and half the range, is at least $\sum_{k\le n}\frac ck$, with $n=c\frac{\rho'}{d_0}$. The unconditional expected number is at most $K$. Divide.

*Conclusion.* Choose $a$ large, $b$ small, $M$ large, then $d_0$ and $\sigma$ small, then $\delta\to0$. For positive signs use $\theta-h$ in place of $\theta+h$. So $\mathbb E|\Gamma|\to0$, and by the density bound so does the probability of such a cluster in $J_0$. Sum over a covering by $J_0$. $\square$

*Remark.* This is Lemma 12 of limit-constants.md with a finite number of scales. Its step (3), a statement for all points of the path, is replaced by the count (7.6). The density point is replaced by (7.5).

## 8. Proof of Proposition 5

Let $H$ be a number of cells with $H\delta=r_1$. For a chain $\pi$ let $m_k(\pi)$ be the mean slope on the $k$th interval of length $r_1$, and $T(\pi)=\sum_k|m_{k+1}-m_k|$.

**Step 1.** $0\le\sum_p|\kappa_p|-T(\pi)\le2\sum_p|\kappa_p|1\{p\text{ has a bin shorter than }3r_1\}$. *Proof.* $T$ is at most the total variation of the slope. A knot whose bins are both at least $3r_1$ is the only knot in three intervals around it. It contributes $|\kappa_p|$ to $T$. So by Corollary 10 the means differ by at most $(2\omega(3r_1)+o(1))\ell$.

**Step 2.** *Let $\pi,\pi'$ be partitions of the common fine mesh, functions of the path and of $S$, with $\mathbb E[F(\pi)+F(\pi')-2\min F]\le x\ell$. Then for all $\vartheta,r_1$ there are $x_0,\delta_0,\ell_0$ such that $\mathbb E\sum_k|m_k(\pi)-m_k(\pi')|\le\vartheta\ell$ for $x\le x_0$, $\delta\le\delta_0$, $\ell\ge\ell_0$.*

*Proof.* Take blocks of length $l$. By `flat_prob` and `no_pin` (`SharpCount/Pins.lean`) a block has, with probability near $1$, a flat point $P$ near its left end and $Q$ near its right end. Adding both to a partition costs at most $6\gamma$ each. (`pin_cut` with $\eta=0$ states this for optimal chains, and its proof works for every partition.) Let $z,z'$ be the excess of the new partitions on $[P,Q]$. By `local_excess` $\sum_{\rm blocks}(z+z')\le{\rm exc}(\pi)+{\rm exc}(\pi')+\frac{24\gamma}l\ell$. By `slope_compare` with $\pm t$, for an interval $k$ between $P$ and $Q$
$$2tr_1|m_k(\pi)-m_k(\pi')|\le{\rm second}(t)+{\rm second}(-t)+z+z' .$$
By `second_mean` the mean of the first two is at most $2Ct^2$. The points $P,Q$ do not depend on the path on the interval, by `pick_shift`. So the mean of $|m_k-m_k'|$ is at most $K_{r_1}(t+\frac{z+z'}t)$ on average. The new knots change the slope only in the bins that contain them. Their total length is at most $(\frac{2\ell}l)^{2/3}(\sum L^3)^{1/3}\le K\ell\,l^{-2/3}$. The slopes there are controlled by the bound for the energy and Cauchy and Schwarz. Order: $t$, $\gamma$, $l$, $x$, $\delta$. $\square$

**Step 3.** For the chains of $r$ and $r'$ the excess is small. $\frac1\ell\mathbb EV(S)\le\frac1\ell\mathbb E\min F_{\rm coarse}+K\sqrt{e\delta}\to\varphi(r)+K\sqrt{e\delta}$ as $\ell\to\infty$, and $\frac1\ell\mathbb E\min F\ge C$ on every mesh. So $x\le K(r^{-1/2}+r'^{-1/2})$ by `mesh_excess_upper`.

Choose $r_1$ in Step 1, then $R$ in Step 2. This proves Proposition 5. $\square$

The same argument gives

**Lemma 11 (few near ties).** Let $z_0>0$. Call a knot $p$ of $P(S)$ with both bins at least $\rho$ *tied* if there is an allowed chain with $F_*\le V(S)+z_0$ (also with $S$ changed in the window of $p$) whose mean slope on one of the two intervals at distances in $[\frac\rho4,\frac\rho2]$ from $p$ differs by at least $\sigma'$ from the slope of $P(S)$ there. The number of tied knots per unit length is at most $\omega(z_0)+o(1)$ for fixed $\rho,\sigma'$, with $\omega(z_0)\to0$ as $z_0\to0$.

*Proof.* `slope_compare` holds for all chains with small excess at once, for one path. So the indicator that an interval has such a chain is at most $\frac{{\rm second}(t)+{\rm second}(-t)+2z+z_0+K\sqrt\delta\,l}{2tr_1\sigma'}$. Sum over the intervals. Each interval belongs to at most two knots with such bins. $\square$

## 9. Proof of Proposition 4

**9.1 Interpolation.** Let $f(\theta)=\mathbb EV(S_\theta)$ and $G_c(S)=V(S\cup c)-V(S\setminus c)\ge0$. $f$ is a polynomial and $f'(\theta)=\sum_c\mathbb EG_c(S_\theta)$. By Lemma 1 $\frac{f(1)-f(0)}\ell$ is $\varphi(r)-\varphi(2r)$ up to $K\sqrt{e\delta}+o_\ell(1)$. $G_c$ and all quantities below do not depend on whether $c\in S$. So a sum over $c$ may be restricted to $c\notin S$ with the factor $\frac1{1-\theta}$, and to $c\in S$ with $\frac1\theta$.

**9.2 Crude bound.** Move the odd knots of $P(S\setminus c)$ in $c$ one step to the left. As in Lemma 4 of mesh-upper.md, summed over $c$,
$$G_c\le K\sum_{p\in P(S\setminus c)\cap c}\Bigl(\sqrt\delta|\kappa_p||g_{p-1}|+\delta g_{p-1}^2\bigl(\tfrac1L+\tfrac1{L'}\bigr)\Bigr)+{\rm err}_c,\qquad\sum_c\mathbb E\,{\rm err}_c=o(\sqrt\delta)\,\ell. \tag{9.1}$$
By Lemma 1 the bracket is at most $K_e\sqrt\delta\lambda_p(1+g_{p-1}^2)$. By Lemma 2 and Cauchy and Schwarz a set of knots of mass $\mu$ gives at most $K_e\sqrt{\delta\mu}\,\ell$.

**9.3 Bad knots give little.** *The knots that are not good give at most $\zeta\sqrt\delta\,\ell$ in (9.1), for small $\rho$, then small $\sigma$, then small $\delta$.* Cases, with the bins $n\le n'$:

* A slope or $\lambda_p$ above $Y$: small mass.
* $n'<\rho_1$: small mass by Lemma 8(a).
* $n'\ge\rho_1$ and $|\kappa_p|\le\sigma$: there are at most $\frac2{\rho_1}$ per unit length. The first term in (9.1) is small for $\sigma\ll\rho_1$. The second is considered next.
* $n<\rho$ and $|\kappa_p|\ge\sigma_1$: small number by Corollary 10. For $|\kappa_p|<\sigma_1$ see the line above, with $\sigma_1$ chosen before $\rho$.
* *The second term.* If $n\ge B\sqrt\delta$ it is at most $\frac{2\sqrt\delta}Bg^2$. Let $n<B\sqrt\delta$, and let $n_2$ be the bin behind the short bin. If $n_2\le\rho_4$, then $n\ge\frac{\sqrt{e\delta}}{2\rho_4}$ by Lemma 1, and the term is at most $\frac{K\rho_4}{\sqrt e}\sqrt\delta g^2$. If $n_2>\rho_4$, then the two knots are an isolated cluster of size less than $B\sqrt\delta$. The number of these tends to $0$ by Lemma 8(b) and Lemma 9.

So Lemma 9 is used twice, here and in Corollary 10. It is needed for the bound of $D(r)$ from above. For the bound from below it enters only through Proposition 5.

**9.4 One window.** Fix $S$ and $c=[a,b]$, and the path outside $c$. Let $X_j$ be the walk inside $c$ in units of $\sqrt\delta$, $X_0=0$. The path is *calm* if $\max|X_j|\le A\sqrt N$. Let $\mathcal H_c$ be the event (of the path outside and of $X_N$) that for some calm inside $P(S\setminus c)$ or $P(S\cup c)$ has a good knot in $c$ that is not tied, with $z_0=K_{A,N,e}\sqrt\delta$. Let $\kappa_c$ be its kink.

*The model.* Consider the chains with exactly one knot in $c$ and with bins of length at least $\frac\rho2$ there, and the chains without a knot in $c$. Let $\hat G_c$ be the difference of the two minima (window coarse, window fine). On $\mathcal H_c$ and for every calm inside
$$\hat G_c\in2\sqrt\delta\,\bigl(|\kappa_c|\pm K\sigma'\bigr)\bigl[(M\vee m)-(M^e\vee m)\bigr]\pm K_{\rho,Y}N\delta,\tag{9.2}$$
where $M,M^e$ are the maxima of $\pm X$, and $m$ depends only on the outside and on $X_N$. The two ends of $c$ are coarse points and count as outside, so $m\ge\max(0,\pm X_N)$.

*Proof.* Two calm insides change the cost of a chain with slopes at most $Y$ by at most $K\sqrt\delta$ with $K=K_{A,N,e}$. (By Lemma 1 the slopes next to a short bin are bounded too.) So the optimal chain for one inside has excess at most $z_0$ for the other. Since the knot is not tied, all these chains have the slopes $s,s'$ up to $\sigma'$ on both sides of $c$. For a chain with one knot $p\in c$ with long bins, the cost depends on $X_p$, $X_N$ and $p$. The derivative in $X_p$ is $-2\sqrt\delta(\kappa_c\pm2\sigma')$ up to $K\frac{\sqrt{N\delta}}\rho\sqrt\delta$. The dependence on $p$ itself is at most $K_{\rho,Y}N\delta$. The minimum over the outer knots is again a monotone function $\Psi(X_p)$ with a derivative in this range. So the minimum over $p$ is $\Psi$ of the maximum. The chains without a knot in $c$ give a number that depends on the outside and $X_N$. $\square$

Since $N\delta\ll\sqrt\delta$, the last error in (9.2) is negligible: the windows in which a chain within $K N\delta$ of the optimum has a good knot have bounded number per unit length, by (6.1).

**9.5 The mean.** Given the outside and $X_N=x$, the inside is a bridge. By Lemma 7 and (9.2)
$$\sum_c\mathbb E[\hat G_c;\mathcal H_c]=2\gamma_2\sqrt\delta\sum_c\mathbb E\bigl[|\kappa_c|;\mathcal H_c,M>m\bigr]+{\rm error}.$$
*The errors*, per unit length and divided by $\sqrt\delta$:

* $K\sigma'$ times the number of windows in $\mathcal H_c$ with $M>m$.
* Insides that are not calm: $\mathbb P(\mathcal H_c)$ sums to at most $K_\rho A^2$ by (6.1) with slack, and the conditional probability is at most $Ke^{-cA^2}$.
* First passage in the last $n_0$ cells: then the best knot of the model is there. By (6.1) this number is at most $K_\rho\frac{n_0}N$.
* First passage earlier: at most $\frac{KA}{\sqrt{n_0}}$ times the number.

So choose $A$, then $n_0$, then $N$, then $\sigma'$, then $\delta$. The same errors bound $\sum_c\mathbb E[|\kappa_c|;M^e\le m<M]$, by the last claim of Lemma 7.

**9.6 From the model to $G_c$.** $M>m$ means that the model has its best knot in $c$. Let $\mathcal B_c$ be the event that $P(S\setminus c)$ or $P(S\cup c)$ has a knot in $c$ that is not good, or tied, or that the inside is not calm. Outside $\mathcal B_c$ we have $G_c=\hat G_c$ if a good knot is present, and $G_c=0$ if none of the two chains has a knot in $c$.

*What is small is the kink, not the number.* Knots with a short bin and no kink are typical, so the number of windows in $\mathcal B_c$ is not small. But the following is small:
$$u=\sum_c\mathbb E\bigl[|\kappa_c|;\mathcal H_c\cap\mathcal B_c,\ M>m\text{ or one of the chains has a good knot in }c\bigr]/\ell .$$
*Proof.* $\kappa_c$ is the change of the slope across $c$ between the distances $\frac\rho4$ and $\frac\rho2$ on both sides. Since there is no tie, it is up to $K\sigma'$ the same for the chains $P(S\setminus c)$ and $P(S\cup c)$. So $|\kappa_c|$ is at most the sum of the $|\kappa_p|$ of the cluster at $c$, for the chain that has a knot in $c$ that is not good. These sums are at most $\mathcal M(\rho)$, plus $\frac{2\sigma}\rho$ for flat single knots, plus the mass of the knots above $Y$. Tied knots and insides that are not calm have small number. It remains to see that a cluster is not counted often. Restrict to $c\notin S$ (or to $c\in S$ for the coarse chains). Of two windows at distance less than $\frac\rho2$ at most one has $M>m$. Indeed let $\hat v_c$ be the best value with one knot in $c$ and long bins, and $a_c$ the best value without a knot in $c$. If $\hat v_c<a_c$ and $\hat v_{c'}<a_{c'}$, then $\hat v_c<a_c\le\hat v_{c'}<a_{c'}\le\hat v_c$, a contradiction. A good knot is the only knot within $\rho$. $\square$

*From above.* $\sum_c\mathbb EG_c\le\sum_c\mathbb E[\hat G_c;\mathcal H_c]+\sum_c\mathbb E[G_c;\mathcal B_c]$. In the last sum use (9.1). Knots of $P(S\setminus c)$ that are not good are treated in 9.3. If $P(S\setminus c)$ has a good knot $p$ in $c$ and only $P(S\cup c)$ is bad, then the term is $K\sqrt\delta|\kappa_c||g_{p-1}|$. Split at $|g_{p-1}|=T$. This gives at most $K\sqrt\delta(Tu+K_eT^{-3})\ell$, by Lemma 2.

*From below.* $\sum_c\mathbb EG_c\ge\sum_c\mathbb E[\hat G_c\wedge T\sqrt\delta|\kappa_c|;\mathcal H_c]-T\sqrt\delta u\ell$. The truncation at a large $T$ changes $\gamma_2$ by at most $\omega(T)$. For this one needs that $\mathbb E[D_n;D_n>T]$ is small uniformly in $n$ and $|x|\le A\sqrt n$. It follows from (4.3) on both sides of the maximum with a step larger than $T$ at it.

*The kinks.* In the same way $\sum_c\mathbb E[|\kappa_c|;\mathcal H_c,M>m]$ is $\sum_c\mathbb E\sum_{p\in P(S\setminus c)\cap c}|\kappa_p|$ up to a small error, and with $M^e>m$ it is the same for $P(S\cup c)$. The two differ by little (end of 9.5). So both are $\ell\,\mathbb E\beta(S_\theta)$ up to a small error, for $\theta\in[\theta_0,1-\theta_0]$, with errors multiplied by $\frac1{\theta_0}$.

**9.7 The ends of $[0,1]$.** $f(\theta_0)-f(0)$: round the knots of $P(\emptyset)$ in the windows of $S_{\theta_0}$. $S$ is independent of $P(\emptyset)$. So by (9.1) this is at most $K_e\sqrt{\delta\theta_0}\,\ell$. $f(1)-f(1-\theta_0)$: round the knots of $P(S)$ in the windows that are not in $S$. These windows are a random set of density $\theta_0$, independent of $W$. By (6.1) the good knots in them have mass at most $K_\rho\theta_0$, and the others have mass or contribution at most $\zeta$. So choose $\zeta$ and $\rho$, then $\theta_0$, and then a new smaller pair $\zeta',\rho'$ for 9.4 to 9.6 with $\zeta'\ll\theta_0$.

This proves Proposition 4. $\square$

## 10. Lean

| Package | Content | Uses from Lean | Lines |
|---|---|---|--:|
| P1 | Section 3: `PhiLaw` from Propositions 4 and 5, rational ratios | `phi_cont`, `phi_refine`, `mesh_excess_upper`, `mesh_excess_lower`, `gridC_tendsto` | 300 |
| P2 | Lemma 6, exchangeability, (4.1) to (4.3) | `gaussLaw_comp`, `stay` and `stay_eq` in `MeshExcess/LowerWalk` | 900 |
| P3 | Lemma 7: bridge, first passage, odd start, truncation | the block swap of `UpperSwap` for the bridge | 800 |
| P4 | Lemmas 1 and 2 with $e$, site cost, fourth power | all of `MeshExcess/Upper*` (about 2800 lines) as a pattern | 1000 |
| P5 | (5.1) to (5.3), one path | `cut_change`, `inner_knot`, `stepOf_split` | 700 |
| P6 | (6.1) and Lemma 8 | `bent_prob`, `smooth_prob`, `block_max`, P2 | 1700 |
| P7 | (7.1) to (7.6) | `lintegral_shift`, `dens_second` | 1500 |
| P8 | (7.7), approximate points of increase | `barrier`, `stay_append` for the lower bounds | 700 |
| P9 | Section 8 and Lemma 11 | `slope_compare`, `second_mean`, `pick_shift`, `pin_cut`, `flat_prob`, `no_pin`, `local_excess` | 1100 |
| P10 | 9.1 to 9.3, 9.7 | `round_le`, `extra_sum` | 900 |
| P11 | 9.4 to 9.6 | P3, P9 | 1500 |
| | Sum | | 11100 |

In earlier plans of this project the files became up to one and a half times as long. So I expect 11000 to 17000 lines.

*Order of work.* P2 and P3 are independent, elementary and safe. P9 is mostly a new use of existing lemmas. P7 with P8 and P11 carry the risk. They should be written out in full and refereed before any Lean. Lemma 9 can be done first, because it does not depend on the rest except (4.3) and (5.1).

*Contract.* Propositions 4 and 5, Corollary 10 and Lemma 9 are good interfaces. With them as hypotheses P1 can be checked in Lean at once.

*The route with ground states.* The paper proof in limit-constants.md needs in Lean: Brownian motion or limits of walks on the whole line, existence and uniqueness of the ground state, the local limit (Lemma 9 there), Lemmas 10 to 14, and section 4.4 of mesh-excess.md, which is not the proof in Lean. My guess, without a plan, is 10000 to 15000 lines. It does not avoid Lemma 12, and Denisov's theorem and Bessel processes are not in Mathlib as far as I know. I did not search Mathlib for this note. So I would not take it. A cheaper mix is possible: sections 3, 4, 8 and 9 here, with Corollary 10 and Lemma 9 replaced by a compactness argument with ground states. This saves P7 and a part of P6, and it costs the ground state.

## 11. What is not checked

1. *Nobody else has read this.* The constants are not computed. In 9.4 to 9.7 the order of the choices is the main thing to referee: $e$; $\zeta,\rho,\sigma$; $\theta_0$; $\zeta',\rho',\sigma$ again; $A,n_0,N,\sigma'$; $\delta$. I found no circle. $K_e$ in Lemma 2 does not depend on $\rho$. This is essential, and it is why the tax is kept.
2. *Lemma 2 with $g^4$ and with a site cost.* I checked which steps change, not each constant.
3. *(5.3) and Lemma 8(c)* have the most cases: the path may be above or below the line on each side, and at scales below $\sqrt\delta$ it may jump. The bound by the last visit needs that the probability to avoid the band is comparable for all starting points in the band. This is true for normal steps after a truncation, but I did not write it.
4. *(7.6).* The conditional probability of irregularity is a sketch. It needs upper bounds of the type (4.3) in three stages, and it needs them uniformly in the slope up to $Y$.
5. *(7.7)* needs lower bounds for the walk conditioned to stay positive, with a constant slack. The version with slack is standard for Brownian motion, but I have no reference for this exact form.
6. *Lemma 11 is used for chains that are optimal for another inside of the window.* The definition of a tie contains this case. The measurability of $\mathcal H_c$ (a supremum over calm insides) is easiest with an outer measure or a countable dense set.
7. *The class of the model.* On $\mathcal H_c$ the best chain may have long bins at $c$ and a cluster farther away. This does not matter for (9.2), since only the slopes next to $c$ enter. A cluster between $\frac\rho4$ and $\frac\rho2$ of $c$ is excluded because the bins of the model are at least $\frac\rho2$. If $P(S\setminus c)$ is good and $P(S\cup c)$ has its knot in the next window, then the second chain has no knot in $c$ and is contained in $m$.
8. *Numbers.* Only (4.1), Lemma 6 and Lemma 7 were tested. The claims on clusters were not simulated. A simulation of the number of flat isolated clusters of size below $\sqrt[4]\delta$ for $r=2^6,\dots,2^{14}$ would be a cheap test of Lemma 9 before any Lean work.

## 12. The routes in the question

* *(a) Rigidity as uniqueness in both halves.* This works, but for the slopes and not for the curves. Closeness of the curves (the form (R) in section 15.2 of limit-constants.md) does not control the kinks: two close knots with opposite kinks change the curve very little and the sum of the kinks by a constant. The total variation at a fixed scale does not see such pairs. Corollary 10 shows that they are rare. (R) itself is not needed.
* *(b) Density of isolated kinks with a chain on a fixed coarse mesh.* I first tried to compare the chain of $r$ with the chain on a fixed mesh $\frac1{r_0}$. It fails. The coarse chain has excess of order $r_0^{-1/2}$. So a knot that splits a coarse bin into $\alpha$ and $\beta$ is only known to have $\alpha\beta\le Kr_0^{-1/4}$ by `inner_knot`, while the coarse bins may be as short as $\frac1{r_0}$. Two chains that both have excess tending to $0$ are needed.
* *(c) An inequality between two values of $r$.* This is the form of the proof: $D(r)$ and $D(r')$. The unknown $\beta$ cancels as in section 6.1 of limit-constants.md.
* *Subadditivity.* I found none. $\sqrt r(\varphi(r)-C)$ is not known to be monotone along $r,4r,\dots$, and the errors of a direct comparison are of order one for neighbouring scales.
* *First moment for all bad knots.* It fails for flat isolated clusters: the count is $K_\rho$ and does not tend to $0$. It also fails for the end points of accumulations of knots. These are typical and flat. They have to be allowed, and in 9.3 the penalty makes their contribution small.
* *A forbidden length $B\sqrt\delta$ in place of the penalty.* The price is $B\sqrt\delta$ times the number of flat isolated pairs. So it needs Lemma 9 again.
* *Only the lower half.* Without Lemma 9 the windows give $\liminf D(r)\ge2\sqrt{1/2}\,\gamma_2\liminf\beta^{\rm good}$, where only good knots are counted. This is no limit.
