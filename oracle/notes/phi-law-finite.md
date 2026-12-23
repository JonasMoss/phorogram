# The limit of $\sqrt r(\varphi(r)-C)$ with finite Gaussian chains only

**Status.** Paper proof, written by one agent. All steps are written out. In the first version the band bound in Lemma 8(c), (7.6), (7.7) and 9.4 to 9.7 were sketches. A second agent has read the first version of section 9 and found gaps there, which are repaired here. Nobody has read the present version, no human has read any of it, and nothing of it is in Lean. Constants are named, not computed. Their order is in 9.12, and section 11 lists what I did not check. The result is the last hypothesis of the Lean project, `ScoreWeight.PhiLaw`.

**Statement.** There is $c_H>0$ with $\sqrt r\,(\varphi(r)-C)\to c_H$ as $r\to\infty$ over the real numbers.

**Answer to the question.** I found no obstruction. The proof below uses no ground state, no Brownian motion on the line, no Bessel process and no value of $c_H$. The two price trick is replaced by a comparison of $r$ and $2r$. The unknown density $\beta$ cancels, because two nearly optimal chains have nearly the same total variation of the slope. The proof is not short. My estimate for Lean is 13000 to 20000 lines (section 10). The hardest part is Lemma 9, a finite form of Lemma 12 of [limit-constants.md](limit-constants.md). It is needed for the bound of $D(r)$ from above, and for the comparison of the kinks.

## 1. The five ideas

1. *One halving at a time.* Let $D(r)=\sqrt r(\varphi(r)-\varphi(2r))$. It is enough that $D(r)$ converges. Fine and coarse mesh differ only in the odd points, so the lost height at a knot is one normal step.
2. *The local constant is an alternating series.* The mean of (maximum of a walk) minus (maximum over even times) tends to $\gamma_2=\frac1{\sqrt{2\pi}}\sum_{k\ge1}\frac{(-1)^{k+1}}{\sqrt k}=0.2413$. The same holds for a walk with a fixed end, by the same formula. So no law of the path near a maximum is needed.
3. *Independence by windows.* Cut the line into windows of $N$ fine cells, $N$ fixed. Given the path outside one window and the increment over it, the slopes are fixed and the inside is a Gaussian bridge. After its first passage of the threshold the bridge starts afresh. This replaces the independence of $\kappa_p$ and the missed height.
4. *The kinks are compared by total variation.* $\sum|\kappa_p|$ is the total variation of the slope of the chain. The slope averages over cells of a fixed length $r_1$ are nearly the same for all nearly optimal chains. This is `slope_compare` with `second_mean`, which are in Lean. The curves themselves are not compared.
5. *First moment counts.* What can go wrong (clusters, near ties, knots at the end of a window) is counted by the probability that a walk stays on one side of a level. One case, flat isolated clusters, cannot be counted this way. There the height of the path is varied, with finitely many scales.

## 2. Model and constants

Let $\delta=\frac1{2r}$ be the fine mesh. $W$ is a walk on $\delta\mathbb Z\cap[0,\ell]$ with steps $\sqrt\delta g_k$, where $g_k$ is the step from $k$ to $k+1$. Points $k\delta$ with $k$ even form the coarse mesh. A chain has bins of length $L$, slopes $s$, and at a knot $p$ the kink $\kappa_p=s'-s$ and $\lambda_p=L+L'$. The cost is $F=\sum(\frac{L^3}{12}+\frac{(\Delta W)^2}L)$.

*Modified cost.* Fix $e\in(0,1]$. Let $\chi_k=1$ if $|g_{k-1}|>8$, or if $k$ is odd and $|g_{k-2}|>8$, else $0$. Put
$$F_*=F+e\delta\sum\frac1L+\sqrt{e\delta}\sum L(\chi_{\rm left}+\chi_{\rm right}).$$
This is the penalty and the tax of [wip/mesh-upper.md](wip/mesh-upper.md) with a small factor. The second condition for odd $k$ is new. It gives

(2.1) *If $k$ is odd, then $\chi_{k-1}\le\chi_k$.* So an odd knot can move one step to the left without a new tax.

*Windows.* Fix an even $N$. Window $c$ consists of $N$ fine cells and begins at an even point. A set $S$ of windows is *coarse*: in the interior of these the odd points are forbidden. $V(S)$ is the least $F_*$ over allowed chains and $P(S)$ the optimal chain. All bounds below hold for every fixed $S$, uniformly. Lean can write a forbidden point as a point with a large site cost, which does not depend on $W$.

**Lemma 1 (optimal knots, price).** At every interior knot of $P(S)$
$$LL'\ge\tfrac12\sqrt{e\delta},\qquad|\kappa|\le\tfrac32\lambda,\qquad\tfrac1L+\tfrac1{L'}\le\frac{2\lambda}{\sqrt{e\delta}} .$$
Also $0\le V(S)-\min F\le K\sqrt{e\delta}\,\ell+\frac{e\delta}\ell$, where the minimum is over the same allowed chains.

*Proof.* Remove the knot. As in Lemma 2 of mesh-upper.md
$$\frac{LL'}\lambda\kappa^2+\frac34\frac{e\delta\lambda}{LL'}\le\frac{LL'\lambda}4+\sqrt{e\delta}\,\lambda .$$
With $LL'=x\sqrt{e\delta}$ this is $\frac34\le\frac{x^2}4+x$, so $x\ge\frac12$. Then $\kappa^2\le\frac{\lambda^2}4+\frac{\sqrt{e\delta}\lambda^2}{LL'}\le\frac94\lambda^2$. The price is Lemma 3 there. With $v(a)$ for the penalty $\frac an$ the sum runs over $a=\frac e4,\frac e{16},\dots$ and gives $2\sqrt3\sqrt e\,\eta M+\frac eM$, and the tax gives $2\sqrt e\,\eta M$. A site cost only falls when a knot is removed. The values of the flags $\chi$ play no role. $\square$

**Lemma 2 (large steps are rare).** $\mathbb E\sum_{p\in P(S)}\lambda_p(1+g_{p-1}^4)\le K_e\ell$ for $\delta\le\delta_e$, with $K_e=\frac Ke$.

*Proof.* This is Proposition 7 of mesh-upper.md. I go through it in the units of that note: lengths in cells, $\eta=\delta^{3/2}$, $M=\ell/\delta$, and $c_1=c_0+\frac en+\sqrt e\,\eta n(\chi_i+\chi_j)+$ site cost. The claim is $\mathbb EU(\lambda g_{k-1}^4)\le K_e(M+\frac1\delta\mathbb EF)$, and $\mathbb EF\le K\delta M$ by Lemma 1.

*Optimal knots.* $nn'\ge\frac{\sqrt e}{2\eta}$, $|\kappa|\le\frac32\eta\lambda$, $\frac1n+\frac1{n'}\le\frac{2\eta\lambda}{\sqrt e}$.

*Lemma 6 there.* Chain of $g$ for the path $Z$: $\mathrm{opt}(c_1^Z)\le\mathrm{opt}(c_1^g)-\sqrt e\,\eta\lambda_k(g)$. The site cost is the same for both paths. The flags of $g$ and $Z$ differ only for $k-R<q\le k+R+1$, so we need $j\ge k+R+2$. Chain of $Z$ for $g$: the difference is at most
$$\Bigl(3H\eta+\frac{4H^2\eta}{\sqrt e}+\sqrt e\,\eta\Bigr)\Lambda_k(Z).$$
Add and divide by $\sqrt e\,\eta$: $\lambda_k(g)\le(1+\frac{3H}{\sqrt e}+\frac{4H^2}e)\Lambda_k(Z)\le\frac8e(1+H^2)\Lambda_k(Z)$. Here $\Lambda_k$ runs over $k-R<q\le k+R+1$.

*Cases.* $L$ and $R_m=16^m$ are as there. The bound $2^L$ for $|g|$ becomes $2^{L/2}$.

| Case | There, for $g^2$ | Here, for $g^4$ |
|---|---|---|
| 1. small steps | $\lvert g\rvert\le4$, sum $\le32M$ | $\lvert g\rvert\le8$, sum $\le2\cdot8^4M$ |
| 2. $\delta\lambda>2^L$ | $\lvert g\rvert\le2^L$, $\lambda g^2\le\delta^2\lambda^3$ | $\lvert g\rvert\le2^{L/2}$, $\lambda g^4\le\lambda4^L\le\delta^2\lambda^3$, the same sum $\frac{96}\delta F$ |
| 3. bad points | $\delta\lambda g^2\le\delta^2\lambda^2+g^4$ | $\delta\lambda g^4\le\delta^2\lambda^2+g^8$ |
| 3. probability | $2e^{-4^L/2}+4e^{-8\cdot4^L}\le K\delta^2$ | $2e^{-2^L/2}+4e^{-8\cdot4^L}\le K\delta^2$, with a larger $K$ |
| 3. sum | $\frac M\delta\sqrt{\mathbb Eg^8}\sqrt{K\delta^2}$ | $\frac M\delta\sqrt{\mathbb Eg^{16}}\sqrt{K\delta^2}\le KM$ |
| 4. room | $n,n'\ge\frac12 2^{7L}\ge16^L+1$ | $n,n'\ge\frac{\sqrt e}2 2^{7L}\ge16^L+2$ if $2^{3L}\ge\frac6{\sqrt e}$. This is $\delta\le\delta_e$ |
| 4. fresh path $\mathcal B$ | $q_h\le8R$, one coordinate | $q_h\le8R$, and $\lvert h-\bar h\rvert\le4$ at the two cells $k-1,k-2$. $\mathbb P(\mathcal B)\ge1-\frac14-\frac2{16}\ge\frac12$, and $\lvert Z\rvert\le2+4<8$ there, so $\chi_k(Z)=0$ |
| 4. factor | $3+6H^2\le100R^2(1+q_{h'})$, $g^2\le8(1+q_{h'})$ | $\frac8e(1+H^2)\le\frac KeR^2(1+q_{h'})$, $g^4\le64(1+q_{h'})^2$ |
| 4. inner mean | $\mathbb E(1+q_h)^2 1\le KR^2\sqrt{p_m}$ | $\mathbb E(1+q_h)^31\le KR^3\sqrt{p_m}$ |
| 4. sum over levels | $\sum_m16^{5m}\sqrt{p_m}$ | $\frac Ke\sum_m16^{6m}\sqrt{p_m}$ |

The last series converges with the exponential $p_m$. With the moments used in Lean, $p_m\le K2^{-64(m-1)}$ and $16^{6m}\sqrt{p_m}\le K2^{-8m}$, so this is enough too. For case 3 Lean needs the moment of order $64$ of one step, since the level is $2^{L/2}$. The new flag for odd $k$ is covered in case 4: if $\chi_k=1$, case 4 needs no information which of the two steps is large. If $|g_{k-1}|\le8$ and $\chi_k=1$, case 1 applies. $\square$

A set of knots with $\mathbb E\sum\lambda_p\le\mu\ell$ has $\mathbb E\sum\lambda_p(1+g_{p-1}^2)\le K_e\sqrt\mu\,\ell$ by Cauchy and Schwarz.

**Lemma 2a (long bins are rare).** Let $\Lambda\ge K$. Call a chain *nearly optimal* if no insertion of one coarse point lowers its $F$ by more than $1$. The probability that some nearly optimal chain has a bin of length at least $\Lambda$ that meets a given unit interval is at most $Ke^{-c\Lambda^3}$.

*Proof.* Let $[q,q']$ be the bin, $L=q'-q$. Inserting a coarse point $t$ next to the middle lowers the cubes by almost $\frac{L^3}{16}$ and raises the squares by about $\frac{4y^2}L$, where $y$ is the height of $W(t)$ over the chord. So $|y|\ge\frac{L^2}9$. Replace $q,q',t$ by points of the unit grid. The second difference of $W$ at these is normal with variance at most $KL$, and the oscillation in three unit intervals has Gaussian tails. This gives $Ke^{-cL^3}$ for each pair. There are at most $KL$ pairs with length in $[L,L+1]$. $\square$

**The good knots.** A knot $p$ is *good* if both bins are at least $\rho$, $|\kappa_p|\ge\sigma$, and $|s|,|s'|,\lambda_p\le Y$. The *mass* of a set of knots is $\mathbb E\sum\lambda_p/\ell$. The total mass is at most $2$. The mass of the knots with a slope or $\lambda$ above $Y$ is at most $KY^{-1}$, from the bound for $\mathbb EF$. The order of all constants is in 9.8.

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
* *The other parity of $n$.* For odd $n$ and even start the last step has no partner. The even times are those of the walk with $n-1$ steps, and (4.1) holds without change. For even $n$ and odd start the right side above gets the extra term $\frac2nx^+$. This is within the error in (4.2). I checked the four cases by simulation for $n=7,8,31,32$ and $x/\sqrt n=-\frac32,0,\frac32$ with $2\cdot10^5$ bridges each. All 24 values agree within two standard errors.
* *Staying on one side.* Let $|\mu|\sqrt J\le1$. For a walk with drift $\mu$ and start $y\ge0$
$$\mathbb P(y+S_j\ge0\text{ for }1\le j\le J)\le\frac{K(1+y)}{\sqrt J}.\tag{4.3}$$
 *Proof.* $\mathbb E(\min_{j\le J+1}S_j)^+=\frac1{J+1}\mathbb ES_{J+1}^+\le\frac2{\sqrt{J+1}}$. Let $y\le1$. If the first step is in $[2,3]$ and the walk after it stays above $-y$ relative to its new start, then the minimum is at least $\frac12$. The first step is independent of the rest. For $y>1$ look only at the multiples of $\lceil y^2\rceil$. In the units of these blocks $y$ is at most $1$ and there are about $J/y^2$ steps. $\square$
 With a third of the steps at the start, a third at the end (reversed) and the density in the middle, the probability to stay and to end in a given unit interval at the height $z$ is at most
$$K(1+y)(1+z)J^{-3/2}.\tag{4.3'}$$
* *Tail of the loss.* There is $\omega(T)\to0$ with
$$\mathbb E[D_n1\{D_n>T\}\mid S_n=x]\le\omega(T)\quad\text{for all }n\text{ and }|x|\le n,\qquad\mathbb E[D_n^2\mid S_n=x]\le K\Bigl(1+\frac{|x|}n\Bigr)^2 .\tag{4.4}$$
 The same holds for the odd start. *Proof.* If the maximum is at $j$ and $D_n>0$, then $j$ is odd and $D_n\le g$, where $g$ is the step into $j$. Take the bridge as a walk with drift $\mu=\frac xn$, conditioned. On events of at most $\frac34n$ steps this changes the probability at most by a factor $2$. Let $\mu\le0$, the other case is the reversal. The path before the step $g$, seen backwards, stays below the height $g$ for $i\wedge\frac n4$ steps, $i=j-1$. This has probability at most $K(1+g)^2(1+i)^{-1/2}e^{-c\mu^2i}$ (for $i\le\frac n4$, and the value at $\frac n4$ after that). The path after $j$ stays below for $\frac n2\wedge(n-j)$ steps, with probability at most $K((1+n-j)^{-1/2}+|\mu|)$. The sum over $j\le\frac n2$ is at most $K(1+g)^2(n^{-1/2}+|\mu|)\min(\sqrt n,\frac1{|\mu|})\le K(1+g)^2$, and the sum over $j>\frac n2$ is at most $K(1+g)^2n^{-1/2}e^{-c\mu^2n}(\sqrt n+|\mu|n)\le K(1+g)^2$. Integrate over $g>T$. For $|\mu|>1$ the same with the shifted density of $g$ gives the second claim. $\square$ (Simulation for $n=64,256$ and $\mu$ from $-1$ to $1$: the mean above $T=2$ is at most $0.0024$ in all cases.)

**Lemma 7 (threshold).** Let $S$ be a walk with $n_1$ steps, conditioned on $S_{n_1}=x$, and $m\ge0$. Let $M$ and $M^e$ be the maxima over all times and over even times, and $\tau$ the first time with $S_\tau>m$. Then
$$\Bigl|\mathbb E[(M\vee m)-(M^e\vee m)]-\gamma_2\mathbb P(\tau\le n_1)\Bigr|\le\mathbb E\bigl[q(n_1-\tau,x-S_\tau);\tau\le n_1\bigr],$$
with $q(n,y)=\min(K+\frac{K|y|}{n\vee1},\frac{K(1+|y|/\sqrt n)}{\sqrt n})$. Moreover $\mathbb P(M^e\le m+a,\ \tau\le n_1)\le(1+a)\,\mathbb E[q(n_1-\tau,x-S_\tau);\tau\le n_1]$ for $a\ge0$.

*Proof.* Given the walk up to $\tau$, the rest is a walk with $n_1-\tau$ steps conditioned on its end. Use (4.2) if $\tau$ is even, and the odd start with $o=S_\tau-m$ if $\tau$ is odd. For the last claim: all later even points stay below $m+a$, so below $S_\tau+a$. Use (4.3) for the first half of the rest, or for the first $(n/y)^2$ steps if $|y|>\sqrt n$. $\square$

Numbers, from a small script that is not kept. Lemma 6 held for 2000 random sequences up to rounding. (4.1) was compared with $10^5$ bridges for $n=8,64,256$ and $x/\sqrt n=-2,0,2$. Eight of nine values agreed within two standard errors. For $n=256$, $x=0$ the simulation gave $0.2381\,(0.0011)$ and the formula $0.2416$, a difference of $3.2$ standard errors. A second run with $6\cdot10^5$ bridges and another seed gave $0.2414\,(0.0005)$, so this was chance. The ratio in Lemma 7 for a free walk is $0.236,0.236,0.239$ (errors $0.002$ to $0.01$) at $N=1024$ for $m/\sqrt N=\frac14,1,2$. The limit is $0.2413$.

## 5. Shapes of the path near a cluster

A *cluster* at threshold $\rho$ is a maximal run of knots with bins shorter than $\rho$ between them. Its size $d$ is the distance of its first and last knot. Its net kink $\kappa_C$ is the slope after it minus the slope before it. It is *isolated* if both outer bins are at least $\rho$. A single knot with two long bins is an isolated cluster of size $0$.

In sections 5 to 7 only clusters and knots with slopes at most $Y$ in the two outer bins are considered. The number of isolated clusters with a larger slope is at most $\frac K{\rho Y^2}$ per unit length, by the bound for $\mathbb EF$. $K$ may depend on $Y$. Steps of $W$ above a fixed positive size are ignored: their expected number per unit length is at most $\frac1\delta e^{-c/\delta}\to0$.

**(5.1) One side.** Let $q$ be an allowed coarse point in a bin of length $L\ge\rho$, at distance $u$ from the near end, $u\le\frac\rho2$. Insertion must not help. The cubes fall by at least $\frac{\rho Lu}8$, the squares rise by at most $\frac{2y^2}u$, where $y$ is the distance of $W(q)$ from the chord, the penalty by $\frac{2e\delta}u$, the tax by $\sqrt{e\delta}L$. So $|y|\ge c\rho u$, if $u\ge K_{e,\rho}\sqrt\delta$. As $\delta\to0$ the steps are smaller than this gap for all $u\ge d_0$, for each fixed $d_0>0$. So $W$ minus the chord has a constant sign on $[d_0,\frac\rho2]$.

**(5.2) Extremum.** Let $C$ be an isolated cluster with $\kappa_C\ge\tau$, say, and size $d$. Replace it by one coarse point $t$ near it. This costs at most
$$-2\kappa_C\,(W(t)-W(i))+K_{\tau,\rho}\bigl(d+|t-i|+\sqrt\delta\bigr)+K_\rho(W(t)-W(i))^2$$
for any of its knots $i$. The first bracket contains the cubes, the tax of $t$, and the slopes inside the cluster, which are at most $Y+K$ by Lemma 1. So
$$W(t)\le W(i)+K(d+\sqrt\delta+|t-i|)\qquad(|t-i|\le\rho'),$$
with $\rho'=\rho'(\tau,\rho,Y)$. For $\kappa_C\le-\tau$ take $-W$.

**(5.3) Kink at the end of a run.** Let $p$ have the left bin $n$ and the right bin $n'\ge\rho_1$, with $\kappa_p\ge\tau$. Let the run on the left have length at least $d_1$ and bins at most $\rho_2$. (The mirror image and the other sign are the same.) Then there are $c>0$ and $\alpha=\frac{K\sqrt e\,Y}\tau$ with the following property, if
$$\rho_2\le c\min\Bigl(\tau,\frac{\sqrt e\,\tau^2}Y\Bigr),\qquad d_1\le c\min(\tau,\rho_1).$$
*Let $t$ be a coarse point at distance $u\le cd_1$ from $p$, on either side, and let $y$ be the height of $W(t)$ over the line through $p$ with the slope of the bin of $p$ on that side. Then $y\notin[\alpha\sqrt\delta,\,c\tau\max(u,n)]$. Moreover $n\ge\frac{\sqrt{e\delta}}{2\rho_2}$.*

*Proof.* The last claim is Lemma 1, since the bin behind $n$ is at most $\rho_2$. So by the choice of $\rho_2$ the forbidden interval is not empty, and its length is at least $b\sqrt\delta$ with $b$ as large as we want.

Move $p$ to $t$, and drop the knots of the run at distance less than $2u$ from $p$. Let $[q,p]$ be the new left bin, $\hat n\ge\max(n,2u)$ its length (so $\hat n=n$ if $n\ge2u$), and $\hat s$ its slope. Dropping knots does not raise the squares. The cubes rise by at most $K(\rho_2^2+u^2)u$: this is the merging of bins of total length less than $2u$ with one bin of length at most $\rho_2$. By Lemma 1 the slopes in the run at distance at most $2u+\rho_2$ from $p$ differ from $s$ by at most $K(\rho_2+u)$, so also $\hat s$. With $\hat\kappa=s'-\hat s\ge\frac34\tau$ the squares change exactly by
$$-u\hat\kappa^2-2\hat\kappa y+\frac{(\hat\kappa u+y)^2}{\hat n+u}+\frac{y^2}{n'-u}$$
if $t$ is on the right. If $t$ is on the left, $\hat n+u$ and $n'-u$ are replaced by $n'+u$ and $\hat n-u$, and $y$ is measured from the line with the slope $\hat s$. This changes $y$ by at most $K(\rho_2+u)u$, and nothing if $n\ge2u$. All denominators are at least $3u$ or $\frac{\hat n}2$. So for $0\le y\le c\hat\kappa\max(u,\hat n)$ the change is at most $-\frac{u\hat\kappa^2}4-\frac{\hat\kappa y}2$. The cubes and the shift of $y$ take away at most half of the first term, by the bounds for $\rho_2$ and $d_1$. The penalty does not rise by more than $o(\sqrt\delta)$. The taxes rise by at most $\sqrt{e\delta}(2Y+3u)$. If $y\ge\alpha\sqrt\delta$, this is less than $\frac{\hat\kappa y}2$. So the change is negative, a contradiction. $\square$

The identity was compared with direct evaluation at 20000 random values.

## 6. Counts

All counts are expected numbers per unit length. $K$ depends on $e$, $\rho$, $Y$ and on the thresholds named, not on $\delta$, $\ell$, $S$. Only coarse points are used for the conditions, so $S$ does not matter. The coarse points form a walk with steps of variance $2$. If a knot is odd, one fine step comes first. It adds $|g|$ to a start height and changes only constants.

**(6.1) Good knots.** Let $A$ be a set of fine points that does not depend on $W$. The expected number of good knots in $A$ is at most $K_{\rho,\sigma}\,\delta\,|A|$. *Proof.* (5.2) with $d=0$, and (4.3) on both sides: $\mathbb P\le K\frac\delta{\rho'}$ for each point. The factor $1+g_{p-1}^4$ may be included. The same bound holds if the condition is only asked up to $a\sqrt\delta$, with $K$ times $(1+a)^2$ and points replaced by blocks of $a^2$ points.

**Lemma B (a walk with a forbidden band).** Let $X$ be a walk with standard normal steps $x_k$, $X_0=0$. Let $\sigma_k=\alpha'+\mu k$ with $0\le\mu\sqrt J\le1$, and $\beta_k=c_0\max(\frac{\mu k}{Y},\nu)$ with $c_0>0$. Let $\mathfrak B_J$ be the event that there are times $k_1<\dots<k_r\le J$, $r\ge0$ (the *crossings*), with $|x_{k_i}|\ge\beta_{k_i}$, such that between two neighbouring crossings, before the first and after the last one, either $X_k\le\sigma_k$ for all $k$ or $X_k\ge-\sigma_k$ for all $k$. For $\nu\ge\nu_0(\alpha',c_0,Y)$ and $a\ge\sigma_J$
$$\mathbb P(\mathfrak B_J)\le\frac K{\sqrt J},\qquad\mathbb P(\mathfrak B_J,|X_J|\le a)\le\frac{Ka^2}{J^{3/2}} .$$
$K$ depends on $\alpha'$ only. The same holds with any start at distance $y$ from the first barrier, with the factor $1+y$.

*Proof.* Without crossings this is (4.3) and (4.3'), since the barrier is a line of slope at most $\mu$. At a crossing $k$ the path changes the side. The distances from the old barrier before, and from the new barrier after the step, are at most $2\sigma_k+|x_k|$. So by (4.3') a first crossing at $k$ has the weight
$$\frac{K(1+y)}{k^{3/2}}\,w_k,\qquad w_k=K\,\mathbb E\bigl[(1+2\sigma_k+|g|)^3;|g|\ge\beta_k\bigr],$$
where the factor $1+{}$(new distance) for what follows is included in $w_k$. Since $\sigma_k\le\alpha'+\frac Y{c_0}\beta_k$, we have $w_k\le\varepsilon(\nu)$ for all $k$, with $\varepsilon(\nu)\to0$. Let $U$ be the supremum of $\frac{\sqrt j}{1+y}\mathbb P(\mathfrak B_j)$ over $j\le J$, all $y\ge0$ and all shifts of the time in $\sigma$ and $\beta$. It is finite, since $U\le\sqrt J$. The first crossing gives
$$U\le K+K\varepsilon U\sup_j\sqrt j\sum_{k<j}\frac1{k^{3/2}\sqrt{j-k}}+K\varepsilon\le K+K'\varepsilon U .$$
So $U\le2K$ for $K'\varepsilon\le\frac12$. The second claim is the same with $j^{3/2}$ and the convolution $\sum_kk^{-3/2}(j-k)^{-3/2}\le Kj^{-3/2}$, for each unit interval of the end point. A unit interval at height $z$, $|z|\le a$, has distance at most $2a$ from the barrier. There are $2a+1$ of them. $\square$

Simulation for a fixed band of width $1,2,4$ steps: $\sqrt J\,\mathbb P$ lies between $1.17$ and $1.53$ for $J=256,1024,4096$.

**Lemma 8 (few short bins).** (a) *The total length of the bins shorter than $\rho$ is at most $\omega(\rho)\ell$ in the mean, with $\omega(\rho)\to0$ as $\rho\to0$, uniformly in $\delta$ and $S$.*

(b) *Let $\tau,\rho,Y$ be fixed. The number of isolated clusters with at least two knots, $|\kappa_C|\ge\tau$, outer slopes at most $Y$ and size at most $d_0$ is at most $K(\sqrt{d_0}+\delta^{1/4})$.*

(c) *Let $\tau,Y,\rho_1,\rho_2,d_1$ be as in (5.3), and $d_1\le cY^{-2}$. The number of knots $p$ as there with $n\le d_0$ is at most $K(\sqrt{d_0}+\delta^{1/4})$, where $K$ depends on $e,\tau,Y,\rho_1,\rho_2,d_1$.*

*Proof.* (a) Let $A\ge1$. *Long runs.* Suppose the bins on $[y,y+A\rho]$ are all shorter than $\rho$. By Lemma 1 the slope varies by at most $KA\rho$ there. So the second difference of the chain over this interval is at most $KA^2\rho^2$. Each of the three points is within $\rho$ of a knot. If the slope is at most $Y'$, the second difference of $W$ is at most $4\,{\rm osc}_\rho(W)+4Y'\rho+KA^2\rho^2$. It is normal with variance at least $cA\rho$. So the probability is at most $KA^{-1/4}+K\sqrt{A\rho}\,(Y'+A^{3/2}\rho)$. The places with a slope above $Y'$ have density at most $KY'^{-2}$. *Short runs.* They are next to a bin that is not shorter than $\rho$. Take scales $\rho_1>\rho_2>\dots>\rho_J$ with $\rho_{j+1}\le\rho_j/A^2$. For some $j$ the bins with lengths in $[\rho_{j+1},\rho_j)$ have total length at most $\frac\ell J$. Runs of bins below $\rho_{j+1}$ of length at most $A\rho_{j+1}$ next to such a bin have length at most $\frac{2A}J\ell$, and those next to longer bins at most $\frac2A\ell$. Take $A$ and $Y'$ large, then $J\ge A^2$, then $\rho_1$ small. The quantity is monotone in $\rho$, so the bound at $\rho_{j+1}$ holds at $\rho_J$.

(b) Let $d\in[D,2D]$. By Lemma 1 a bin next to a bin of length at most $Y$ is at least $\frac{\sqrt{e\delta}}{2Y}$, so $D\ge c_e\sqrt\delta$. Let $a=\max(D,\sqrt\delta)$ and use cells of length $a^2$. By (5.2) the path stays below $W(i)+Ka$ on the left up to $\rho'$, on the right, and between the first and the last knot. The two ends differ by at most $Ka$. By (4.3) the outer parts have probability $\frac{Ka}{\sqrt{\rho'}}$ each. The middle part has probability $K(\frac a{\sqrt D})^3$ by (4.3'). There are $\frac1{a^2}\cdot\frac D{a^2}$ pairs of cells. The oscillation of $W$ in the two cells is added to $Ka$. It has Gaussian tails on the scale $a$ and is independent of the other parts, so it changes only $K$. The product is $\frac{K}{\rho'}\cdot\frac a{\sqrt D}$. This is $K\sqrt D$ for $D\ge\sqrt\delta$ and $K\sqrt{\delta/D}\le K_e\delta^{1/4}$ below. Both sum over dyadic $D$.

(c) *From (5.3) to Lemma B.* Work in units of steps: $u=k\delta$, $X_k=(W(p\pm k\delta)-W(p))/\sqrt\delta$, $\nu=\frac n{\sqrt\delta}\ge\frac{\sqrt e}{2\rho_2}$. The slope $s$ of the line in (5.3) depends on the path. This does no harm. The height over the line is $X_k-s\sqrt\delta k$ up to sign, and it is at most $\alpha$ or at least $c\tau\max(\sqrt\delta k,\nu)$. So $X_k\le\alpha+Y\sqrt\delta k$ in the first case and $X_k\ge-Y\sqrt\delta k$ in the second. A change of the case at the step $k$ needs a step of size at least $c\tau\max(\sqrt\delta k,\nu)-\alpha-Y\sqrt\delta$, for the same line, whatever $s$ is. This is at least $\frac{c\tau}2\max(\sqrt\delta k,\nu)$. So the path is in $\mathfrak B$ with $\alpha'=\alpha$, $\mu=Y\sqrt\delta$, $c_0=\frac{c\tau}2$, for $J=J_1=\frac{cd_1}\delta$ on both sides. By the choice of $\rho_2$ the $\nu$ is as large as Lemma B needs. This is one more condition $\rho_2\le c(e,\tau,Y)$.

*The count.* On the right of $p$ the probability is at most $\frac K{\sqrt{J_1}}$. On the left the walk is at the height $0$ over its line at the next knot, after $j=\frac n\delta$ steps. So $|X_j|\le\sigma_j=\alpha+Y\sqrt\delta j$. After it the event $\mathfrak B$ goes on. So for fixed $j$ the left side has the probability $K\sigma_j^3j^{-3/2}J_1^{-1/2}$. For $\sqrt\delta j\le1$ sum over $j\ge\nu_0/\sqrt\delta$ and over the $\frac1\delta$ points $p$:
$$\frac1\delta\cdot\frac K{J_1}\sum_{j\ge\nu_0/\sqrt\delta}j^{-3/2}\le\frac{K\delta^{1/4}}{d_1}.$$
For $n\in[D,2D]$ with $D\ge\sqrt\delta$ let $a=D/\sqrt\delta$ and use cells of $a^2$ steps for the next knot, not for $p$. If the walk is within $Ka$ at some step of the cell, then it is within $(K+B)a$ at the beginning of the cell and at its end, unless the oscillation in the cell is larger than $Ba$, which has probability $Ke^{-cB^2}$ and is independent of the other parts. The sum over $B$ converges. There are $\frac D{\delta a^2}$ cells. So the sum is at most
$$\frac1\delta\cdot\frac K{J_1}\cdot\frac D{\delta a^2}\cdot a^3\Bigl(\frac\delta D\Bigr)^{3/2}=\frac K{d_1}\sqrt D .$$
Sum over dyadic $D\le d_0$. $\square$

**Lemma 9 (flat isolated clusters are rare).** Fix $e,\rho$. The number of isolated clusters with size at most $d_0$ and $|\kappa_C|\le\sigma$ is at most $\omega_\rho(d_0,\sigma)+o(1)$ as $\delta\to0$, with $\omega_\rho\to0$ as $d_0,\sigma\to0$.

A first moment bound gives only $K_\rho$ here. This is the point where all simple counts stop. The proof is section 7.

**Corollary 10 (kinks with a short bin).** Let $\mathcal M(\rho_0)=\frac1\ell\mathbb E\sum_p|\kappa_p|1\{p\text{ has a bin shorter than }\rho_0\}$. Then $\mathcal M(\rho_0)\le\omega(\rho_0)+o(1)$ as $\delta\to0$, with $\omega(\rho_0)\to0$ as $\rho_0\to0$, for fixed $e$.

*Proof.* Let $n\le n'$ be the bins of $p$, $n<\rho_0$. The knots with a slope or a $\lambda$ above $Y$ give at most $KY^{-1}$, since $|\kappa_p|\le\frac32\lambda_p$. If $n'<\rho_1$, then the sum of the $\lambda_p$ is at most twice the length of the bins shorter than $\rho_1$. This is Lemma 8(a). There are at most $2/\rho_1$ knots with $n'\ge\rho_1$ per unit length. Those with $|\kappa_p|\le\tau$ give at most $2\tau/\rho_1$. Let $|\kappa_p|\ge\tau$, and take $\rho_2\le c(e,\tau,Y)$. Consider the cluster of $p$ at threshold $\rho_2$. It ends at $p$. If its size is at most $d_1$, it is isolated and has at least two knots. If $|\kappa_C|\le\sigma$ use Lemma 9 with $\rho=\rho_2$, else Lemma 8(b). If the size is larger than $d_1$, use Lemma 8(c) with $d_0=\rho_0$. In these cases $|\kappa_p|\le2Y$ and the number is small. The order is $Y,\rho_1,\tau,\rho_2,\sigma,d_1,\rho_0,\delta$. Here $\sigma$ and then $d_1$ are chosen for Lemma 9, and $d_1$ also for Lemma 8(b) with this $\sigma$. $\square$

## 7. Proof of Lemma 9

Fix an interval $J$ of length $\frac\rho8$. Let $J_0$ be its middle third, $\psi=1$ on $J$, $\psi=0$ outside the $\frac\rho8$-neighbourhood of $J$, linear between, on the transition region $T$. For $\theta\in[0,1]$ let $W^\theta=W+\theta\psi$ and let $v(\theta)$ be the least $F_*$ for $W^\theta$ over allowed chains, with the flags $\chi$ of $W^\theta$. Let $\Gamma$ be the set of $\theta$ for which the optimal chain of $F_*$ for $W^\theta$ has a cluster as in Lemma 9 in $J_0$, with outer slopes at most $Y$.

*It is enough that $\mathbb E|\Gamma|$ is small.* The law of $W$ has a density $q_\theta$ with respect to the law of $W^\theta$, with $\mathbb Eq_\theta(W^\theta)^2\le e^{16/\rho}$ (`dens_second`). So $\mathbb P(0\in\Gamma)\le K_\rho\sqrt{\mathbb E|\Gamma|}$. Since $|J_0|<\rho$, there is at most one isolated cluster in $J_0$, and $\frac{24}\rho$ intervals $J_0$ cover a unit interval.

**(7.1)** *There is $v^\circ$ with $|v-v^\circ|\le\eta_\delta$ and $v^\circ-K_\rho\theta^2$ concave, where $\eta_\delta=K\sqrt{e\delta}\,\Lambda$, unless a bin longer than $\Lambda$ meets $T$ for some $\theta$.* The flags depend on $\theta$ only at the points of $T$ (and two points next to it), since $\psi$ is constant elsewhere. Let $v^\circ$ be the minimum without the taxes of the knots in $T$. For a fixed chain the cost is then quadratic in $\theta$ with second derivative $2\sum\frac{(\Delta\psi)^2}L\le2\int\psi'^2=\frac{32}\rho$, and a minimum of such functions is semiconcave with the same constant. The taxes in $T$ of the optimal chain for $v^\circ$ are at most $2\sqrt{e\delta}(2|T|+2\Lambda)$. The exceptional event has probability at most $Ke^{-c\Lambda^3}$ by Lemma 2a, whose proof is uniform in $\theta\in[0,1]$. We let $\delta\to0$ after all other constants, and then $\Lambda\to\infty$ slowly.

**(7.2)** *If $\theta\in\Gamma$, then $v(\theta\pm h)\le v(\theta)+2\sigma h+\frac2\rho h^2$ for $h>0$.* Use the same chain. Both outer bins reach over $T$, since they are longer than $\rho$, and there is no knot in $T$. The cluster is in $J_0$, where $\psi'=0$, so no flag of the chain changes. Only the two outer bins change. The linear term is $\pm2\kappa_Ch$.

By (5.1) the path minus the chord has a sign on each side of the cluster at distances in $[d_0,\frac\rho2]$. Let $\Gamma^-$ be the part of $\Gamma$ with both signs negative, $\Gamma^+$ that with both signs positive, and $\Gamma'$ the rest.

**(7.3)** *Both signs negative.* Let $h\le h_0(b,\rho)$ and $d_0\le cb\rho^2h^2$. Call the cluster *regular at scale $h$* if on both sides the path first reaches the depth $h$ under the chord at a distance in $[bh^2,\frac{h^2}b]$. In this case
$$v(\theta+h)\le v(\theta)-c\rho^2bh^2 .$$
*Proof.* Let $h_0^2\le c\,b\rho$, so that $\frac{h^2}b\le\frac\rho{48}$ and all points below are in $J$, where $W^{\theta+h}=W^\theta+h$. $W^{\theta+h}$ meets the old chord on the left and on the right at distances $x_-,x_+$ in $[bh^2,\frac{h^2}b]$, up to one step of the path. Use these two points in place of the cluster. In the outer bins the slopes stay. The middle bin has the length $x_-+d+x_+$ and the rise $s x_-+\Delta+s'x_+$ with $|\Delta|\le K_Yd$. By convexity its square term is at most $s^2x_-+s'^2x_++\frac{\Delta^2}d$. So the squares rise by at most $K_Yd_0$. (For $d=0$ there is no term $\Delta$.) The cubes of the outer bins fall by at least $\frac{\rho^2}{16}(x_-+x_+)$, and the new cube is at most $\frac{(x_-+x_++d)^3}{12}$, which is less than half of this for $h_0$ small. The new penalty and taxes are at most $K_{b,h}\sqrt\delta$. $\square$

For $\Gamma^+$ the same holds with $\theta-h$ in place of $\theta+h$.

**(7.4)** *A gap.* If $\theta\in\Gamma^-$ is regular at $h$, and $\sigma\le cb\rho^2h$, then some interval $I\subset[\theta,\theta+2h]$ of length $c_1h$ does not meet $\Gamma$, with $c_1=c_1(\rho,b)$, for $\delta$ small depending on $h$. For $\Gamma^+$ the gap is in $[\theta-2h,\theta]$. *Proof.* Let $c_2=c\rho^2b$. By (7.3) and (7.1) $v^\circ(\theta+h)-v^\circ(\theta)\le-c_2h^2+2\eta_\delta\le-\frac{c_2}2h^2$. So $(v^\circ)'\le-\frac{c_2}2h$ at some point $t\in[\theta,\theta+h]$, and by (7.1) $(v^\circ)'\le-\frac{c_2}4h$ on $[t,t+2c_1h]$, with $c_1\le\frac{c_2}{8K_\rho}$. Let $\theta'$ be in the right half $I$ of this interval, and $h'=\min(c_1,\frac{\rho c_2}{32})h$. Then $v^\circ(\theta'-h')-v^\circ(\theta')\ge\frac{c_2}4hh'$. If $\theta'\in\Gamma$, then (7.2) gives at most $2\sigma h'+\frac2\rho h'^2+2\eta_\delta\le\frac{c_2}{8}hh'+2\eta_\delta$ for $\sigma\le\frac{c_2h}{32}$. This is a contradiction for small $\eta_\delta$.

**(7.5)** *Gaps at many scales give small measure.* Let $h_j=h_0B^{-j}$, $1\le j\le m$, with a large integer $B=B(c_1)$, $B\equiv1$ mod $3$. Suppose every point of $\Gamma''\subset\Gamma^-$ has a gap as in (7.4) at $\frac m2$ of the scales. Then $|\Gamma''|\le K(1-c_1')^{m/4}$. *Proof.* Take the grid with cells of length $12h_j$, and the same grid shifted by $4h_j$. Each family is nested: for the shifted grids this needs $4B\equiv4$ mod $12$. The interval $[\theta,\theta+2h_j]$ leaves the cell of $\theta$ only if $\theta$ is in the last sixth of the cell. This does not happen for both grids. So for one of the two families the gap of $\theta$ lies in the cell of $\theta$ at $\frac m4$ of the scales. Let $\theta$ be uniform and look at its cells $C_1\supset C_2\supset\dots$ one after the other. Whether $C_j$ contains a gap depends only on $C_j$. If it does, the gap contains a cell of the next level inside its middle part, as $B\ge\frac{36}{c_1}$, and $C_{j+1}$ is a cell inside the gap with conditional probability at least $c_1'=\frac{c_1}{36}$. Points of $\Gamma''$ never fall in a gap. $\square$

**(7.6)** *Most clusters are regular at most scales.* Let $\Gamma^-_{\rm irr}$ be the set of the $\theta\in\Gamma^-$ that are irregular at more than $\frac m2$ of the scales. Then $\mathbb E|\Gamma^-_{\rm irr}|\le K_{\rho,Y}e^{-c/b}+\omega_{b,m,h_0}(d_0)$, with $K_{\rho,Y}$ independent of $m$ and $b$, and $\omega(d_0)\to0$ as $d_0\to0$.

*Proof.* Fix $\theta$. $W^\theta$ is a walk with a drift at most $\frac8\rho$, and it is $W$ plus a constant in $J$. Cut $J_0$ into cells of length $d_0$. Let $q$ be the cell of the first knot of the cluster, and $o_q$ the oscillation of $W$ over $q$ and three cells on each side. Let $\varepsilon=o_q+K_Yd_0$. The cluster lies in $q$ and the next cell. So on the right of these cells the path satisfies $W\le W(q)+\varepsilon+Yu$ at distances $u\le\rho'=\min(\frac\rho2,Y^{-2})$, and the same on the left. The two outer parts of the path and $o_q$ are independent. I bound the probability of irregularity on the right side at the scale $h$, given $\varepsilon\le\frac h{16}$. In addition assume $h_0\le c\frac bY$, so that $Yu\le\frac h{16}$ for all $u\le\frac{2h^2}b$. The depth under the chord and the depth under $W(q)$ differ by at most $\frac h8$ up to this distance. Let $\mathcal O$ be the event to stay under the barrier up to $\rho'$.

* *The start.* The probability to reach the depth $\frac h4$ before crossing the barrier is at most $\frac{K(\varepsilon+\sqrt\delta)}h$. Indeed, from the depth $\frac h4$ the path stays under the barrier for a further time $h^2$ with a probability at least $c$. By (4.3) the product is at most $\frac{K(\varepsilon+\sqrt\delta)}h$.
* *Too early.* The path reaches the depth $\frac34h$ before the time $bh^2$. After it has reached $\frac h4$, it must fall by $\frac h2$ within the time $bh^2$. This has probability at most $Ke^{-c/b}$, by the strong Markov property. From the depth $\frac34h$ plus an overshoot it stays under the barrier up to $\rho'$ with probability at most $\frac{Kh}{\sqrt{\rho'}}$ in the mean. The product is $\frac{K(\varepsilon+\sqrt\delta)}{\sqrt{\rho'}}e^{-c/b}$.
* *Too late.* The path stays between the barrier and the depth $2h$ up to the time $\frac{h^2}b$. The first part of length $h^2$ has probability at most $\frac{K(\varepsilon+\sqrt\delta)}h$ by (4.3). In each of the next $\lfloor\frac1b\rfloor-2$ pieces of length $h^2$ the path leaves the strip with probability at least $c$. After this it is at a depth at most $2h$ and stays under the barrier with probability at most $\frac{Kh}{\sqrt{\rho'}}$. The product is as before.

So
$$\mathbb P(q\text{ has a cluster of }\Gamma^-,\text{ irregular on the right at }h)\le\mathbb E\Bigl[\frac{K(\varepsilon+\sqrt\delta)}{\sqrt{\rho'}}e^{-c/b}\cdot\frac{K(\varepsilon+\sqrt\delta)}{\sqrt{\rho'}}\Bigr]+\mathbb P\bigl(\varepsilon>\tfrac h{16}\bigr)\le\frac{Kd_0}{\rho'}e^{-c/b}+Ke^{-ch^2/d_0}.$$
There are $\frac\rho{24d_0}$ cells. Sum over the cells: $K_{\rho,Y}e^{-c/b}+\frac K{d_0}e^{-ch^2/d_0}$ at each scale. The expected number of irregular scales is at most $m$ times this, and Markov's inequality with $\frac m2$ removes the factor $m$. $\square$

**(7.7)** *Opposite signs.* $\mathbb E|\Gamma'|\le K_{\rho,Y}\Bigl(e^{-ca^2}(1+a)^2+\dfrac{(1+a)^3}{\log(\rho'/d_0)}\Bigr)$ for all $a\ge1$ with $\rho'\ge Kd_0$.

*Proof.* Let the path be above the chord on the right and below it on the left. The other case is $-W$. Take cells of length $d_0$, let $S_k$ be $W^\theta/\sqrt{d_0}$ at the beginning of the cell $k$, plus $Y\sqrt{d_0}k$. So $S$ is a walk with standard normal steps and a drift at most $\mu=K_\rho Y\sqrt{d_0}$. Let $n_*=\lfloor\frac{\rho'}{d_0}\rfloor$ with $\rho'\le c_{\rho,Y}$, so that $\mu\sqrt{2n_*}\le1$. If the first knot is in the cell $k$ and the oscillation over the cells $k-3,\dots,k+3$ is at most $a\sqrt{d_0}$ (with $a$ in place of $Ka$), then $A_k$ holds:
$$L_k:\ S_{k-i}\le S_k+a\ (1\le i\le n_*),\qquad R_k:\ S_{k+i}\ge S_k-a\ (1\le i\le n_*).$$
*Large oscillation.* The oscillation is independent of the steps farther away. So the expected number of cells with a cluster and an oscillation above $a$ is at most $\frac\rho{d_0}\cdot\frac{K(1+a)^2}{n_*}e^{-ca^2}$ by (4.3) on both sides.

*The union.* Let $k$ run over a block of $\frac{n_*}4$ cells, beginning with $0$, say. $J_0$ has at most $K_{\rho,Y}$ blocks. **Claim:** $\mathbb P(\bigcup_kA_k)\le\frac{K(1+a)^3}{\log n_*}$.

*Scan.* The usual proof takes the first $k$ with $A_k$. With slack $a>0$ the future after this $k$ is not a walk conditioned on $R_k$ only, because the earlier failures also say something about the future. So I use another choice. Let $\kappa_1$ be the first $k\ge0$ with $L_k$. Follow the path until the first time $\varsigma_1>\kappa_1$ with $S_{\varsigma_1}<S_{\kappa_1}-2a$. If there is none up to $\kappa_1+n_*$, stop with success. Else let $\kappa_2$ be the first $k\ge\varsigma_1$ with $L_k$, and go on. Stop without success when $\kappa_i\ge\frac{n_*}4$. *If some $A_k$ holds, the scan has success.* Suppose not. Then $k$ is not one of the $\kappa_i$, since $R_k$ is stronger than what is asked there. As $L_k$ holds, $k$ lies in some $(\kappa_i,\varsigma_i)$ with $\varsigma_i\le\kappa_i+n_*<k+n_*$. $L_k$ gives $S_{\kappa_i}\le S_k+a$, and $R_k$ gives $S_{\varsigma_i}\ge S_k-a\ge S_{\kappa_i}-2a$. This contradicts the choice of $\varsigma_i$.

*After a success.* $\kappa_i$ is a stopping time, and $L_{\kappa_i}$ is an event of the past. So given $\kappa_i=q$ and the past, the future is a free walk, and success means exactly that it stays above $-2a$ for $n_*$ steps. Let $N'$ be the number of $k\in[0,\frac{n_*}2)$ with
$$S_{k-i}\le S_k+3a,\quad S_{k+i}\ge S_k-3a\qquad(1\le i\le\tfrac{n_*}2).$$
By (4.3) $\mathbb EN'\le\frac{n_*}2\cdot\frac{K(1+3a)^2}{n_*}\le K(1+a)^2$. After a success at $q$ let $1\le i\le\frac{n_*}4$. The point $q+i$ is counted in $N'$ if the future path $S'_j=S_{q+j}-S_q$ satisfies
$$0\le S'_j\le S'_i\ (0\le j\le i),\qquad S'_{i+j}\ge S'_i\ (0\le j\le n_*).$$
For the points before $q$ this uses $L_q$: $S_{q-j}\le S_q+a\le S_{q+i}+a$. These two events are independent, and they imply success at $q$. With
$$\mathbb P(0\le S'_j\le S'_i,\,j\le i)\ge\frac ci,\qquad\mathbb P(S'_j\ge0,\,j\le n_*)\ge\frac c{\sqrt{n_*}}\tag{7.8}$$
and (4.3) for success,
$$\mathbb E[N'\mid\text{success at }q]\ge\sum_{i\le n_*/4}\frac{\frac ci\cdot\frac c{\sqrt{n_*}}}{K(1+2a)/\sqrt{n_*}}\ge\frac{c\log n_*}{1+a}.$$
There is at most one success. So $\mathbb EN'\ge\mathbb P(\text{success})\cdot\frac{c\log n_*}{1+a}$, and the claim follows.

*Proof of (7.8).* A drift with $|\mu|\sqrt j\le1$ changes the probability of an event with $|S'_j|\le K\sqrt j$ only by constant factors. So let $\mu=0$. Let $H=\epsilon\sqrt j$. From $0$ the walk makes a step in $[1,2]$ and then reaches $H$ before it is below $0$ with probability at least $\frac cH$, by optional stopping. It stays in $(0,H)$ for $j$ steps with probability at most $\frac KHe^{-c/\epsilon^2}$, by (4.3) for the first $H^2$ steps and a constant factor less than $1$ for each further $H^2$ steps. So for small $\epsilon$ it reaches $H$ before the time $j$ and before it is below $0$, with probability at least $\frac c{\sqrt j}$. From there it does the following with a constant probability: it stays above $\frac H2$, ends at the time $j$ in $[2\sqrt j,3\sqrt j]$, and does not exceed its end by more than $\sqrt j$. This proves the second bound. For the first one let the first half of $[0,i]$ be of this kind, and the second half, seen backwards from $i$, too. Then on the first half $S'\ge0$ and $S'\le S'_{i/2}+\sqrt{i/2}\le S'_i$, and on the second half $S'\le S'_i$ and $S'\ge S'_{i/2}-\sqrt{i/2}\ge0$. The two halves are independent. $\square$

Simulation, $a=\frac12$, $1500$ paths each, $n_*=64,256,1024$: the inclusion in the scan holds for every path, and $\mathbb P(\bigcup A_k)\log n_*=0.26,0.24,0.24$.

*Conclusion.* Given $e,\rho$ and a tolerance choose: $Y$; $a$ in (7.7); $b$ in (7.6); $h_0$ and $B$; $m$ in (7.5); then $d_0$ and $\sigma$, small also against $h_m$; then $\delta$. Then $\mathbb E|\Gamma|\le\mathbb E|\Gamma'|+\mathbb E|\Gamma^\pm_{\rm irr}|+K(1-c_1')^{m/4}$ is as small as we want. $\square$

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

**Lemma 11 (few ties).** Use the blocks of length $l$ and the pins $P,Q$ of Step 2, with $P,Q$ coarse, and a grid of intervals of length $r_1$. For a chain $\pi$ on the fine mesh let $z_B(\pi)$ be the excess of $\pi\cup\{P,Q\}$ on $[P,Q]$ over the least $F$ there. An interval $k$ in the block is *tied* if there are $\pi,\pi'$ with $z_B(\pi),z_B(\pi')\le20\gamma$ and $|m_k(\pi)-m_k(\pi')|\ge\sigma'$, or if it is within $\Lambda$ of a pin or in a block without pins, or if a nearly optimal chain has a bin longer than $\Lambda$ within $2\Lambda$ of it.

(a) *Except for a set of blocks whose density tends to $0$ as $\delta\to0$, every chain $\pi$ with $F_*(\pi)\le V(S)+\gamma$ for some $S$ has $z_B(\pi)\le20\gamma$.*

(b) *For fixed $r_1,\sigma'$ the density of the tied intervals is as small as we want, if $\Lambda$ is large, then $t$, $\gamma$ small, $l$ large, then $\delta$ small.*

*Proof.* (a) Adding $P$ and $Q$ costs at most $12\gamma$. On $[P,Q]$ compare with the optimal chain for the wholly coarse mesh there, which is allowed for every $S$. So $z_B(\pi)\le13\gamma+\Delta_B$, where $\Delta_B$ is the least $F_*$ on the coarse mesh of $[P,Q]$ minus the least $F$ on the fine one, plus the taxes $K\sqrt{e\delta}\,\Lambda$ at the ends. $\mathbb E\Delta_B\le K_l\sqrt\delta$ by Lemma 1 and the rounding (9.1) in one block. Use Markov's inequality with $\gamma$.

(b) `slope_compare` holds for one path and all chains at once. So the indicator of a pair $\pi,\pi'$ as in the definition is at most $\frac{{\rm second}(t)+{\rm second}(-t)+40\gamma}{2tr_1\sigma'}$, with mean at most $\frac{K(t+\gamma/t)}{r_1\sigma'}$. The other cases have density at most $K\frac\Lambda l$, the density of blocks without pins, and $K\Lambda e^{-c\Lambda^3}$. $\square$

## 9. Proof of Proposition 4

**9.1 Interpolation.** Let $f(\theta)=\mathbb EV(S_\theta)$ and $G_c(S)=V(S\cup c)-V(S\setminus c)\ge0$. $f$ is a polynomial and $f'(\theta)=\sum_c\mathbb EG_c(S_\theta)$. By Lemma 1 $\frac{f(1)-f(0)}\ell$ is $\varphi(r)-\varphi(2r)$ up to $K\sqrt{e\delta}+o_\ell(1)$. $G_c$ and all quantities below that carry the index $c$ do not depend on whether $c\in S$. So a sum over $c$ may be restricted to $c\notin S$ with the factor $\frac1{1-\theta}$, and to $c\in S$ with $\frac1\theta$. $P(S\setminus c)$ is the one chain $P(S)$ for all $c\notin S$, and $P(S\cup c)$ is $P(S)$ for all $c\in S$.

**9.2 Crude bound.** Move the odd knots of $P(S\setminus c)$ in $c$ one step to the left. By (2.1) there is no new tax. As in Lemma 4 of mesh-upper.md, summed over $c$,
$$G_c\le K\sum_{p\in P(S\setminus c)\cap c}\Bigl(\sqrt\delta|\kappa_p||g_{p-1}|+\delta g_{p-1}^2\bigl(\tfrac1L+\tfrac1{L'}\bigr)\Bigr)+{\rm err}_c,\qquad\sum_c\mathbb E\,{\rm err}_c=o(\sqrt\delta)\,\ell. \tag{9.1}$$
The error contains the terms with $\delta^2$ of Lemma 4 there, with $K_e$ in place of $K$, and two new ones, in cells: the change of the penalty, at most $2e\,T(n^{-2})\le K_e\eta^2U(\lambda^2)+o(1)$, and the change of $\lambda$ in the taxes, at most $K\eta$ times the number of knots, which is at most $K_e\eta^{1/2}U(\lambda)$ because $\lambda^2\ge4nn'\ge\frac{2\sqrt e}\eta$. Both are $o(\eta M)$. By Lemma 1 the bracket is at most $K_e\sqrt\delta\lambda_p(1+g_{p-1}^2)$. By Lemma 2 a set of knots of mass $\mu$ gives at most $K_e\sqrt{\delta\mu}\,\ell$.

**9.3 Bad knots give little.** *The knots of $P(S)$ that are not good give at most $\zeta\sqrt\delta\,\ell$ in (9.1), for large $Y$, then small $\rho$ and $\sigma$, then small $\delta$.* Cases, with the bins $n\le n'$:

* A slope or $\lambda_p$ above $Y$: small mass.
* $n'<\rho_1$: small mass by Lemma 8(a).
* From here on $n'\ge\rho_1$. By Lemma 2 $\sum(1+g_{p-1}^2)$ over these knots is at most $\frac{K_e}{\rho_1}$ per unit length.
* $|\kappa_p|\le\sigma_1$, first term: at most $\frac{K_e\sigma_1}{\rho_1}$.
* $n<\rho$ and $|\kappa_p|\ge\sigma_1$: their number is at most $\frac{\mathcal M(\rho)}{\sigma_1}$, and $\lambda_p\le Y$. So the mass is small by Corollary 10.
* *The second term.* If $n\ge B_1\sqrt\delta$ it is at most $\frac{2\sqrt\delta}{B_1}g^2$, in total $\frac{K_e}{B_1\rho_1}\sqrt\delta$. Let $n<B_1\sqrt\delta$, and let $n_2$ be the bin behind the short bin. If $n_2\le\rho_4$, then $n\ge\frac{\sqrt{e\delta}}{2\rho_4}$ by Lemma 1, and the term is at most $\frac{K\rho_4}{\sqrt e}\sqrt\delta g^2$, in total $\frac{K_e\rho_4}{\rho_1}\sqrt\delta$. If $n_2>\rho_4$, then the two knots are an isolated cluster at threshold $\min(\rho_1,\rho_4)$, of size less than $B_1\sqrt\delta$. The number of these tends to $0$ as $\delta\to0$: for each $\tau>0$ those with $|\kappa_C|\ge\tau$ by Lemma 8(b), and those with $|\kappa_C|\le\tau$ have in the limit at most $\omega(0,\tau)$ by Lemma 9.

The order is $\zeta,Y,\rho_1,(\sigma_1,B_1),\rho_4,\rho,\sigma$ with $\sigma\le\min(\sigma_1,\zeta\rho)$. So Lemma 9 is used twice, here and in Corollary 10.

**9.4 One window.** Fix $S$ and $c=[a,b]$. *The outside* is the path outside $c$ and the last step $g_{b-1}$ and the end $X_{n_1}$, $n_1=N-1$. Here $X_j$, $0\le j\le n_1$, is the walk inside $c$ in units of $\sqrt\delta$, with $X_0=0$. The last step is outside because the flags of $b$ and $b+1$ depend on it. Given the outside, $X$ is a bridge with $n_1$ steps, and it visits all interior points of $c$. An inside is *calm* if $\max|X_j|\le A\sqrt N$.

*Classes of chains.* $\mathcal A_c$: no knot in the open window. $\mathcal O_c$: exactly one knot in it, with both bins in $[\frac\rho2,4Y]$, measured from $a$. $\mathcal X_c$: all others. *Untaxed* means that the tax of the knot in $c$ is left out. Let $a_c$ be the least $F_*$ in $\mathcal A_c$, a function of the outside. Let $\hat v_c$ and $\hat v_c^e$ be the least untaxed costs in $\mathcal O_c$ with the window fine and coarse, and
$$\hat G_c=\min(\hat v^e_c,a_c)-\min(\hat v_c,a_c).$$

*The event $\mathcal H_c$*, a function of the outside: $|X_{n_1}|$ and $|g_{b-1}|$ are at most $\frac14A\sqrt N$; for some calm inside $P(S\setminus c)$ or $P(S\cup c)$ has a good knot in $c$; and $c$ is not *tied*. Here $c$ is tied if for the straight inside one of the intervals of Lemma 11 (with $r_1=\frac\rho{32}$) at a distance at most $4Y+\rho$ from $c$ is tied.

*Calm insides cost little.* Let two calm insides be given. The optimal chain $P$ of the first has the cost for the second at most
$$2\sqrt\delta A\sqrt N\sum_{p\in P\cap c}|\kappa_p|+4\delta A^2N\sum_{p\in P\cap c}\Bigl(\frac1L+\frac1{L'}\Bigr)+2\sqrt{e\delta}\sum_{p\in P\cap c}\lambda_p\ \text{ more.}$$
By Lemma 1 this is at most $K_{A,N,e}\sqrt\delta\,\Lambda$, since the bins at $c$ are at most $\Lambda$ (no long bin near an interval that is not tied). This holds in both directions. So the values $V(S\setminus c)$ and $V(S\cup c)$, over all calm insides, are within $z_0=K_{A,N,e,\Lambda}\sqrt\delta$ of each other. For the difference of the two round the knots in $c$, as in 9.2. For a calm inside this costs at most $K_{A,N,e,\Lambda}\sqrt\delta$. If there is a good knot for one inside, then for every calm inside $\hat v_c$ and $\hat v_c^e$ are within $z_0$ of $V$. A chain in $\mathcal O_c$ with this cost has $\kappa_p^2\le K_{\rho,Y}$, since removing $p$ does not gain more than $z_0$. So its cost for the straight inside is also within $Kz_0$ of $V$. For small $\delta$ this is less than $\gamma$, and Lemma 11(a) applies. Consequently

(9.2) *on $\mathcal H_c$ there are slopes $s_c,s_c'$, functions of the outside, such that for every calm inside every chain of $\mathcal A_c\cup\mathcal O_c$ with cost at most $V+z_0$ has the slopes $s_c\pm\sigma'$ and $s'_c\pm\sigma'$ at the distances in $[\frac\rho8,\frac\rho4]$ to the left and right of $c$.* Let $\kappa_c=s_c'-s_c$. For the good chain $|\kappa_c-\kappa_p|\le2\sigma'$. So $|\kappa_c|\ge\frac\sigma2$. Say $\kappa_c>0$, else take $-W$.

*The model.* Let $\Psi(x)$ be the least cost of a chain with one knot at the place $a$, at the height $W(a)+\sqrt\delta x$, over all outer knots allowed in $\mathcal O_c$, untaxed. For fixed outer knots the derivative in $x$ is $-2\sqrt\delta\kappa$, where $\kappa$ is the kink of this chain. For $|x|\le A\sqrt N$ the minimal chains are as in (9.2). So $\Psi$ is decreasing there, with derivative in $-2\sqrt\delta(\kappa_c\pm2\sigma')$. A knot at $p\in c$ instead of $a$, at the same height, changes the cost at most by $K_{\rho,Y}N\delta$. Let $m\ge0$ be the solution of $\Psi(m)=a_c$, with $m=0$ if $\Psi(0)\le a_c$, and any value above $A\sqrt N$ if there is none. (A knot at the coarse point $a$ is allowed in $\mathcal A_c$, but it may be taxed. So $a_c\le\Psi(0)+8\sqrt{e\delta}\,Y$, and $\Psi(0)<a_c$ is possible. See 9.5(f).) Let $M,M^e$ be the maxima of $X_j$ over all $j\le n_1$ and over even $j$. Then on $\mathcal H_c$, for every calm inside, except in the case of 9.5(f),
$$\hat G_c=2\sqrt\delta\,(\kappa_c\pm2\sigma')\bigl[(M\vee m)-(M^e\vee m)\bigr]\pm K_{\rho,Y}N\delta .\tag{9.3}$$
$m$ and $\kappa_c$ are functions of the outside. The last error is needed only if a chain in $\mathcal O_c$ is within $KN\delta$ of $a_c$ or better.

*Firm windows.* Let $C_1=8\sqrt eY+1$ and $C=\frac{4C_1}\sigma$. The window is *live* if $M>m$, and *firm* if in addition $M^e>m+C$. If it is firm, then $\hat v_c^e\le a_c-C_1\sqrt\delta$ for small $\delta$. If it is not live, or live and not firm, then $0\le\hat G_c\le2\sqrt\delta(\kappa_c+2\sigma')D$ with $D=M-M^e$ after $\tau$.

**9.5 Counting windows.** Numbers are per unit length. $K_1$ depends on $e,Y,\rho,\sigma$, not on $A,N,\sigma',\delta$.

(a) $\sum_c\mathbb P(\mathcal H_c)\le K_1A^2$. For a calm inside the outside is one-sided on both sides of $c$, up to $KA\sqrt{N\delta}$, by (6.1). There are $\frac1{N\delta}$ windows, each with probability $K\frac{A^2N\delta}{\rho'}$.

(b) *Not calm.* $\sum_c\mathbb P(\mathcal H_c,\text{not calm})\le K_1A^2e^{-cA^2}$, since the bridge has an end of size at most $\frac14A\sqrt N$. The windows in which $P(S)$ has a good knot and $|X_{n_1}|$ or $|g_{b-1}|$ is above $\frac14A\sqrt N$, or the inside is not calm: sum (6.1) over the size $a\sqrt N$ of the maximum. This gives $K_1\sum_{a\ge A/4}a^2e^{-ca^2}$.

(c) *Tied.* Good knots of $P(S)$ in tied windows: their number is at most $\frac{K_{Y}}{\rho^2}$ times the density of the tied intervals, since good knots have distance at least $\rho$. The same for firm windows, by 9.6. (Being tied is defined with the straight inside. In the proof of Lemma 11(b) the path with the straight inside in one window near $k$ is compared with $W$: $\mathrm{second}(\pm t)$ and the least costs change at most by $z_0$ for calm insides. This is not larger than $\gamma$ for small $\delta$.)

(d) *Live windows by the first passage.* Let $\tau$ be the first passage of $m$, $n=n_1-\tau$ and $y=X_{n_1}-X_\tau$. For calm insides
$$\sum_c\mathbb P\bigl(\mathcal H_c,\text{ live},\ n\in[2^i,2^{i+1}),\ |y|\ge B2^{i/2}\bigr)\le K_1\frac{2^i}Ne^{-cB^2}\qquad(B\ge0).$$
*Proof.* Let $p$ be the point of the maximum $M$. It is among the last $2^{i+1}$ interior points of $c$. The model chain at $p$ costs less than $a_c$. Moving the knot to a coarse point $t$ outside $c$ gives a chain in $\mathcal A_c$. So as in (5.2) $W(t)\le W(p)+K_1(\sqrt\delta+|t-p|)$ for these $t$ up to $\rho'$, and inside $c$ this is clear. The slack is $K_1\sqrt\delta$ and does not depend on $N$. This is why the first passage and not a tie of size $z_0$ is used here. The set of the points has density $\frac{2^{i+1}}{N\delta}$, and (6.1) gives $K_1\frac{2^i}N$. If $|y|\ge B2^{i/2}$, then the path moves by $\frac B22^{i/2}$ away from $W(p)$ within $2^{i+1}$ steps on one side of $p$, or by this amount between $\tau$ and $p$. With (4.3') this gives the factor $K(1+B)e^{-cB^2}$. $\square$

(e) *Live but not firm.* $\sum_c\mathbb P(\mathcal H_c,\text{live, not firm})\le\frac{K_1}{\sqrt N}$, plus (b). Given the outside and the path up to $\tau$, by Lemma 7 the probability of $M^e\le m+C$ is at most $(1+C)q(n,y)$. By (d) the sum over $i$ and $B$ is at most $K_1\sum_i\frac{2^i}N2^{-i/2}\le\frac{K_1}{\sqrt N}$.

(f) *Ends.* Good knots at the ends $a,b$ of windows have number at most $\frac{K_1}N$, by (6.1). The windows in $\mathcal H$ with $\Psi(0)<a_c$ and $M^e\le C$ have number at most $\frac{K_1}N$ too: moving the knot from $a$ to a coarse point outside $c$ does not help, so $W(t)\le W(a)+K_1(\sqrt\delta+|t-a|)$ outside $c$ and at the even points in $c$, and (6.1) applies to the points $a$. If $\Psi(0)<a_c$ and $M^e>C$, then the best points have $X_p>0$, and (9.3) holds with $m=0$. In the exceptional windows $\hat G_c\le K_1\sqrt\delta(1+D)$, so they give at most $\frac{K_1}{\sqrt N}\sqrt\delta\,\ell$.

**9.6 Separation and packing.** (a) *Two firm windows in $\mathcal H$, for the same $S$, have distance at least $\frac\rho2-2N\delta$.* *Proof.* Let $c,c'$ be closer. A chain in $\mathcal O_{c'}$ has no other knot within $\frac\rho2-N\delta$ of its knot in $c'$, so it is in $\mathcal A_c$. The chain of $\hat v^e_{c'}$ uses a coarse point, so it is allowed for $S\setminus c$ and $S\cup c$ and its tax is at most $8\sqrt{e\delta}Y$. So $a_c\le\hat v_{c'}^e+8\sqrt{e\delta}\,Y<\hat v^e_{c'}+C_1\sqrt\delta\le a_{c'}$. By symmetry $a_{c'}<a_c$. $\square$ (With $M>m$ in place of $M^e>m+C$ this is false for windows in $S$, because an odd point is not allowed there. And the tax would spoil it.)

(b) *Packing.* For each firm window $c\in\mathcal H$ with a calm inside let $\pi_c$ be a chain in $\mathcal O_c$ with cost at most $V(S\setminus c)+z_0$. Then
$$\sum_c\lambda(\pi_c)\le5\ell+K_Y,$$
where $\lambda(\pi_c)$ is the $\lambda$ of the knot in $c$. The bound has no factor $\frac1\theta$ and does not depend on $\rho$. *Proof.* Let $c_1<c_2$ be firm, $L_1'$ the right bin of $\pi_{c_1}$. Suppose $c_2$ lies in this bin at a distance at least $\frac\rho4$ from its ends. Then $\pi_{c_1}$ is in $\mathcal A_{c_2}$ and has the same slope on both sides of $c_2$. $V(S\setminus c_1)$ and $V(S\setminus c_2)$ are both within $z_0$ of $V(S)$, so its cost is within $Kz_0$ of $V(S\setminus c_2)$. By (9.2) for $c_2$, $|\kappa_{c_2}|\le2\sigma'<\frac\sigma2$, a contradiction. By (a) $c_2$ is not closer than $\frac\rho2-2N\delta$ to $c_1$. So $L_1'\le(p_2-p_1)+\frac\rho4+N\delta\le\frac53(p_2-p_1)$ for neighbouring firm windows and small $\delta$. Sum. The left bins are the same. The factor is at most $\frac{10}3$. $\square$

**9.7 From above.** Let $P=P(S\setminus c)$. If $P$ has no knot in $c$, then $G_c=0$. If it has knots in $c$ that are not good, use (9.1) and 9.3, restricted to $c\notin S$. (A good knot is the only knot in $c$.) If it has a good knot $p$ in $c$ and $c\notin\mathcal H$, or the inside is not calm, use (9.1), Lemma 2 and the small numbers in 9.5 (b), (c), with $\lambda_p\le Y$.

Let $P$ have a good knot $p$ in $c\in\mathcal H$, with a calm inside. Then $\Psi(X_p)\le a_c+KN\delta$, so $c$ is live up to the error in (9.3). Move $p$ to the best even point, with the same outer knots. This costs $2\sqrt\delta\kappa_p(X_p-M^e)+KN\delta$ and at most the tax $\sqrt{e\delta}(\lambda_p+2N\delta)$. Also $V(S\cup c)\le a_c$. So
$$G_c\le\hat G_c+\sqrt{e\delta}\,\lambda_p+K_1(N\delta+\sigma'\sqrt\delta D).$$
The taxes: over the firm windows at most $5\sqrt{e\delta}\,\ell$ by 9.6(b), over the others $\frac{K_1}{\sqrt N}\sqrt\delta\,\ell$. Here it is essential that the first sum does not carry the factor $\frac1{1-\theta}$, since $\theta_0$ below depends on $e$. So
$$\sum_c\mathbb EG_c\le\sum_c\mathbb E[\hat G_c;\mathcal H_c]+\sqrt\delta\,\ell\Bigl(5\sqrt e+\frac{\zeta+\text{small}}{1-\theta}\Bigr).\tag{9.4}$$

**9.8 The mean.** Given the outside, use Lemma 7 for the bridge $X$. (9.3) holds for calm insides. For the others both sides of (9.3) are controlled by 9.5(b) and the second moments in (4.4). So
$$\sum_c\mathbb E[\hat G_c;\mathcal H_c]=2\gamma_2\sqrt\delta\,\mathcal K+{\rm error},\qquad\mathcal K=\sum_c\mathbb E[\kappa_c;\mathcal H_c,\text{ live}].$$
The error divided by $\sqrt\delta\,\ell$ is at most: $K_1\sigma'A^2$ from $\sigma'$; $K_1A^3e^{-cA^2}$ from the insides that are not calm; $K_1N\sqrt\delta$; and from $q$ in Lemma 7, by 9.5(d),
$$K_1\sum_i\frac{2^i}N\sum_{B\ge0}(1+B)2^{-i/2}e^{-cB^2}\le\frac{K_1}{\sqrt N}.$$

**9.9 The kinks.** *$|\mathcal K-\mathbb E\sum_{p\in P(S_\theta)}|\kappa_p||\le(\text{small})\,\ell$, without a factor $\frac1\theta$. In particular $\mathcal K\le4\ell$.*

*Proof.* By 9.5(e) and (b) we may restrict $\mathcal K$ to firm windows and calm insides. As $\{c\in S\}$ is independent of all quantities with the index $c$,
$$\mathcal K=\mathbb E\sum_{c\notin S}\kappa_c1\{\mathcal H_c,\text{firm}\}+\mathbb E\sum_{c\in S}\kappa_c1\{\mathcal H_c,\text{firm}\}+{\rm small},$$
and I compare the first sum with the knots of $P(S)$ in the windows not in $S$, and the second one with those in $S$. Let $P=P(S)$.

*Good knots are counted.* A good knot of $P$ in a window $c$ with $\mathcal H_c$ and a calm inside makes $c$ live up to $KN\delta$, for $c\in S$ even $M^e\ge m$. And $|\kappa_c-|\kappa_p||\le2\sigma'$. The other good knots have small number by 9.5. The knots that are not good have a small sum of $|\kappa_p|$: at most $KY^{-1}+\mathcal M(\rho)+\frac{2\sigma}\rho$.

*Firm windows have knots.* Let $c$ be firm. Then $P\notin\mathcal A_c$, since the taxed chain of $\hat v^e_c$ is better than $a_c$. If $P\in\mathcal O_c$, its knot $p$ in $c$ has $|\kappa_p|\ge\kappa_c-2\sigma'$. If $P\in\mathcal X_c$, then the slopes of $P$ at the distances in $[\frac\rho8,\frac\rho4]$ from $c$ are $s_c\pm\sigma'$ and $s_c'\pm\sigma'$. (Here Lemma 11 is used for $W$ itself and all chains. The firm windows near an interval that is tied in this sense have small number by 9.6(a).) So
$$\kappa_c\le2\sigma'+\sum_{p\in P,\ {\rm dist}(p,c)\le\rho/4}|\kappa_p| .$$
In the class $\mathcal X_c$ there are two or more knots in $c$, or one with a bin shorter than $\frac\rho2$, or one with a bin longer than $4Y$. In the first two cases all knots in this sum have a bin shorter than $\rho$. In the third case either this is so for all but the knot in $c$, or this knot is the only one, and its $\lambda$ is above $Y$. By 9.6(a) each knot occurs for at most two firm windows. So
$$u:=\frac1\ell\mathbb E\sum_c\kappa_c1\{\mathcal H_c,\text{firm},P(S)\in\mathcal X_c\}\le2\mathcal M(\rho)+KY^{-1}+K_1\sigma' .$$
This proves the claim, for $c\notin S$ and for $c\in S$. $\square$

**9.10 From below.** Let $P'=P(S\cup c)$, $\mathcal H_c$ hold, the inside be calm, $c$ firm and $P'\in\mathcal O_c$, with the knot $p'$ at an even point. Move $p'$ to the best fine point. Then
$$G_c\ge2\sqrt\delta\,|\kappa_{p'}|(M-X_{p'})-\sqrt{e\delta}(\lambda_{p'}+2N\delta)-K_1N\delta,\qquad X_{p'}\le M^e .$$
So $G_c\ge\hat G_c-\sqrt{e\delta}\lambda_{p'}-K_1(N\delta+\sigma'\sqrt\delta D)$. In the other cases $G_c\ge0$. The taxes sum to at most $5\sqrt{e\delta}\,\ell$ by 9.6(b). The loss is
$$\sum_c\mathbb E\bigl[\hat G_c;\mathcal H_c,\ (\text{not calm, or not firm, or }P'\in\mathcal X_c)\bigr].$$
In $\hat G_c\le2\sqrt\delta(\kappa_c+2\sigma')D$ split at $D=T$. The part with $D>T$ is at most $3\sqrt\delta\,\omega(T)\mathcal K\le12\,\omega(T)\sqrt\delta\,\ell$ by (4.4), given the outside and the path up to $\tau$, for $|y|\le n$. The windows with $|y|>n$ have number at most $K_1\sum_i\frac{2^i}Ne^{-c2^i}\le\frac{K_1}N$ by 9.5(d). The part with $D\le T$ is at most $K_YT\sqrt\delta$ times the number of the windows that are not calm or not firm, plus $3T\sqrt\delta$ times the sum of $\kappa_c$ over firm windows with $P(S\cup c)\in\mathcal X_c$. The last sum is at most $\frac{u\ell}\theta$, by the restriction to $c\in S$. So
$$\sum_c\mathbb EG_c\ge\sum_c\mathbb E[\hat G_c;\mathcal H_c]-\sqrt\delta\,\ell\Bigl(5\sqrt e+12\,\omega(T)+\frac{3Tu}\theta+\text{small}\Bigr).\tag{9.5}$$

**9.11 The ends of $[0,1]$.** $f(\theta_0)-f(0)$: round the knots of $P(\emptyset)$ in the windows of $S_{\theta_0}$. $S$ is independent of $P(\emptyset)$, so these knots have mass at most $2\theta_0$. By (9.1) this is at most $K_e\sqrt{\delta\theta_0}\,\ell$. $f(1)-f(1-\theta_0)$: round the knots of $P(S)$, $S=S_{1-\theta_0}$, in the windows that are not in $S$. These windows are a random set of density $\theta_0$, independent of $W$. Use a first set of constants $\zeta_1,Y_1,\rho^{(1)},\sigma^{(1)}$. The good knots in these windows have number at most $K_{\rho^{(1)},\sigma^{(1)}}\theta_0$ by (6.1), so they give at most $K_e(Y_1K_{\rho^{(1)},\sigma^{(1)}}\theta_0)^{1/2}\sqrt\delta\,\ell$. The other knots give at most $\zeta_1\sqrt\delta\,\ell$ by 9.3.

*End.* Integrate (9.4) and (9.5) over $[\theta_0,1-\theta_0]$, with 9.8 and 9.9, and add 9.11. This proves Proposition 4, with $\ell\beta(S)$ in place of $\mathcal K$. $\square$

**9.12 The order of the constants.** Each line may depend on the lines above it and on nothing below. $\epsilon$ is the tolerance in Proposition 4.

| | Constant | Meaning | Condition | Used in |
|--:|---|---|---|---|
| 1 | $e$ | penalty and tax | $K\sqrt e\le\epsilon$ | Lemma 1, tax in (9.4), (9.5) |
| 2 | $K_e$ | Lemma 2 | $\frac Ke$, no other dependence | 9.2, 9.3, 9.11 |
| 3 | $\zeta_1;Y_1;\rho^{(1)},\sigma^{(1)}$ | first set of good knots | $\zeta_1\le\epsilon$, 9.3 | 9.11 only |
| 4 | $\theta_0$ | ends of $[0,1]$ | $K_e\sqrt{\theta_0}\le\epsilon$, $K_e(Y_1K_{\rho^{(1)},\sigma^{(1)}}\theta_0)^{1/2}\le\epsilon$ | 9.11 |
| 5 | $T$ | truncation of $D$ | $\omega(T)\le\epsilon$, absolute | 9.10 |
| 6 | $\zeta$ | second set | $\zeta\le\epsilon\theta_0$ | (9.4) |
| 7 | $Y$ | slopes, $\lambda$ | $K_eY^{-1/2}\le\zeta$, $TY^{-1}\le\epsilon\theta_0$ | 9.3, 9.9 |
| 8 | $\rho_1;\sigma_1,B_1;\rho_4$ | cases of 9.3 | 9.3 | 9.3 |
| 9 | $\rho$ | long bins | $\mathcal M(\rho)\le\sigma_1\zeta^2/K_{e,Y}$, $T\mathcal M(\rho)\le\epsilon\theta_0$ | 9.3, 9.9, 9.10 |
| 10 | $\sigma$ | kinks | $\sigma\le\min(\sigma_1,\zeta\rho)$ | 9.3, 9.9 |
| 11 | $K_1$, $C_1$, $C$ | from $e,Y,\rho,\sigma$ | defined | 9.4, 9.5 |
| 12 | $A$ | calm | $K_1A^3e^{-cA^2}\le\epsilon\theta_0$ | 9.5(b), 9.8 |
| 13 | $N$ | cells in a window | $K_1T/\sqrt N\le\epsilon\theta_0$ | 9.5(e), 9.8, 9.10 |
| 14 | $\sigma'$ | ties | $\sigma'\le\frac\sigma{16}$, $K_1TA^2\sigma'\le\epsilon\theta_0$ | 9.4 to 9.10 |
| 15 | $\Lambda;t;\gamma;l$ | Lemma 11 | density of ties small against $\theta_0,K_1,\sigma'$ | 9.5(c) |
| 16 | $\delta$ | mesh | $z_0=K_{A,N,e,\Lambda}\sqrt\delta\ll\gamma$, $K_1N\sqrt\delta\le\epsilon$, all $o(1)$ | all |
| 17 | $\ell$ | length | large | 9.1 |

Inside Corollary 10 and Lemma 9, for given $e$ and a tolerance: $Y,\rho_1,\tau,\rho_2$; then for Lemma 9 with $\rho=\rho_2$: $Y,a,b,h_0,B,m,\sigma,d_1$; then $\rho_0$; then $\delta$. These constants are internal. They give only the function $\omega$ in $\mathcal M(\rho)\le\omega(\rho)+o(1)$, which depends on $e$ and on nothing else in the table.

The places where a circle could arise, and why there is none: (i) $K_e$ does not depend on $Y,\rho$. (ii) The tax error is $\sqrt e$ without $\frac1{\theta_0}$, by 9.6(b). With this factor there would be a circle, since $\theta_0$ depends on $e$. (iii) $T$ is chosen before $\rho$, because $\omega(T)$ in (4.4) is uniform in the drift and is multiplied by $\mathcal K\le4\ell$, not by the number of live windows. (iv) The numbers in 9.5(d), (e) have $K_1$ without $N$, because live windows have the slack $K_1\sqrt\delta$, not $z_0$.

## 10. Lean

| Package | Content | Uses from Lean | Lines |
|---|---|---|--:|
| P1 | Section 3: `PhiLaw` from Propositions 4 and 5, rational ratios | `phi_cont`, `phi_refine`, `mesh_excess_upper`, `mesh_excess_lower`, `gridC_tendsto` | 300 |
| P2 | Lemma 6, exchangeability, (4.1) to (4.3) | `gaussLaw_comp`, `stay` and `stay_eq` in `MeshExcess/LowerWalk` | 900 |
| P3 | Lemma 7 and (4.4): bridge, first passage, odd start, tail | the block swap of `UpperSwap` for the bridge | 1100 |
| P4 | Lemmas 1, 2 and 2a with $e$, site cost, new flag, fourth power | all of `MeshExcess/Upper*` (about 2800 lines) as a pattern | 1200 |
| P5 | (5.1) to (5.3), one path | `cut_change`, `inner_knot`, `stepOf_split` | 700 |
| P6 | (6.1), Lemma B, Lemma 8 | `bent_prob`, `smooth_prob`, `block_max`, P2 | 2300 |
| P7 | (7.1) to (7.6) | `lintegral_shift`, `dens_second` | 1500 |
| P8 | (7.7), approximate points of increase | `barrier`, `stay_append` for the lower bounds | 700 |
| P9 | Section 8 and Lemma 11 | `slope_compare`, `second_mean`, `pick_shift`, `pin_cut`, `flat_prob`, `no_pin`, `local_excess` | 1100 |
| P10 | 9.1 to 9.3, 9.11 | `round_le`, `extra_sum` | 900 |
| P11 | 9.4 to 9.10 | P3, P9 | 2300 |
| | Sum | | 13000 |

In earlier plans of this project the files became up to one and a half times as long. So I expect 13000 to 20000 lines. The first version said 11000 to 17000. The difference is Lemma B, (4.4), the packing 9.6 and the taxes.

*Order of work.* P2 and P3 are independent, elementary and safe. P9 is mostly a new use of existing lemmas. P7 with P8 and P11 carry the risk. They should be refereed before any Lean. Lemma 9 can be done first, because it does not depend on the rest except (4.3) and (5.1).

*Contract.* Propositions 4 and 5, Corollary 10 and Lemma 9 are good interfaces. With them as hypotheses P1 can be checked in Lean at once.

*The route with ground states.* The paper proof in limit-constants.md needs in Lean: Brownian motion or limits of walks on the whole line, existence and uniqueness of the ground state, the local limit (Lemma 9 there), Lemmas 10 to 14, and section 4.4 of mesh-excess.md, which is not the proof in Lean. My guess, without a plan, is 10000 to 15000 lines. It does not avoid Lemma 12, and Denisov's theorem and Bessel processes are not in Mathlib as far as I know. I did not search Mathlib for this note. So I would not take it. A cheaper mix is possible: sections 3, 4, 8 and 9 here, with Corollary 10 and Lemma 9 replaced by a compactness argument with ground states. This saves P7 and a part of P6, and it costs the ground state.

## 11. What is not checked

1. *A second agent has read section 9 in its first version.* It found five gaps there: the tax in (9.2), the separation for windows in $S$, the excess for calm insides, the condition on $X_{n_1}$, and the first passage. All are repaired in this version. The review did not cover sections 5 to 8 to the same depth, and nobody has read this version. No human has read any of it.
2. *Constants are named, not computed.* The order is in 9.12.
3. *Lemma 11 and Step 2 of section 8* use the Lean lemmas `flat_prob`, `no_pin`, `pin_cut`, `local_excess`, `slope_compare`, `second_mean` for general partitions. Some are stated for optimal chains. I read their proofs, but I did not write the general versions.
4. *Measurability.* $\mathcal H_c$ contains a supremum over calm insides, and being tied one over chains. Chains are finitely many. For the insides use outer measures or a countable dense set.
5. *The most technical proofs* are Lemma B with (c) of Lemma 8, (7.6), and 9.4 to 9.10. They are written out, but their standard parts (Gaussian tails of the oscillation, the overshoot, the first odd step) are only named.
6. *Numbers.* Tested by simulation: Lemma 6, (4.1) in all parities, (4.4), Lemma 7, the identity in (5.3), the probability to avoid a fixed band, and the scan in (7.7). The claims on clusters are not tested in this note.

## 12. The routes in the question

* *(a) Rigidity as uniqueness in both halves.* This works, but for the slopes and not for the curves. Closeness of the curves (the form (R) in section 15.2 of limit-constants.md) does not control the kinks: two close knots with opposite kinks change the curve very little and the sum of the kinks by a constant. The total variation at a fixed scale does not see such pairs. Corollary 10 shows that they are rare. (R) itself is not needed.
* *(b) Density of isolated kinks with a chain on a fixed coarse mesh.* I first tried to compare the chain of $r$ with the chain on a fixed mesh $\frac1{r_0}$. It fails. The coarse chain has excess of order $r_0^{-1/2}$. So a knot that splits a coarse bin into $\alpha$ and $\beta$ is only known to have $\alpha\beta\le Kr_0^{-1/4}$ by `inner_knot`, while the coarse bins may be as short as $\frac1{r_0}$. Two chains that both have excess tending to $0$ are needed.
* *(c) An inequality between two values of $r$.* This is the form of the proof: $D(r)$ and $D(r')$. The unknown $\beta$ cancels as in section 6.1 of limit-constants.md.
* *Subadditivity.* I found none. $\sqrt r(\varphi(r)-C)$ is not known to be monotone along $r,4r,\dots$, and the errors of a direct comparison are of order one for neighbouring scales.
* *First moment for all bad knots.* It fails for flat isolated clusters: the count is $K_\rho$ and does not tend to $0$. It also fails for the end points of accumulations of knots. These are typical and flat. They have to be allowed, and in 9.3 the penalty makes their contribution small.
* *A forbidden length $B\sqrt\delta$ in place of the penalty.* The price is $B\sqrt\delta$ times the number of flat isolated pairs. So it needs Lemma 9 again.
* *Only the lower half.* Without Lemma 9 the windows give $\liminf D(r)\ge2\sqrt{1/2}\,\gamma_2\liminf\beta^{\rm good}$, where only good knots are counted. This is no limit.
