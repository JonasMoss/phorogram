# The limit of $\sqrt r(\varphi(r)-C)$ with finite Gaussian chains only

**Status.** Paper proof, written by one agent. All steps are written out. A referee, another agent, read the version of commit 8b44185 completely ([report](../reviews/phi-law-referee.md)): the route is right, there is no circle in the constants, and four statements were false as written. These (E1 to E4 there) and the smaller points E5 to E11 are repaired. The same referee then read the version of commit 84d468c. This second reading confirmed the repairs, found one new error, in 9.5(a), and named eleven points that were missing for Lean in stages 1 to 4. All of this is put in here. Stages 1 to 4, up to Lemma 9, are now proved in Lean (section 10). After that (5.2) to (5.6), Lemma 8 and Corollary 10 were written anew for stage 5. This repairs one gap, a run of short bins at an end of $[0,\ell]$, and removes the old Lemma B. The same referee read the new version ([report](../reviews/phi-law-stage5-referee.md)) and found no error in the proof of Corollary 10, one gap in 9.3 and some missing constants. These are repaired. The statements of stage 5 are written in Lean and elaborate, without proofs. No human has read any of the note. Constants are named, not computed. Their order is in 9.12, and section 11 lists what I did not check. The result is the last hypothesis of the Lean project, `ScoreWeight.PhiLaw`.

**Statement.** There is $c_H>0$ with $\sqrt r\,(\varphi(r)-C)\to c_H$ as $r\to\infty$ over the real numbers.

**Answer to the question.** I found no obstruction. The proof below uses no ground state, no Brownian motion on the line, no Bessel process and no value of $c_H$. The two price trick is replaced by a comparison of $r$ and $2r$. The unknown density $\beta$ cancels, because two nearly optimal chains have nearly the same total variation of the slope. The proof is not short. My estimate for Lean is 14000 to 21000 lines (section 10). The hardest part is Lemma 9, a finite form of Lemma 12 of [limit-constants.md](limit-constants.md). It is needed for the bound of $D(r)$ from above, and for the comparison of the kinks.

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

*Windows.* Fix an even $N$. Window $c$ consists of $N$ fine cells and begins at an even point. A set $S$ of windows is *coarse*: in the interior of these the odd points are forbidden. $V(S)$ is the least $F_*$ over allowed chains and $P(S)$ the optimal chain. All bounds below hold for every fixed $S$, uniformly. In sections 5 to 7 $S$ may be any set of forbidden odd points. The windows play no role there. Lean can write a forbidden point as a point with a site cost. The cost $1+F_*([0,\ell])$ is enough, where $[0,\ell]$ is the chain with one bin: a chain through such a point is worse than this one.

*Ends.* Let $\ell=\delta M$ with $M$ even. $0$ and $\ell$ are knots of every chain, but they are not interior knots.

*Ties.* $P(S)$ is found from the right end. Before the knot $m$ comes the least point that is an optimal last knot for the chains from $0$ to $m$. This is `prev` in `MeshExcess/Basic`. So $P(S)$ is a measurable function of the path, and in section 7 of the pair $(\theta,W)$. Uniqueness of the optimal chain is not needed anywhere.

**Lemma 1 (optimal knots, price).** At every interior knot of $P(S)$
$$LL'\ge\tfrac12\sqrt{e\delta},\qquad|\kappa|\le\tfrac32\lambda,\qquad\tfrac1L+\tfrac1{L'}\le\frac{2\lambda}{\sqrt{e\delta}} .$$
Also $0\le V(S)-\min F\le K\sqrt{e\delta}\,\ell+\frac{e\delta}\ell$, where the minimum is over the same allowed chains.

*Proof.* Remove the knot. As in Lemma 2 of mesh-upper.md
$$\frac{LL'}\lambda\kappa^2+\frac34\frac{e\delta\lambda}{LL'}\le\frac{LL'\lambda}4+\sqrt{e\delta}\,\lambda .$$
With $LL'=x\sqrt{e\delta}$ this is $\frac34\le\frac{x^2}4+x$, so $x\ge\frac12$. Then $\kappa^2\le\frac{\lambda^2}4+\frac{\sqrt{e\delta}\lambda^2}{LL'}\le\frac94\lambda^2$. The price is Lemma 3 there. With $v(a)$ for the penalty $\frac an$ the sum runs over $a=\frac e4,\frac e{16},\dots$ and gives $2\sqrt3\sqrt e\,\eta M+\frac eM$, and the tax gives $2\sqrt e\,\eta M$. A site cost only falls when a knot is removed. The values of the flags $\chi$ play no role. $\square$

(2.2) *$\mathbb EV(S)\le4\ell$ for $\ell\ge1$, $\delta\le\frac18$ and every $S$.* *Proof.* Take $k=\lfloor\ell\rfloor$ bins of equal length and round their ends down to coarse points. The bins have length between $\frac34$ and $\frac94$. In the mean a bin costs at most $\frac1{12}(\frac94)^3+1+\frac43e\delta+2\sqrt{e\delta}\,\frac94<4$. $\square$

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

**Lemma 2a (long bins are rare).** Let $\Lambda\ge K$ and $\delta\le\frac1K$. For each integer $n\ge0$ there is one event $\mathcal L_\Lambda(n)$ with $\mathbb P(\mathcal L_\Lambda(n))\le Ke^{-c\Lambda^3}$ and the following property outside it. *Let $W'$ be any path with $\sup|W'-W|\le2$, and $[q,q']$ any bin with $L=q'-q\ge\Lambda$ that meets $[n,n+1]$. Then the insertion of some coarse point into this bin lowers $\sum(\frac{L^3}{12}+\frac{(\Delta W')^2}L)$ by more than $1+L$.*

Call a chain *nearly optimal* if no insertion of one coarse point lowers its $F$ by more than $1+L$, where $L$ is the length of the bin that is cut. So outside $\mathcal L_\Lambda(n)$ no nearly optimal chain for any such $W'$ has a bin of length at least $\Lambda$ that meets $[n,n+1]$. An optimal chain of $F_*$ is nearly optimal for every $S$, since the new penalty and tax are at most $1+L$ for small $\delta$. The same is true if some of the taxes are left out.

*Proof.* For an integer $j$ let $[j]$ be the last coarse point that is at most $\min(j,\ell)$, and $O_j$ the oscillation of $W$ on $[j-1,j+2]\cap[0,\ell]$. For integers $i<i'$ let $m=\lfloor\frac{i+i'}2\rfloor$, $\alpha=\frac{m-i}{i'-i}$ and
$$Z_{i,i'}=W([m])-(1-\alpha)W([i])-\alpha W([i']) .$$
$\mathcal L_\Lambda(n)$ is the event that there are $i\le n+1$ and $i'\ge n-1$ with $k=i'-i\ge\Lambda-1$ such that $|Z_{i,i'}|\ge\frac{k^2}{40}$, or $|W([i'])-W([i])|\ge k^2$, or $O_i+O_{i'}\ge\frac{k^2}{400}$. These variables are normal with variance at most $Kk$, or oscillations over three unit intervals. So each pair has probability at most $Ke^{-ck^3}$. There are at most $k+3$ pairs with the difference $k$. This gives the bound.

Let $\mathcal L_\Lambda(n)$ not hold, and let $W'$ and $[q,q']$ be given. Take $i=\lfloor q\rfloor$, $i'=\lfloor q'\rfloor$ and $t=[m]$. Let $y$ be the height of $W'(t)$ over the chord of $W'$. The change from $W'$ to $W$ costs at most $4$, that of the end points at most $O_i+O_{i'}$, and that of the weight $\alpha$ at most $\frac KL|W([i'])-W([i])|+K$. So $|y|\le\frac{k^2}{40}+\frac{k^2}{400}+KL\le\frac{L^2}{20}$ for $\Lambda\ge K$. With the parts $u,u'$ of $L$ the insertion of $t$ lowers the cost by $\frac{uu'L}4-\frac{y^2L}{uu'}$, and $uu'\ge\frac{L^2}4-K$. This is at least $\frac{L^3}{16}-KL-\frac{L^3}{90}>1+L$. $\square$

**The good knots.** A knot $p$ is *good* if both bins are at least $\rho$, $|\kappa_p|\ge\sigma$, and $|s|,|s'|,\lambda_p\le Y$. The *mass* of a set of knots is $\mathbb E\sum\lambda_p/\ell$. The total mass is at most $2$. The mass of the knots with a slope or $\lambda$ above $Y$ is at most $KY^{-1}$, from the bound for $\mathbb EF$. The order of all constants is in 9.12.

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
* *Staying on one side.* Let $J\ge1$ and $|\mu|\sqrt J\le1$. $K$ is absolute. For a walk with drift $\mu$ and start $y\ge0$
$$\mathbb P(y+S_j\ge0\text{ for }1\le j\le J)\le\frac{K(1+y)}{\sqrt J}.\tag{4.3}$$
 *Proof.* $\mathbb E(\min_{j\le J+1}S_j)^+=\frac1{J+1}\mathbb ES_{J+1}^+\le\frac2{\sqrt{J+1}}$. Let $y\le1$. If the first step is in $[2,3]$ and the walk after it stays above $-y$ relative to its new start, then the minimum is at least $\frac12$. The first step is independent of the rest. For $y>1$ look only at the multiples of $\lceil y^2\rceil$. In the units of these blocks $y$ is at most $1$ and there are about $J/y^2$ steps. $\square$
 With a third of the steps at the start, a third at the end (reversed) and the density in the middle, the probability to stay and to end in a given unit interval at the height $z$ is, for $z\ge0$ and the same $\mu$, at most
$$K(1+y)(1+z)J^{-3/2}.\tag{4.3'}$$
* *Tail of the loss.* There is $\omega(T)\to0$ with
$$\mathbb E[D_n1\{D_n>T\}\mid S_n=x]\le\omega(T)\quad\text{for all }n\text{ and }|x|\le n,\qquad\mathbb E[D_n^2\mid S_n=x]\le K\Bigl(1+\frac{|x|}n\Bigr)^2 .\tag{4.4}$$
 The same holds for the odd start with $n\ge1$. *Proof.* Let the maximum be at $j$ and $D_n>0$, and let $\mu=\frac xn$. On events of at most $\frac34n$ steps the bridge is a walk with drift $\mu$, up to a factor $2$ in the probability. If $\mu>0$ and $0<j<n$, reverse the path. Then the step after $j$ takes the role of the step into $j$. So let $\mu\le0$ first, and let $g$ be the step into $j$, so $D_n\le g$. The path before this step, seen backwards, has the drift $|\mu|$ and stays below the height $g$ for $i\wedge\frac n4$ steps, $i=j-1$. By (4.3) and Girsanov this has probability at most
$$K(1+g)\,e^{|\mu|g}\,(1+i)^{-1/2}e^{-\mu^2i/2}\qquad(i\le\tfrac n4),$$
 since the density of the drift is $e^{|\mu|S_i-\mu^2i/2}$ and $S_i\le g$. The step $g$ itself has the density $\phi(g+|\mu|)$, and $e^{|\mu|g}\phi(g+|\mu|)=\phi(g)e^{-\mu^2/2}$. So the factor $e^{|\mu|g}$ does no harm. The path after $j$ stays below for $\frac n2\wedge(n-j)$ steps, with probability at most $K((1+n-j)^{-1/2}+|\mu|)\wedge1$. The sum over $j\le\frac n2$ is at most $K(1+g)(n^{-1/2}+|\mu|)\min(\sqrt n,\frac1{|\mu|})\le K(1+g)$ times $\phi(g)e^{-\mu^2/2}$, and the sum over $j>\frac n2$ is at most $K(1+g)n^{-1/2}e^{-c\mu^2n}(\sqrt n+|\mu|n)\le K(1+g)$ times the same. Integrate $g$ or $g^2$ over $g>T$. There remain the ends, where a maximum has only one neighbour: $j=n$ with $\mu>0$, or $j=0$ with an odd start and $\mu<0$. There $D_n$ is at most the size of one normal step with mean $|\mu|$. For $|\mu|\le1$ this gives $\omega(T)$ again, and in general $K(1+|\mu|)^2$ for the square. $\square$ (Simulation for $n=64,256$ and $\mu$ from $-1$ to $1$: the mean above $T=2$ is at most $0.0024$ in all cases.)

**Lemma 7 (threshold).** Let $S$ be a walk with $n_1$ steps, conditioned on $S_{n_1}=x$, and $m\ge0$. Let $M$ and $M^e$ be the maxima over all times and over even times, and $\tau$ the first time with $S_\tau>m$. Then
$$\Bigl|\mathbb E[(M\vee m)-(M^e\vee m)]-\gamma_2\mathbb P(\tau\le n_1)\Bigr|\le\mathbb E\bigl[q(n_1-\tau,x-S_\tau);\tau\le n_1\bigr]+\mathbb E[S_\tau-m;\tau=n_1]\,1\{n_1\text{ odd}\},$$
with $q(n,y)=\min(K+\frac{K|y|}{n\vee1},\frac{K(1+|y|/\sqrt n)}{\sqrt n})$. Moreover $\mathbb P(M^e\le m+a,\ \tau\le n_1)\le(1+a)\,\mathbb E[q(n_1-\tau,x-S_\tau);\tau\le n_1]$ for $a\ge0$.

*Proof.* Given the walk up to $\tau$, the rest is a walk with $n_1-\tau$ steps conditioned on its end. Use (4.2) if $\tau$ is even, and the odd start with $o=S_\tau-m$ if $\tau$ is odd and $\tau<n_1$. If $\tau=n_1$ is odd, there is no later even time, and the loss is $S_\tau-m$. This is the last term. It cannot be left out: for $n_1=1$, $m=0$, $x>0$ the left side is $|x-\gamma_2|$ and $q=K$. For the last claim: all later even points stay below $m+a$, so below $S_\tau+a$. Use (4.3) for the first half of the rest, or for the first $(n/y)^2$ steps if $|y|>\sqrt n$. $\square$

Numbers, from a small script that is not kept. Lemma 6 held for 2000 random sequences up to rounding. (4.1) was compared with $10^5$ bridges for $n=8,64,256$ and $x/\sqrt n=-2,0,2$. Eight of nine values agreed within two standard errors. For $n=256$, $x=0$ the simulation gave $0.2381\,(0.0011)$ and the formula $0.2416$, a difference of $3.2$ standard errors. A second run with $6\cdot10^5$ bridges and another seed gave $0.2414\,(0.0005)$, so this was chance. The ratio in Lemma 7 for a free walk is $0.236,0.236,0.239$ (errors $0.002$ to $0.01$) at $N=1024$ for $m/\sqrt N=\frac14,1,2$. The limit is $0.2413$.

## 5. Shapes of the path near a cluster

A *cluster* at threshold $\rho$ is a maximal run of knots with bins shorter than $\rho$ between them. Its size $d$ is the distance of its first and last knot. Its net kink $\kappa_C$ is the slope after it minus the slope before it. The knots of a run are interior knots. It is *isolated* if it has a bin on each side and both of these outer bins are at least $\rho$. So a run that begins at $0$ or ends at $\ell$ is not isolated, and an isolated cluster has distance at least $\rho$ from $0$ and $\ell$. A single knot with two long bins is an isolated cluster of size $0$.

In (5.3), (5.4) and (6.1) only clusters and knots are considered whose two outer bins have slopes and lengths at most $Y$. The conditions are written in each statement. The number of isolated clusters with an outer slope above $Y$ is at most $\frac8{\rho Y^2}$ per unit length by (2.2), since such a bin costs at least $\rho Y^2$. The number of bins longer than $Y$ is at most $\frac{48}{Y^3}$ in the same way. Where I speak of a slope above $Y$ or $Y'$ below, a bin longer than this is included. In section 7 only the slopes are bounded by $Y$. This also concerns the slope on the far side of the cluster of a given knot. So where a threshold $\rho$ is chosen after $Y$, a new larger $Y'=Y'(\rho)$ is used for the clusters. $K$ may depend on $Y$. Steps of $W$ above $\delta^{1/4}$ are ignored in (6.1): their expected number per unit length is at most $\frac K\delta e^{-c\delta^{-1/2}}\to0$. In (5.3) and (5.4) the condition is written out (*calm*). In section 7 they are in the event $\mathcal X$.

**(5.1) One side.** Let $q$ be an allowed coarse point in a bin of length $L\ge\rho$, at distance $u$ from the near end, $u\le\frac\rho2$. Insertion must not help. The cubes fall by at least $\frac{\rho Lu}8$, the squares rise by at most $\frac{2y^2}u$, where $y$ is the distance of $W(q)$ from the chord, the penalty by $\frac{2e\delta}u$, the tax by $\sqrt{e\delta}L$. So $|y|\ge\frac{\rho u}6$, if $\rho u\ge32\sqrt{e\delta}$. This holds for every path and every $u\le\frac L2$. It does not use the slope. Let $d_0>0$, and let the steps of $W$ at distance at most $\rho$ from the cluster be at most $2\delta^{1/4}$. If $\delta$ is small against $d_0$, then the path cannot cross this gap for $u\ge d_0$. So $W$ minus the chord has a constant sign at the distances in $[d_0,\frac\rho2]$.

**(5.2) The exchange.** Let $a<i\le j<z$ be points of the chain, let $a'$ be the right neighbour of $a$ and $z'$ the left neighbour of $z$, so $a'\le i$, $j\le z'$. Let $t$ be a coarse point with $a<t<z$. Replace all points between $a$ and $z$ by $t$. The old chain costs at least the squares of the chords $[a,i]$ and $[j,z]$ and the cubes of $[a,a']$ and $[z',z]$, since dropping knots does not raise the squares, and penalty, tax and site costs are at least $0$. The site cost of $z$ is on both sides, and that of $t$ is $0$. So in lengths, with $A=W(i)-W(a)$, $B=W(z)-W(j)$,
$$\frac{A^2}{i-a}+\frac{B^2}{z-j}+\frac{(a'-a)^3+(z-z')^3}{12}\le\frac{(W(t)-W(a))^2}{t-a}+\frac{(W(z)-W(t))^2}{z-t}+\frac{(t-a)^3+(z-t)^3}{12}+\frac{e\delta}{t-a}+\frac{e\delta}{z-t}+2\sqrt{e\delta}\,(z-a).\tag{5.2}$$
This holds for every path, every site cost and every such $t$. It is `exchange`, and it is the only place where optimality is used in (5.3) and (5.4). Let $s,s'$ be the slopes of the chords $[a,i]$, $[j,z]$, and $u=t-i$ (with sign), $y=W(t)-W(i)$, $v=W(j)-W(i)$, $d=j-i$. Then the change of the squares is exactly
$$-2(s'-s)y+2s'v-s^2u-s'^2(d-u)+\frac{(y-su)^2}{t-a}+\frac{(v-y-s'(d-u))^2}{z-t}.\tag{5.2'}$$

*Calm.* In (5.3) and (5.4) the steps of $W$ at distance at most $1$ from the knot $p$ are assumed to be at most $s_0$, a small constant. The number of steps near a unit interval is of order $\frac1\delta$, so this fails with probability at most $\frac K\delta e^{-s_0^2/(2\delta)}$.

**(5.3) Peak at a cluster.** *For all $e,Y,\tau,\rho$ there are $K,w,s_0,d_1,\delta_0>0$ with the following property. Let $\delta\le\delta_0$, and let $p\le q$ be knots with $q-p\le d_1$. There is no condition on the bins between them. Let the bin on the left of $p$ and the bin on the right of $q$ have lengths in $[\rho,Y]$ and slopes at most $Y$, and let the net kink be $\kappa_C\ge\tau$. If $p$ is calm, then for all coarse $t$ with $|t-p|\le w$*
$$W(t)\le W(p)+K\bigl((q-p)+\sqrt\delta+|t-p|\bigr).$$
For $\kappa_C\le-\tau$ the same holds for $-W$, since $F_*$ is the same for $W$ and $-W$.

*Proof.* Use (5.2) with the two outer bins, $i=p$, $j=q$. Then $a'=i$ and $z'=j$. By Lemma 1 the slopes inside differ from $s$ by at most $3(Y+d_1)$, so $|v|\le K_Yd$. For $|u|\le\frac\rho2$ and $d\le\frac\rho4$ the denominators are at least $\frac\rho4$. The cubes change by at most $K_Y(d+|u|)$, the penalty is at most $\frac{8e\delta}\rho$ and the tax at most $6Y\sqrt{e\delta}$. So (5.2') gives
$$0\le-2\kappa_Cy+K_{Y,\rho}(d+\sqrt\delta+|u|)+\tfrac{16}\rho y^2 .$$
So for $y\ge0$ either $y\le\frac{K_{Y,\rho}}\tau(d+\sqrt\delta+|u|)$ or $y\ge\frac{\tau\rho}{16}$. Choose $w,d_1,\delta_0,s_0$ so small that the first bound is at most $\frac{\tau\rho}{64}$ and two steps are at most $\frac{\tau\rho}{64}$. At the coarse point next to $p$ the first case holds, and between neighbouring coarse points the case cannot change. $\square$

**(5.4) Peak at the end of a run.** *For all $e,Y,\tau,\rho_1$ there is $\rho_2>0$, and for every $d_1>0$ there are $K,w,s_0,\delta_0>0$ with the following property. Let $\delta\le\delta_0$. Let $p$ be a knot with left bin $[i,p]$ and right bin $[p,j]$, $\rho_1\le j-p\le Y$, both slopes at most $Y$, $\kappa_p\ge\tau$. Let $a_0\le p-d_1$ be a point of the chain such that all bins between $a_0$ and $p$ are shorter than $\rho_2$, and let $p-i\le w$. If $p$ is calm, then for all coarse $t$ with $|t-p|\le2w$*
$$W(t)\le W(p)+K\bigl(\sqrt\delta+|t-p|\bigr).$$
The same holds for $\kappa_p\le-\tau$ with $-W$, and for a run on the right of $p$. $\rho_2$ does not depend on $d_1$, and $d_1$ may be much smaller than $\rho_2$.

*Proof.* We may take $d_1\le\min(c\tau,\rho_1)$, since a smaller $d_1$ is a weaker assumption on the run; here $c=\frac1{32}$, and $\rho_2\le c\tau$. Let $u=t-p$, $y=W(t)-W(p)\ge0$, and suppose $4|u|\le d_1$ and $y\le\min(\frac{\tau d_1}{64},\frac{\tau\rho_1}{64})$. Put
$$h=\max\bigl(2|u|,\tfrac{32}\tau y\bigr)\le\tfrac{d_1}2 .$$
The larger $y$ is, the more knots of the run are dropped. Let $a<p$ be the largest point of the chain with $p-a\ge h$. It is in the run, and $\hat n=p-a$ is at most $h+\rho_2$. Also $\hat n\ge p-i\ge c_e\sqrt\delta$ with $c_e=\frac{\sqrt e}{2Y}$, by Lemma 1 at $p$, since the bin on the right is at most $Y$. Use (5.2) with this $a$, with $i=j=p$ and $z=j$. So $d=v=0$ in (5.2').

* *Kink.* By Lemma 1 the slopes between $a$ and $p$ differ from the slope of $[i,p]$ by at most $\frac32\sum\lambda\le3\hat n$. So the chord $[a,p]$ has a slope $\hat s$ with $\hat\kappa=s'-\hat s\ge\tau-3(h+\rho_2)\ge\frac34\tau$.
* *Squares.* $t-a\ge\frac{\hat n}2$. By the choice of $h$, $\frac{(y-\hat su)^2}{t-a}\le\frac{4y^2}{\hat n}+\frac{4\hat s^2u^2}{\hat n}\le\frac\tau8y+K_Y|u|$. The other quotient is at most $\frac{4}{\rho_1}(y^2+K_Yu^2)\le\frac\tau{16}y+K_{Y,\rho_1}|u|$.
* *Cubes.* The first bin $m=a'-a$ of the old chain is at most $\rho_2$, and $\hat n+|u|\le m+2h$. So the cube on the left rises by at most $\frac1{12}\bigl((m+2h)^3-m^3\bigr)\le h(\rho_2+2h)^2$. Since $\rho_2+2h\le2c\tau$, this is at most $\frac{\tau^2}{256}(2|u|+\frac{32}\tau y)=\frac\tau8y+\frac{\tau^2}{128}|u|$. The cube on the right rises by at most $K_Y|u|$.
* *Penalty and tax.* $\frac{e\delta}{t-a}\le\frac{2e\delta}{c_e\sqrt\delta}$, and the tax is at most $4Y\sqrt{e\delta}$. Together at most $K\sqrt\delta$.

The sum is $0\le-\frac32\tau y+\frac5{16}\tau y+K(|u|+\sqrt\delta)$, so $y\le\frac K\tau(|u|+\sqrt\delta)$. This was shown for $0\le y\le c_1=\min(\frac{\tau d_1}{64},\frac{\tau\rho_1}{64})$. Choose $w,\delta_0,s_0$ such that this bound is at most $\frac{c_1}4$ for $|u|\le2w$ and two steps are at most $\frac{c_1}4$. Then $y$ cannot cross the gap, as in (5.3). For a run on the right take the mirror image of these computations. The flags are not symmetric, but only $0\le\chi\le1$ was used. $\square$

*What is new against the first version.* There $h$ was $2|u|$ for all $y$. Then the gap reached only up to $c\tau\max(|u|,n)$. This is a few $\sqrt\delta$ near $p$, and single steps cross it. Lemma B with its renewal argument was needed for these crossings. With $h$ growing with $y$ the gap reaches up to a constant, and no step crosses it. The sharper bound $\alpha\sqrt\delta$ over the line is not needed for the count.

**Twins.** Points $i<j$ are *twins* with constants $K,w$, if $i\ge w$ and for $W$ or for $-W$
$$|W(j)-W(i)|\le K(j-i),\qquad W(t)\le W(i)+K(j-i)+K|t-i|\quad\text{for all coarse }t\text{ with }|t-i|\le w.$$

(5.5) *(i) In (5.3) with $p<q$ the points $p,q$ are twins. (ii) In (5.4) the points $i,p$ are twins, and for a run on the right $p,j$. In both cases their distance is at least $c_e\sqrt\delta$, with $c_e=\frac{\sqrt e}{2Y}$.* *Proof.* In (i) $q-p$ is at least a bin next to a bin of length at most $Y$, so it is at least $c_e\sqrt\delta$ by Lemma 1, and $\sqrt\delta$ can be absorbed. In (ii) the same holds for $p-i$, and $|W(i)-W(p)|\le Y(p-i)$. The range $|t-p|\le2w$ in (5.4) contains $|t-i|\le w$. $i\ge w$ holds after a decrease of $w$, by the outer bin or by the length of the run. $\square$

**(5.6) The ends.** Let $[p,j]$ be a bin with $p\le d$, length at least $\rho$ and slope $|s|\le Y$. ($p=0$ is allowed.) Let the steps in $[0,1]$ be small. By (5.1) the coarse points $t$ at distance between $d$ and $\frac\rho2$ from $p$ have distance at least $\frac{\rho d}6$ from the chord, if $32\sqrt{e\delta}\le\rho d$. So they are all on one side of it. The same holds at the end $\ell$.

## 6. Counts

All counts are expected numbers per unit length. $K$ depends on $e$, $\rho$, $Y$ and on the thresholds named, not on $\delta$, $\ell$, $S$. Only coarse points are used for the conditions, so $S$ does not matter. The coarse points form a walk with steps of variance $2$. If a knot is odd, one fine step comes first. It adds $|g|$ to a start height and changes only constants.

**(6.1) Good knots.** Let $A$ be a set of fine points that does not depend on $W$. The expected number of good knots in $A$ is at most $K_{\rho,\sigma}\,\delta\,|A|$. *Proof.* (5.3) with $p=q$, and (4.3) on both sides: $\mathbb P\le K\frac\delta{\rho'}$ for each point. The factor $1+g_{p-1}^4$ may be included. The same bound holds if the condition is only asked up to $a\sqrt\delta$, with $K$ times $(1+a)^2$ and points replaced by blocks of $a^2$ points.

**Lemma 8.** (a) **(Few short bins.)** *For all $e,\varepsilon$ there are $\rho,\delta_0>0$ such that for all $\delta\le\delta_0$, even $M$ with $\delta M\ge1$ and all $S$ the total length of the bins of $P(S)$ shorter than $\rho$ has mean at most $\varepsilon\,\delta M$.*

(b) **(Twins are rare.)** *For all $K,w,c,\varepsilon>0$ there are $d,\delta_0>0$ such that for all $\delta\le\delta_0$ and every unit interval $I$ the probability that there are twins $i<j$ with constants $K,w$, with $i\in I$ and $c\sqrt\delta\le j-i\le d$, is at most $\varepsilon$.* The proof gives $\frac{K'}{cw}\sqrt d$ for this probability. No chain occurs in the statement.

(c) **(Clusters with two knots are rare.)** *For all $e,\rho\in(0,1]$, $\varepsilon>0$ there are $d,\delta_0>0$ such that for all $\delta\le\delta_0$, even $M$ with $\delta M\ge1$ and all $S$ the number of isolated clusters of $P(S)$ at threshold $\rho$ with at least two knots and size at most $d$ has mean at most $\varepsilon\,\delta M$.* There is no condition on the net kink or on the slopes. For clusters with at least two knots this is stronger than Lemma 9. It is proved after Lemma 9.

*Proof of (a).* *One increment.* Let $Y',\varepsilon'$ be given. There are $A=A(Y',\varepsilon')\ge4$ and $h_0$ such that for $\delta\le\rho'\le\frac hA$, $h\le h_0$ and every interval $[x,x+h]$ the following has probability at most $\varepsilon'$: there are points $\mu$ in the first and $\nu$ in the last piece of length $\rho'$ of the interval with $|W(\nu)-W(\mu)|\le Y'h$. For then $|W(x+h)-W(x)|\le Y'h+2\eta\sqrt h$, or $W$ moves by more than $\eta\sqrt h$ in one of the two pieces. The probability is at most $Y'\sqrt h+2\eta+8e^{-\eta^2A/2}$. Take $\eta$ small, then $A$ large, then $h_0$ small. $A$ does not depend on $h$.

*Covered intervals.* Cut $[0,\ell]$ into intervals of length $h$. The rest at the end is shorter than $h\le h\ell$. Suppose that all bins that meet the inside of $[x,x+h]$ are shorter than $\rho'$. Let $\mu$ be the first and $\nu$ the last knot in it. If all slopes between them are at most $Y'$, then $|W(\nu)-W(\mu)|\le Y'h$, and this is the rare event. If one slope is above $Y'\ge6h$, all are above $\frac{Y'}2$, since by Lemma 1 they differ by at most $3h$. Then the bins there cost at least $\frac{Y'^2}4(h-2\rho')\ge\frac{Y'^2h}8$, since $A\ge4$. The total length of such intervals is at most $\frac8{Y'^2}F_*$, in the mean at most $\frac{32}{Y'^2}\ell$.

*Other intervals.* Let the interval meet the inside of a bin shorter than $\rho'$ and of a bin that is not shorter. Then it contains an end of a bin of length at least $\rho'$. A bin has two ends, and a point is in at most two closed intervals. So there are at most $4$ such intervals for each bin of length at least $\rho'$.

*Scales.* Put $h_1\le h_0$, $\rho_k=\frac{h_k}{2A}$, $h_{k+1}\le\varepsilon'\rho_k$, for $k=1,\dots,N$. At the scale $k$ the intervals have $H_k=\lfloor\frac{h_k}\delta\rfloor$ cells. For $\delta\le\rho_N$ their length is in $[\frac{h_k}2,h_k]$, so it is at least $A\rho_k$. For $k\ge2$ let $x_k$ be the total length of the bins with lengths in $[\rho_k,\rho_{k-1})$. The number of bins of length at least $\rho_{k-1}$ is at most $\frac\ell{\rho_{k-1}}$, and that of the bins counted in $x_k$ is at most $\frac{x_k}{\rho_k}$. So the bins shorter than $\rho_k$ have length at most
$$\text{(rare intervals)}+\frac8{Y'^2}F_*+h_k\ell+4h_k\frac\ell{\rho_{k-1}}+4\frac{h_k}{\rho_k}x_k,\qquad\frac{h_k}{\rho_k}=2A .$$
The mean is at most $(\varepsilon'+\frac{32}{Y'^2}+5\varepsilon')\ell+8A\,\mathbb Ex_k$ for $k\ge2$. Since $\sum_kx_k\le\ell$, some $k\in[2,N]$ has $\mathbb Ex_k\le\frac\ell{N-1}$. The length of the bins shorter than $\rho_N$ is not larger. So $\rho=\rho_N$ works with $Y'$ large, $\varepsilon'$ small, then $A$, then $N-1\ge\frac A{\varepsilon'}$, then $\delta_0\le\rho_N$. The index $k$ may depend on $\delta,M,S$. $\rho_N$ does not. $\square$

*Proof of (b).* We may assume $c\le1$, $K\ge1$ and $w\le K^{-2}$, since twins with $w$ are twins with every smaller $w$. For $-W$ the probability is the same. Let $D=2^{-k}$ run over the dyadic numbers in $[\frac c2\sqrt\delta,d]$ and consider $D\le j-i\le2D$. Take cells of $m=2\lceil\frac{D^2}{c^2\delta}\rceil$ steps, beginning at coarse points. Their length $\Delta=m\delta$ satisfies $\frac{2D^2}{c^2}\le\Delta\le\frac{10D^2}{c^2}$, because $\frac{D^2}{c^2\delta}\ge\frac14$. This works for all $D$ down to $\sqrt\delta$, where $m$ is a constant. So $\delta$ does not occur in the rest of the proof. Let $i$ be in the $k$th cell and $j$ in the $k'$th cell. For $d\le\frac{c^2}{100}$ we have $J'=k'-k-1\ge\frac D{2\Delta}\ge4$, and there are at most $\frac{3D}\Delta$ values of $k'$ for given $k$. Let $R$ be the sum of the oscillations of $W$ in the two cells, divided by $\sqrt\Delta$. $\frac{KD}{\sqrt\Delta}\le Kc$, so the twin condition at the cell ends gives, with $y=K''(1+R)$ and in units of $\sqrt\Delta$:

1. *Left.* The walk of the cell ends to the left of cell $k$ stays below a line with start $y$ and slope $\mu=K\sqrt\Delta$, for $J=\lfloor\frac w\Delta\rfloor-3$ steps. $\mu\sqrt J\le K\sqrt w\le1$. By (4.3) the probability is at most $K\frac{1+y}{\sqrt J}$.
2. *Right.* The same to the right of cell $k'$, for a number $J''\ge\frac J2$ of steps, since $j-i\le2d\le\frac w4$.
3. *Middle.* The walk from the end of cell $k$ to the beginning of cell $k'$ stays below $y$ and ends in $[-y,y]$, with $J'$ steps. The barrier needs no slope, since $|t-i|\le2D+\Delta$. By (4.3') for the at most $2y+2$ unit intervals the probability is at most $K\frac{(1+y)^3}{J'^{3/2}}$.

The three walks and the two cells use disjoint steps, so they are independent. The oscillations have Gaussian tails, so $\mathbb E(1+R)^5\le K$. For one pair of cells the probability is at most $K\frac\Delta w\bigl(\frac\Delta D\bigr)^{3/2}$. There are at most $\frac2\Delta\cdot\frac{3D}\Delta$ pairs. The sum is
$$\frac Kw\Bigl(\frac\Delta D\Bigr)^{1/2}\le\frac K{cw}\sqrt D .$$
The sum over the dyadic $D\le d$ is at most $\frac K{cw}\sqrt d$, where $K$ depends on the $K$ of the twins only. $\square$

*Test.* For $K=0.3$, $w=\frac14$, $D\le j-i\le2D$, and $\delta=2^{-8},2^{-10},2^{-12}$ a simulation of $1500$, $1000$ and $300$ paths gave probabilities between $0.9\sqrt D$ and $1.8\sqrt D$ for all dyadic $D$ from $\frac14$ down to about $\frac12\sqrt\delta$.

**Lemma 9 (flat isolated clusters are rare).** *For all $e,\rho\in(0,1]$ and $\varepsilon>0$ there are $d_0,\sigma,\delta_0>0$ such that for every real $\delta\in(0,\delta_0]$, every even $M$ with $\delta M\ge1$ and every set $S$ of forbidden odd points in $(0,M)$*
$$\mathbb E\,\#\{\text{isolated clusters }C\text{ of }P(S)\text{ at threshold }\rho:\ \text{size}\le d_0,\ |\kappa_C|\le\sigma\}\le\varepsilon\,\delta M .$$

The number is monotone in $d_0$ and $\sigma$. So the statement holds for all smaller $d_0,\sigma$ with the same $\delta_0$. There is no bound for the slopes in it. A first moment bound gives only $K_\rho$ here. This is the point where all simple counts stop. The proof is section 7. The lemma is in Lean.

*Proof of Lemma 8(c).* Take $\sigma,d_0$ from Lemma 9 for $\rho$ and $\frac\varepsilon4$. Take $Y'$ so large that $2\cdot\frac{4}{\min(\rho Y'^2,\,Y'^3/12)}\le\frac\varepsilon4$. This bounds the mean number of the clusters with an outer bin that is longer than $Y'$ or has a slope above $Y'$, by (2.2): such a bin costs at least $\min(\rho Y'^2,\frac{Y'^3}{12})$ and is next to at most two clusters. The other clusters with $|\kappa_C|>\sigma$ and size at most $d$ are twins by (5.5)(i) with $\tau=\sigma$ and $Y=Y'$, if the first knot is calm. The first knots of two clusters have distance at least $\rho$. So a unit interval contains at most $\frac2\rho$ of them, and there are at most $2\ell$ unit intervals. The mean number is at most $\frac{4\ell}\rho$ times the sum of the probability in (b) and of the probability of a point that is not calm. Choose $d$ by (b), at most $d_0$ and at most the $d_1$ of (5.3), then $\delta_0$. $\square$

**Corollary 10 (kinks with a short bin).** *For all $e\in(0,1]$ and $\varepsilon>0$ there are $\rho_0,\delta_0>0$ such that for every real $\delta\in(0,\delta_0]$, every even $M$ with $\delta M\ge1$ and every set $S$ of forbidden odd points*
$$\mathbb E\sum_{p\in P(S)}|\kappa_p|\,1\{p\text{ has a bin shorter than }\rho_0\}\le\varepsilon\,\delta M .$$

The sum is over the interior knots. It is monotone in $\rho_0$. So with $\mathcal M(\rho_0)$ for $\frac1\ell$ times the left side, $\mathcal M(\rho_0)\le\omega(\rho_0)+o(1)$ as $\delta\to0$, with $\omega(\rho_0)\to0$ as $\rho_0\to0$, uniformly in $M$ and $S$, for fixed $e$.

*Proof.* Let $\ell=\delta M$. The constants are chosen in this order, each one depending only on $e,\varepsilon$ and on those before it:

1. $Y\ge1$, large.
2. $\rho_1\le1$, the $\rho$ of Lemma 8(a) for a small $\varepsilon_1$.
3. $\tau\le1$, small against $\rho_1$.
4. $\rho_2\le\rho_1$ from (5.4), for $e,Y,\tau,\rho_1$.
5. $d_1$, at most the $d$ of Lemma 8(c) for $\rho=\rho_2$ and a small $\varepsilon_2$, and at most the $d$ in (iv) below.
6. $K,w,s_0$ from (5.4) for this $d_1$.
7. $\rho_0\le\min(\rho_2,w)$, the $d$ of Lemma 8(b) for these $K,w$, for $c=c_e$ and a small $\eta$.
8. $\delta_0$, small against all of them.

Let $p$ be a knot with left bin $n$ and right bin $n'$, one of them shorter than $\rho_0$.

(i) *A slope or $\lambda_p$ above $Y$.* These knots give at most $\frac{1400}{Y^2}F_*$ on every path. If $\lambda_p>\frac Y3$, then $|\kappa_p|\le\frac32\lambda_p\le\frac{27}{2Y^2}\lambda_p^3\le\frac{54}{Y^2}(n^3+n'^3)$. If $\lambda_p\le\frac Y3$, then $|\kappa_p|\le\frac Y2$, so both slopes are at least $\frac Y2$, and $|\kappa_p|\le\frac32\lambda_p\le\frac6{Y^2}(ns^2+n's'^2)$. Every bin occurs at most twice, and $\sum\frac{n^3}{12}+\sum ns^2\le F_*$. The mean is at most $\frac{5600}{Y^2}\ell$ by (2.2). In the other cases $\lambda_p,|s|,|s'|\le Y$, so $|\kappa_p|\le2Y$.

(ii) *Both bins shorter than $\rho_1$.* $|\kappa_p|\le\frac32\lambda_p$, so the sum is at most $3$ times the length of the bins shorter than $\rho_1$. The mean is at most $3\varepsilon_1\ell$.

(iii) *One bin at least $\rho_1$ and $|\kappa_p|<\tau$.* There are at most $\frac{2\ell}{\rho_1}$ such knots. They give at most $\frac{2\tau}{\rho_1}\ell$.

From here on let $|\kappa_p|\ge\tau$, $n<\rho_0$ and $n'\ge\rho_1$. The case $n'<\rho_0$, $n\ge\rho_1$ is the mirror image. Let $a$ be the beginning of the run of $p$ at threshold $\rho_2$: the bins between $a$ and $p$ are shorter than $\rho_2$, and either $a=0$ or the bin on the left of $a$ is at least $\rho_2$. Since $n<\rho_2$, $a<p$.

(iv) *$p-a\le d_1$ and $a=0$.* There is at most one such $p$, since the run of the next one would have to contain a bin of length at least $\rho_1$. It contributes at most $2Y$. By (5.6) and (4.3) its probability is at most $\varepsilon_3$ for $d_1\le d(\varepsilon_3,e,Y,\rho_1)$: the coarse points at distance between $2d_1$ and $\frac{\rho_1}2$ from $0$ are on one side of a line with a slope of at most $Y$ through a point of the path in $[0,d_1]$. For the probability take cells of length about $2d_1$. The walk of the cell ends stays on one side of a line whose start is the oscillation in the first cell, for $J=\frac{w'}{2d_1}-1$ steps with $w'=\min(\frac{\rho_1}4,Y^{-2})$. This gives $K\sqrt{d_1/w'}$. So the contribution is at most $2Y\varepsilon_3\le2Y\varepsilon_3\,\ell$. This case is missing in the first version of this note. There it said that a run of size at most $d_1$ is isolated.

(v) *$p-a\le d_1$ and $a\ne0$.* Then $a$ and $p$ are the first and the last knot of an isolated cluster at threshold $\rho_2$ with at least two knots and size at most $d_1$. $p$ is determined by the cluster. By Lemma 8(c) these $p$ contribute at most $2Y\varepsilon_2\ell$ in the mean.

(vi) *$p-a>d_1$.* If $p$ is calm, then (5.4) and (5.5)(ii) say that $p-n$ and $p$ are twins at a distance in $[c_e\sqrt\delta,\rho_0]$. Two such knots $p$ have distance at least $\rho_1$, and so have their left neighbours. So a unit interval contains at most $\frac2{\rho_1}$ of them. There are at most $2\ell$ unit intervals. So these $p$ contribute at most $2Y\cdot\frac2{\rho_1}\cdot2\ell\cdot2\eta$ in the mean, where one $\eta$ is for the twins and one for the points that are not calm.

The sum, with the mirror images, is
$$\frac{\mathbb E\sum}{\ell}\le\frac{5600}{Y^2}+3\varepsilon_1+\frac{2\tau}{\rho_1}+4Y\varepsilon_3+4Y\varepsilon_2+\frac{32Y\eta}{\rho_1}.$$
Choose $Y$ for the first term, then $\varepsilon_1$, then $\tau$, then $\varepsilon_2,\varepsilon_3$, and $\eta$ after $\rho_1$. $\varepsilon_2,\varepsilon_3,\eta$ depend on $Y,\rho_1$ and $\varepsilon$ only. $\square$

*Forbidden points.* All statements on single paths, (5.1) to (5.6) and (i) to (iii), hold for every site cost. So they hold for the site cost $1+F_*([0,\ell])$ on $S$, which depends on the path. The events in Lemma 8(b), in (iv) and for calm points do not mention the site cost or $S$. Only Lemma 9 needs the passage from a fixed site cost to $S$, and this is done there.

*Ties.* The chain is fixed by `prev`. Only its optimality is used, for every optimal chain alike.

*The rate, and $\rho_0$ against $\sqrt\delta$.* The probability in Lemma 8(b) is at most $\frac{K}{cw}\sqrt{\rho_0}$ for every $\delta$, also if $\rho_0$ is only a few $\sqrt\delta$. No step uses that $\rho_0$ is large against $\sqrt\delta$. If $\rho_0<c_e\sqrt\delta$, there are no knots in (vi). $\delta_0$ is chosen after $\rho_0$, but it is needed only for the calm points, for (5.1) at the ends, for $\delta_0\le\rho_N$ in (a), and for $\sqrt\delta$ small against the gaps in (5.3) and (5.4). None of these depends on $\rho_0$. So $\delta_0$ could be chosen before $\rho_0$.

*Comparison with the simulation.* For $e=0$ and $r=4096$, half of $\sum|\kappa_p|$ ($0.099$ of $0.199$) is at knots with a bin shorter than $8\sqrt\delta=0.088$. Here $\sqrt{\rho_0}=0.30$. With a constant of order one this agrees with the bound. For $r=65536$, $\mathcal M(\rho_0)$ is $0.120,0.098,0.080,0.066$ for $\rho_0=\frac14,\frac18,\frac1{16},\frac1{32}$. This is a factor of about $1.2$ for each halving, less than the $\sqrt2$ of (vi). This is no contradiction. The final $\omega$ has no such rate, because $\tau,\rho_1,\rho_2$ and $d_1$ must tend to $0$ as well, and $d_1$ comes from Lemma 9 with a very bad dependence. The proof gives no explicit $\omega$. At fixed $\rho_0$ the simulated value still rises with $r$. The proof allows this, because it bounds $\mathcal M(\rho_0)$ from above for all small $\delta$, and a coarser mesh does not show the short bins. The simulation has $e=0$, where $c_e=0$ and the proof says nothing. For $e=0.2$ and $r=16384$ the values are $0.085,0.047,0.012,0.004$. So the data are consistent with Corollary 10, but at these $r$ they do not confirm it.

## 7. Proof of Lemma 9

*Order of the choices.* $e,\rho\in(0,1]$ and $\varepsilon>0$ are given. Choose $\Lambda$ and $Y$; then $a$ in (7.7); $b$ in (7.6); $h_0$ and $B$; $m$ in (7.5); then $\sigma$ and $d_0$; at last $\delta_0$. Each choice depends only on the ones before. "For small $\delta$" means $\delta\le\delta_0$, where $\delta_0$ may depend on all other constants, but not on $M$, $S$ or $J$.

*Intervals.* Let $w$ be the least multiple of $4\delta$ with $w\ge\frac\rho{24}$, and $w'$ the least multiple of $2\delta$ with $w'\ge\frac\rho8$. Let $J_0=[x,x+w]$ with $x\in\frac w2\mathbb Z$ and $J=[x-w,x+2w]$. Let $T$ be the two intervals of length $w'$ next to $J$, and $T_+$ be $T$ with two more points at the right end of each part. Only those $J_0$ are used for which $T_+$ and $J$ lie in $[0,\ell]$. An isolated cluster of size at most $d_0\le\frac\rho{48}$ lies in one of these $J_0$, because it has distance at least $\rho$ from the ends, and $2w+w'+2\delta<\rho$. Since $w<\rho$, there is at most one isolated cluster in $J_0$. There are at most $\frac{49}\rho\ell$ of these intervals.

Let $\psi=1$ on $J$, $\psi=0$ outside $J\cup T$, and linear on both parts of $T$. So $|\psi'|\le\frac8\rho$ and $\int\psi'^2=\frac2{w'}\le\frac{16}\rho$. For $\theta\in[-1,2]$ let $W^\theta=W+\theta\psi$ and let $v(\theta)$ be the least $F_*$ for $W^\theta$ over allowed chains, with the flags $\chi$ of $W^\theta$.

*The exceptional event* $\mathcal X=\mathcal X(J)$ is the union of: $\mathcal L_\Lambda(n)$ of Lemma 2a for the unit intervals $[n,n+1]$ that meet $J\cup T_+$; a step of $W$ above $\delta^{1/4}$ at distance at most $\rho$ from $J$; an oscillation of $W$ over $J$ above $\delta^{-1/8}$. So
$$\mathbb P(\mathcal X)\le Ke^{-c\Lambda^3}+\frac K\delta e^{-c\delta^{-1/2}}+Ke^{-c\delta^{-1/4}} .$$
Outside $\mathcal X$ the following holds for all $\theta\in[-1,2]$ at once, since $|W^\theta-W|\le2$: the bins of an optimal chain for $W^\theta$ that meet $J\cup T_+$ are shorter than $\Lambda$, and the steps of $W^\theta$ near $J$ are at most $2\delta^{1/4}$.

*The set $\Gamma$.* On $\mathcal X$ let $\Gamma=\emptyset$. Outside $\mathcal X$ let $\Gamma$ be the set of $\theta\in[0,1]$ for which the chosen optimal chain of $F_*$ for $W^\theta$ has in $J_0$ a cluster as in Lemma 9 with both outer slopes at most $Y$. By the rule for ties this is measurable in $(\theta,W)$, and so are the subsets of $\Gamma$ below.

*It is enough that $\mathbb E|\Gamma|$ is small.* The law of $W$ has a density $q_\theta$ with respect to the law of $W^\theta$, with $\mathbb Eq_\theta(W^\theta)^2\le e^{16/\rho}$ for $\theta\in[0,1]$ (`dens_second`). Let $\Gamma_*$ be $\Gamma$ without the condition on $\mathcal X$. Whether $\theta\in\Gamma_*$ depends only on $W^\theta$. So $\mathbb P(0\in\Gamma_*)\le e^{8/\rho}\sqrt{\mathbb P(\theta\in\Gamma_*)}$. Integrate over $\theta$. With $|\Gamma_*|\le|\Gamma|+1_{\mathcal X}$
$$\mathbb P(0\in\Gamma_*)\le e^{8/\rho}\sqrt{\mathbb E|\Gamma|+\mathbb P(\mathcal X)} .$$
The clusters with an outer slope above $Y$ have number at most $\frac8{\rho Y^2}\ell$, by (2.2). So the number in Lemma 9 is at most
$$\Bigl(\frac8{\rho Y^2}+\frac{49}\rho e^{8/\rho}\max_J\sqrt{\mathbb E|\Gamma|+\mathbb P(\mathcal X)}\Bigr)\ell .\tag{7.0}$$

**(7.1)** *Outside $\mathcal X$ there is $v^\circ$ with $|v-v^\circ|\le\eta_\delta$ on $[-1,2]$ and $v^\circ-K_\rho\theta^2$ concave, where $\eta_\delta=K\sqrt{e\delta}\,\Lambda$ and $K_\rho=\frac{16}\rho$.* The flags depend on $\theta$ only at the points of $T_+$, since $\psi$ is constant elsewhere. Let $v^\circ$ be the minimum without the taxes of the knots in $T_+$. For a fixed chain the cost is then quadratic in $\theta$ with second derivative $2\sum\frac{(\Delta\psi)^2}L\le2\int\psi'^2\le\frac{32}\rho$, and a minimum of finitely many functions $f$ with $f-K_\rho\theta^2$ concave has the same property. Clearly $v^\circ\le v$. Lemma 2a holds for the optimal chain for $v^\circ$ too. So the bins of this chain at $T_+$ have total length at most $K\Lambda$, and its taxes there are at most $\eta_\delta$. $\Lambda$ is fixed before $\delta$, so $\eta_\delta\to0$ as $\delta\to0$. The range $[-1,2]$ is used in (7.4), where $\theta\pm2h$ may leave $[0,1]$.

**(7.2)** *If $\theta\in\Gamma$, then $v(\theta\pm h)\le v(\theta)+2\sigma h+\frac2\rho h^2$ for $h>0$.* Use the same chain. Both outer bins reach over $T_+$, since they are at least $\rho$ long, and there is no knot in $T_+$. The cluster is in $J_0$, where $\psi'=0$, so no flag of the chain changes. Only the two outer bins change. The linear term is $\pm2\kappa_Ch$.

By (5.1) the path minus the chord has a sign on each side of the cluster at distances in $[d_0,\frac\rho2]$, for small $\delta$. Let $\Gamma^-$ be the part of $\Gamma$ with both signs negative, $\Gamma^+$ that with both signs positive, and $\Gamma'$ the rest.

**(7.3)** *Both signs negative.* Let $h\le h_0(b,\rho)$ and $d_0\le cb\rho^2h^2$. Call the cluster *regular at scale $h$* if on both sides the path first reaches the depth $h$ under the chord at a distance in $[bh^2,\frac{h^2}b]$. In this case
$$v(\theta+h)\le v(\theta)-c\rho^2bh^2 .$$
*Proof.* Let $h_0^2\le c\,b\rho$, so that $\frac{h^2}b\le\frac\rho{48}$ and all points below are in $J$, where $W^{\theta+h}=W^\theta+h$. Let $x_-,x_+$ be the distances of the first coarse points at or after the first passage of the depth $h$. There $W^{\theta+h}$ is at the old chord, up to two steps and the change of the chord, so up to $5\delta^{1/4}$. Use these two points in place of the cluster. First suppose that $W^{\theta+h}$ is at the chord exactly. In the outer bins the slopes stay. The middle bin has the length $x_-+d+x_+$ and the rise $sx_-+\Delta+s'x_+$, where $\Delta$ is the rise over the old cluster. By convexity its square term is at most $s^2x_-+s'^2x_++\frac{\Delta^2}d$. The outer bins lose $s^2x_-+s'^2x_+$, and the bins of the old cluster cost at least $\frac{\Delta^2}d$ in squares, again by convexity. So the squares do not rise. (For $d=0$ there is no term $\Delta$.) No bound for the slopes inside the cluster is needed. The cubes of the outer bins fall by at least $\frac{\rho^2}{16}(x_-+x_+)$, and the new cube is at most $\frac{(x_-+x_++d)^3}{12}$, which is less than half of this for $h_0$ small. So the cost falls by at least $\frac{\rho^2}{16}bh^2$. *The two steps.* The three new bins have length at least $bh^2$, slopes at most $Y$ in the outer ones and rise at most $K_Y+\delta^{-1/8}$ in the middle one. So the error $5\delta^{1/4}$ of the heights changes the squares by at most $K_{Y,b,h}\delta^{1/4}(1+\delta^{-1/8})$. The new penalty and taxes are at most $K_{b,h}\Lambda\sqrt\delta$. Both tend to $0$ with $\delta$. $\square$

For $\Gamma^+$ the same holds with $\theta-h$ in place of $\theta+h$.

**(7.4)** *A gap.* If $\theta\in\Gamma^-$ is regular at $h$, and $\sigma\le cb\rho^2h$, then some interval $I\subset[\theta,\theta+2h]$ of length $c_1h$ does not meet $\Gamma$, with $c_1=c_1(\rho,b)$, for $\delta$ small depending on $h$. For $\Gamma^+$ the gap is in $[\theta-2h,\theta]$. *Proof.* Let $c_2=c\rho^2b$. By (7.3) and (7.1) $v^\circ(\theta+h)-v^\circ(\theta)\le-c_2h^2+2\eta_\delta\le-\frac{c_2}2h^2$. So $(v^\circ)'\le-\frac{c_2}2h$ at some point $t\in[\theta,\theta+h]$, and by (7.1) $(v^\circ)'\le-\frac{c_2}4h$ on $[t,t+2c_1h]$, with $c_1\le\frac{c_2}{16K_\rho}$, since the derivative of $v^\circ$ rises at most by $2K_\rho\cdot2c_1h$. Let $\theta'$ be in the right half $I$ of this interval, and $h'=\min(c_1,\frac{\rho c_2}{32})h$. Then $v^\circ(\theta'-h')-v^\circ(\theta')\ge\frac{c_2}4hh'$. If $\theta'\in\Gamma$, then (7.2) gives at most $2\sigma h'+\frac2\rho h'^2+2\eta_\delta\le\frac{c_2}{8}hh'+2\eta_\delta$ for $\sigma\le\frac{c_2h}{32}$. This is a contradiction for small $\eta_\delta$.

**(7.5)** *Gaps at many scales give small measure.* Let $h_j=h_0B^{-j}$, $1\le j\le m$, with a large integer $B=B(c_1)$, $B\equiv1$ mod $3$. Suppose every point of $\Gamma''\subset\Gamma^-$ has a gap as in (7.4) at $\frac m2$ of the scales. Then $|\Gamma''|\le K(1-c_1')^{m/4}$. *Proof.* Take the grid with cells of length $12h_j$, and the same grid shifted by $4h_j$. Each family is nested: for the shifted grids this needs $4B\equiv4$ mod $12$. The interval $[\theta,\theta+2h_j]$ leaves the cell of $\theta$ only if $\theta$ is in the last sixth of the cell. This does not happen for both grids. So for one of the two families the gap of $\theta$ lies in the cell of $\theta$ at $\frac m4$ of the scales. Let $\theta$ be uniform on the union of the first cells that meet $[0,1]$. This union has length at most $1+24h_1\le K$. So all cells of the later levels are complete, and each has its share of the cell before it as conditional probability. Look at the cells $C_1\supset C_2\supset\dots$ of $\theta$ one after the other. Whether $C_j$ contains a gap depends only on $C_j$. If it does, the gap contains a cell of the next level inside its middle part, as $B\ge\frac{36}{c_1}$, and $C_{j+1}$ is a cell inside the gap with conditional probability at least $c_1'=\frac{c_1}{36}$. Points of $\Gamma''$ never fall in a gap. $\square$

**(7.6)** *Most clusters are regular at most scales.* Let $\Gamma^-_{\rm irr}$ be the set of the $\theta\in\Gamma^-$ that are irregular at more than $\frac m2$ of the scales. Then $\mathbb E|\Gamma^-_{\rm irr}|\le K_{\rho,Y}e^{-c/b}+\omega_{b,m,h_0}(d_0)$, with $K_{\rho,Y}$ independent of $m$ and $b$, and $\omega(d_0)\to0$ as $d_0\to0$.

*Proof.* Fix $\theta$. Let $\bar d$ be the least multiple of $2\delta$ that is at least $d_0$, so $\bar d\le2d_0$. Cut $J_0$ into cells of length $\bar d$. Let $q$ be the cell of the first knot of the cluster, and $o_q$ the oscillation of $W$ over $q$ and three cells on each side. Let $\varepsilon=o_q+K_Yd_0$. The cluster lies in $q$ and the next cell. So on the right of these cells the path satisfies $W\le W(q)+\varepsilon+Yu$ at distances $u\le\rho'=\min(\frac\rho{48},Y^{-2})$, and the same on the left. All these points are in $J$, for $d_0\le c\rho$, where $W^\theta-W$ is constant. So there is no drift from $\psi$. (With $\frac\rho2$ in place of $\frac\rho{48}$ the drift $\frac8\rho$ outside $J$ would be too large for (4.3).) The two outer parts of the path and $o_q$ are independent. I bound the probability of irregularity on the right side at the scale $h$, given $\varepsilon\le\frac h{16}$. In addition assume $h_0^2\le cb\rho'$ and $h_0\le c\frac bY$, so that $Yu\le\frac h{16}$ for all $u\le\frac{2h^2}b$. The depth under the chord and the depth under $W(q)$ differ by at most $\frac h8$ up to this distance. Let $\mathcal O$ be the event to stay under the barrier up to $\rho'$.

* *The start.* The probability to reach the depth $\frac h4$ before crossing the barrier is at most $\frac{K(\varepsilon+\sqrt\delta)}h$. Indeed, from the depth $\frac h4$ the path stays under the barrier for a further time $h^2$ with a probability at least $c$. By (4.3) the product is at most $\frac{K(\varepsilon+\sqrt\delta)}h$.
* *Too early.* The path reaches the depth $\frac34h$ before the time $bh^2$. After it has reached $\frac h4$, it must fall by $\frac h2$ within the time $bh^2$. This has probability at most $Ke^{-c/b}$, by the strong Markov property. From the depth $\frac34h$ plus an overshoot it stays under the barrier up to $\rho'$ with probability at most $\frac{Kh}{\sqrt{\rho'}}$ in the mean. The product is $\frac{K(\varepsilon+\sqrt\delta)}{\sqrt{\rho'}}e^{-c/b}$.
* *Too late.* The path stays between the barrier and the depth $2h$ up to the time $\frac{h^2}b$. The first part of length $h^2$ has probability at most $\frac{K(\varepsilon+\sqrt\delta)}h$ by (4.3). In each of the next $\lfloor\frac1b\rfloor-2$ pieces of length $h^2$ the path leaves the strip with probability at least $c$. After this it is at a depth at most $2h$ and stays under the barrier with probability at most $\frac{Kh}{\sqrt{\rho'}}$. The product is as before.

So
$$\mathbb P(q\text{ has a cluster of }\Gamma^-,\text{ irregular on the right at }h)\le\mathbb E\Bigl[\frac{K(\varepsilon+\sqrt\delta)}{\sqrt{\rho'}}e^{-c/b}\cdot\frac{K(\varepsilon+\sqrt\delta)}{\sqrt{\rho'}}\Bigr]+\mathbb P\bigl(\varepsilon>\tfrac h{16}\bigr)\le\frac{Kd_0}{\rho'}e^{-c/b}+Ke^{-ch^2/d_0}.$$
There are at most $\frac\rho{d_0}$ cells. Sum over the cells: $K_{\rho,Y}e^{-c/b}+\frac K{d_0}e^{-ch^2/d_0}$ at each scale. The expected number of irregular scales is at most $m$ times this, and Markov's inequality with $\frac m2$ removes the factor $m$. $\square$

**(7.7)** *Opposite signs.* $\mathbb E|\Gamma'|\le K_{\rho,Y}\Bigl(e^{-ca^2}(1+a)^2+\dfrac{(1+a)^3}{\log(\rho'/d_0)}\Bigr)$ for all $a\ge1$ with $\rho'\ge Kd_0$.

*Proof.* Let the path be above the chord on the right and below it on the left. The other case is $-W$. Take cells of length $\bar d$ as in (7.6), let $S_k$ be $W^\theta/\sqrt{\bar d}$ at the beginning of the cell $k$, plus $Y\sqrt{\bar d}k$. In $J$ the function $W^\theta-W$ is constant. So $S$ is a walk with standard normal steps and drift $\mu=Y\sqrt{\bar d}$. Let $n_*=\lfloor\frac{\rho'}{\bar d}\rfloor$ with $\rho'=\frac1{100}\min(\rho,Y^{-2})$, so that all steps used below are in $J$ and $\mu\sqrt{2n_*}\le1$. If the first knot is in the cell $k$ and the oscillation over the cells $k-3,\dots,k+3$ is at most $a\sqrt{\bar d}$ (with $a$ in place of $Ka$), then $A_k$ holds:
$$L_k:\ S_{k-i}\le S_k+a\ (1\le i\le n_*),\qquad R_k:\ S_{k+i}\ge S_k-a\ (1\le i\le n_*).$$
*Large oscillation.* The oscillation is independent of the steps farther away. So the expected number of cells with a cluster and an oscillation above $a$ is at most $\frac\rho{d_0}\cdot\frac{K(1+a)^2}{n_*}e^{-ca^2}$ by (4.3) on both sides.

*The union.* $J_0$ has at most $K_{\rho,Y}$ blocks of $\frac{n_*}4$ cells.

**Claim.** *There is an absolute $K$ with the following property. Let $S$ be a two-sided walk with standard normal steps and drift $\mu$, let $n_*\ge2$, $|\mu|\sqrt{2n_*}\le1$ and $a\ge1$. Then*
$$\mathbb P\Bigl(\bigcup_{0\le k<n_*/4}A_k\Bigr)\le\frac{K(1+a)^3}{\log n_*} .$$
So $n_*$ steps before the block and $n_*$ steps after each of its points are used. (4.3) and (7.8) are used with at most $n_*$ steps each, with this drift.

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

*Proof of (7.8)*, for $|\mu|\sqrt{n_*}\le1$. A drift with $|\mu|\sqrt j\le1$ changes the probability of an event with $|S'_j|\le K\sqrt j$ only by constant factors. So let $\mu=0$. Let $H=\epsilon\sqrt j$. From $0$ the walk makes a step in $[1,2]$ and then reaches $H$ before it is below $0$ with probability at least $\frac cH$, by optional stopping. It stays in $(0,H)$ for $j$ steps with probability at most $\frac KHe^{-c/\epsilon^2}$, by (4.3) for the first $H^2$ steps and a constant factor less than $1$ for each further $H^2$ steps. So for small $\epsilon$ it reaches $H$ before the time $j$ and before it is below $0$, with probability at least $\frac c{\sqrt j}$. From there it does the following with a constant probability: it stays above $\frac H2$, ends at the time $j$ in $[2\sqrt j,3\sqrt j]$, and does not exceed its end by more than $\sqrt j$. This proves the second bound. For the first one let the first half of $[0,i]$ be of this kind, and the second half, seen backwards from $i$, too. Then on the first half $S'\ge0$ and $S'\le S'_{i/2}+\sqrt{i/2}\le S'_i$, and on the second half $S'\le S'_i$ and $S'\ge S'_{i/2}-\sqrt{i/2}\ge0$. The two halves are independent. $\square$

Simulation, $a=\frac12$, $1500$ paths each, $n_*=64,256,1024$: the inclusion in the scan holds for every path, and $\mathbb P(\bigcup A_k)\log n_*=0.26,0.24,0.24$.

*Conclusion.* Let $\varepsilon'$ be so small that $\frac{49}\rho e^{8/\rho}\sqrt{\varepsilon'}\le\frac\varepsilon2$. Choose $Y$ with $\frac8{\rho Y^2}\le\frac\varepsilon2$ and $\Lambda$ with $Ke^{-c\Lambda^3}\le\frac{\varepsilon'}8$. Choose $a$ with $K_{\rho,Y}e^{-ca^2}(1+a)^2\le\frac{\varepsilon'}{16}$ in (7.7), and $b$ with $K_{\rho,Y}e^{-c/b}\le\frac{\varepsilon'}{16}$ in (7.6). Then $h_0(b,\rho,Y)$, $c_1(\rho,b)$ and $B(c_1)$ are given. Choose $m$ with $K(1-c_1')^{m/4}\le\frac{\varepsilon'}{16}$. Then choose $\sigma\le cb\rho^2h_m$, and $d_0$ so small that $d_0\le cb\rho^2h_m^2$, $\omega_{b,m,h_0}(d_0)\le\frac{\varepsilon'}{16}$ and the second term in (7.7) is at most $\frac{\varepsilon'}{16}$. At last choose $\delta_0$, so that all terms that tend to $0$ with $\delta$ are small enough. Then
$$\mathbb E|\Gamma|+\mathbb P(\mathcal X)\le\mathbb E|\Gamma'|+\mathbb E|\Gamma^-_{\rm irr}|+\mathbb E|\Gamma^+_{\rm irr}|+2K(1-c_1')^{m/4}+\mathbb P(\mathcal X)\le\varepsilon',$$
for every $J$. By (7.0) the number in Lemma 9 is at most $\varepsilon\ell$. $\square$

*Remark.* This is Lemma 12 of limit-constants.md with a finite number of scales. Its step (3), a statement for all points of the path, is replaced by the count (7.6). The density point is replaced by (7.5).

## 8. Proof of Proposition 5

Let $H$ be a number of cells with $H\delta=r_1$. For a chain $\pi$ let $m_k(\pi)$ be the mean slope on the $k$th interval of length $r_1$, and $T(\pi)=\sum_k|m_{k+1}-m_k|$.

**Step 1.** $0\le\sum_p|\kappa_p|-T(\pi)\le2\sum_p|\kappa_p|1\{p\text{ has a bin shorter than }3r_1\}$. *Proof.* $T$ is at most the total variation of the slope. A knot whose bins are both at least $3r_1$ is the only knot in three intervals around it. It contributes $|\kappa_p|$ to $T$. So by Corollary 10 the means differ by at most $(2\omega(3r_1)+o(1))\ell$.

**Pins.** Lengths are real, $\gamma\le\frac1{64}$, $\delta$ is small against $\gamma$. A coarse point $c$ is *flat up to $\Lambda$* if $|W(x)-W(c)|\le\gamma$ for $|x-c|\le2$ and $|W(x)-W(c)|\le\frac{|x-c|^2}{32}$ for $2\le|x-c|\le\Lambda$. This is `FlatAt`.

**Lemma P (`pin_replace`).** Let $\pi$ be any partition of $[s,m]$, and let $G\delta\in[\frac\gamma2,\gamma]$ with $s+G\delta\le c\le m-G\delta$. Let $p\le c-G\delta$ be the largest knot of $\pi$ up to $c-G\delta$, and $q\ge c+G\delta$ the least knot from there on. Suppose that $c$ satisfies the flatness condition for all $x\in[p,q]$. Let $R_c\pi$ be the partition with the knots of $\pi$ in $[s,p]\cup[q,m]$, the knot $c$, a coarse point next to the middle of $[p,c]$ if $c-p\ge2$, and one next to the middle of $[c,q]$ if $q-c\ge2$. Then
$$F(R_c\pi)\le F(\pi)+6\gamma .$$
$R_c\pi$ has the same bins as $\pi$ outside $[p,q]$, and its bins in $[p,q]$ are at least $\frac\gamma2$ long.

*Proof.* This is the proof of `pin_cut` with $\eta=0$. By `old_cost` $\pi$ costs at least $\frac{(c-p-G\delta)^3+(q-c-G\delta)^3}{12}$ on $[p,q]$. The new bins on the left cost at most $2\gamma+\frac{(c-p)^3}{12}$ if $c-p\le2$ and at most $\frac3{100}(c-p)^3$ if not (the bins in the proof of `left_cost`; `two_bins` allows the halves to differ by $\frac1{64}$, so the middle point may be coarse). By `side_compare` with $\kappa=0$ this is at most $\frac{(c-p-G\delta)^3}{12}+3\gamma$. The right side is the same. $\square$

The plain insertion of $c$ into $\pi$ does not have this property. If $\pi$ has a knot $c+\delta$ with $W(c+\delta)-W(c)=\sqrt\delta$, the bin $[c,c+\delta]$ costs $1$. In 6000 random tests at $\delta=2^{-8}$ the rise of $F$ under $R_c$ was at most $2.6\gamma$.

*Use.* Take blocks of length $l$. Each has $N_0$ candidates for a pin near each end, in disjoint neighbourhoods of radius $\Lambda$. With probability at least $1-2(1-p(\gamma))^{N_0}$ a block has pins $P$ and $Q$, which are flat up to $\Lambda$ (`flat_prob`, `no_pin`), and $p(\gamma)$ does not depend on $\Lambda$. They do not depend on the path between the zones of the candidates (`pick_shift`). Call a block *clean* if it has pins and no nearly optimal chain has a bin longer than $\Lambda-1$ that meets one of the two zones. By Lemma 2a the density of the other blocks is at most $2(1-p(\gamma))^{N_0}+KN_0\Lambda e^{-c\Lambda^3}$. For a nearly optimal chain $\pi$ and a clean block let
$$\hat\pi=R_QR_P\pi,\qquad z_B(\pi)=F(\hat\pi;[P,Q])-\min F([P,Q]),$$
where the minimum is over the partitions of $[P,Q]$ on the fine mesh. Then $\hat\pi$ and $\pi$ have the same slopes at distances larger than $\Lambda$ from the pins. The order is $\gamma,N_0,\Lambda,l,\delta$.

**Step 2.** *Let $\pi,\pi'$ be partitions of the common fine mesh, functions of the path and of $S$, nearly optimal in the sense of Lemma 2a (each for the coarse points of its own mesh), with $\mathbb E[F(\pi)+F(\pi')-2\min F]\le x\ell$. Then for all $\vartheta,r_1$ there are $x_0,\delta_0,\ell_0$ such that $\mathbb E\sum_k|m_k(\pi)-m_k(\pi')|\le\vartheta\ell$ for $x\le x_0$, $\delta\le\delta_0$, $\ell\ge\ell_0$.* The optimal chains $P(S)$ are nearly optimal, since a new coarse point is allowed and its penalty and taxes are small against $1+L$.

*Proof.* Use the clean blocks. Put the pins of all clean blocks into $\pi$. The bins that meet the zones are at most $\Lambda-1$ long, by the definition of *clean*. So the replaced parts are disjoint, and this costs at most $\frac{12\gamma}l\ell$. The intervals $[P,Q]$ of different blocks are disjoint, so by `local_excess`, summed, $\sum_{\rm clean}(z_B(\pi)+z_B(\pi'))\le F(\pi)+F(\pi')-2\min F+\frac{24\gamma}l\ell$. By `slope_compare` with $\pm t$, for an interval $k$ of a clean block outside the zones
$$2tr_1|m_k(\pi)-m_k(\pi')|\le{\rm second}_k(t)+z_B(\pi)+z_B(\pi') .$$
(${\rm second}_k(t)$ is even in $t$.) By `second_mean` its mean is at most $Ct^2$. The ends $P,Q$ do not depend on the path on the interval, by `pick_shift`. A block has $\frac l{r_1}$ intervals. So the sum over these $k$ has mean at most $\frac K{r_1}\bigl(\frac{t}{r_1}+\frac{l(x+\gamma/l)}{tr_1}\bigr)\ell$. The other intervals, in the zones and in blocks that are not clean, have together a mean length $\omega\ell$ with $\omega\le\frac{KN_0\Lambda}l+2(1-p(\gamma))^{N_0}+KN_0\Lambda e^{-c\Lambda^3}$. There use $\sum_k r_1|m_k|\le(\omega\ell)^{1/2}(\sum L s^2)^{1/2}$ and Cauchy and Schwarz for the mean, which gives $\frac K{r_1}\sqrt\omega\,\ell$. Order: $t$, $\gamma$, $N_0$, $\Lambda$, $l$, $x$, $\delta$. $\square$

**Step 3.** For the chains of $r$ and $r'$ the excess is small. $\frac1\ell\mathbb EV(S)\le\frac1\ell\mathbb E\min F_{\rm coarse}+K\sqrt{e\delta}\to\varphi(r)+K\sqrt{e\delta}$ as $\ell\to\infty$, and $\frac1\ell\mathbb E\min F\ge C$ on every mesh. So $x\le K(r^{-1/2}+r'^{-1/2})$ by `mesh_excess_upper`.

Choose $r_1$ in Step 1, then $R$ in Step 2. This proves Proposition 5. $\square$

The same argument gives

**Lemma 11 (few ties).** Use the clean blocks and a grid of intervals of length $r_1$. For an interval $k$ let $\Delta_B$ be the least $F_*$ on the coarse mesh of $[P,Q]$ minus the least $F$ on the fine mesh of $[P,Q]$, for its block. The interval $k$ is *tied* for the path $W$ if one of these holds:

* (T1) $\mathrm{second}_k(t)+40\gamma\ge2tr_1\sigma'$;
* (T2) its block is not clean, or $k$ is within $2\Lambda$ of a zone of candidates;
* (T3) the event of Lemma 2a, in the form with second differences of $W$ in its proof, occurs for a bin of length at least $\Lambda$ within $2\Lambda$ of $k$;
* (T4) $\Delta_B\ge\gamma$.

These are explicit events of the path. In (T2) "clean" is also meant with the event of (T3) in place of the chains.

(a) *Let $k$ be not tied. Let $\pi$ and $\pi'$ be chains on the fine mesh, each allowed for some set $S$ of windows and with $F_*\le V(S)+\gamma$ for this $S$. The two sets may be different. Then $|m_k(\pi)-m_k(\pi')|<\sigma'$, and no bin of $\pi$ or $\pi'$ longer than $\Lambda$ is within $2\Lambda$ of $k$.*

(b) *For fixed $r_1,\sigma'$ the density of the tied intervals is as small as we want, if $t$, then $\gamma$ is small, then $N_0$, $\Lambda$, $l$ are large, then $\delta$ is small.*

*Proof.* (a) $\pi$ is nearly optimal, since a coarse point may be inserted for every $S$. So the claim on the bins holds, and $\hat\pi$ is defined. It is allowed for $S$, since the new knots are coarse. Its new bins are at least $\frac\gamma2$ and at most $\Lambda$ long, so $F_*(\hat\pi)\le F_*(\pi)+12\gamma+K_{\gamma,\Lambda}\sqrt\delta$. Replace $\hat\pi$ on $[P,Q]$ by the optimal chain of the wholly coarse mesh there. The result is allowed for $S$ and costs at least $V(S)$. So $F_*(\hat\pi;[P,Q])$ is at most the least coarse $F_*$ there plus $13\gamma+K_{\gamma,\Lambda}\sqrt\delta$, where the last term contains the change of the taxes of $P$ and $Q$. Hence $z_B(\pi)\le13\gamma+\Delta_B+K_{\gamma,\Lambda}\sqrt\delta\le20\gamma$. The interval $k$ is farther than $\Lambda$ from the pins, so $\pi$ and $\hat\pi$ have the same mean slope there. By `slope_compare` $2tr_1|m_k(\pi)-m_k(\pi')|\le\mathrm{second}_k(t)+40\gamma$, and (T1) fails.

(b) (T1): the mean of $\mathrm{second}_k(t)$ is at most $Ct^2$, and it is not negative. So the probability is at most $\frac{Ct^2}{2tr_1\sigma'-40\gamma}\le\frac{Ct}{r_1\sigma'}$ for $\gamma\le\frac{tr_1\sigma'}{40}$. (T2), (T3): the bounds for the blocks that are not clean and Lemma 2a. (T4): $\mathbb E\Delta_B\to0$ for fixed $l$ as $\delta\to0$. *Proof.* Take the optimal chain of $F_*$ on the fine mesh of $[P,Q]$ and move each odd knot one step to the left. As in (9.1), but with the largest step of the block, this costs at most $K_e\sqrt\delta\,(1+\max|g|^2)\sum\lambda_p+K_{e,l}\,\delta(1+F)$. The maximum is over the $\frac l\delta$ steps of the block, so $\mathbb E\max|g|^4\le K_l(\log\frac1\delta)^2$. With the price in Lemma 1 $\mathbb E\Delta_B\le K_{e,l}\sqrt\delta\log\frac1\delta$. (Lemma 2 cannot be used here, because $P,Q$ depend on the path.) $\square$

*What the new definitions change later.* Nothing breaks. Section 9 uses of Lemma 11 only (a) and (b). In (a) the sets $S$ may be different and odd knots are allowed where the own $S$ allows them. This is needed in 9.6(b). The rounding of $\pi$ near a pin changes slopes only within $\Lambda$ of the pin, and by (T2) no window near a pin is used. The comparison of the path with another inside of one window is in 9.5(c).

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
* *The second term.* If $n\ge B_1\sqrt\delta$ it is at most $\frac{2\sqrt\delta}{B_1}g^2$, in total $\frac{K_e}{B_1\rho_1}\sqrt\delta$. Let $n<B_1\sqrt\delta$, and let $n_2$ be the bin behind the short bin. If $n_2\le\rho_4$, then $n\ge\frac{\sqrt{e\delta}}{2\rho_4}$ by Lemma 1, and the term is at most $\frac{K\rho_4}{\sqrt e}\sqrt\delta g^2$, in total $\frac{K_e\rho_4}{\rho_1}\sqrt\delta$. If the short bin is $[0,p]$ or $[p,\ell]$, there is no bin $n_2$. There are at most two such knots on each path, with $\lambda_p\le Y$. So their mass is at most $\frac{2Y}\ell$, and $\ell$ is chosen last (row 17 of 9.12). For all $\ell\ge1$ one can use the estimate in (iv) of Corollary 10 instead: for small $\delta$ their mean number is at most $2\varepsilon_3$. If $n_2>\rho_4$, then the two knots are an isolated cluster at threshold $\min(\rho_1,\rho_4)$, of size less than $B_1\sqrt\delta$. Their slopes on the far side may be above $Y$. Lemma 8(c) has no condition on the slopes. So their number is at most $\varepsilon$ as soon as $B_1\sqrt\delta$ is at most the $d$ there.

The order is $\zeta,Y,\rho_1,(\sigma_1,B_1),\rho_4,\rho,\sigma$ with $\sigma\le\min(\sigma_1,\zeta\rho)$. So Lemma 8(c), and with it Lemma 9, is used twice, here and in Corollary 10.

**9.4 One window.** Fix $S$ and $c=[a,b]$. *The outside* is the path outside $c$ and the last step $g_{b-1}$ and the end $X_{n_1}$, $n_1=N-1$. Here $X_j$, $0\le j\le n_1$, is the walk inside $c$ in units of $\sqrt\delta$, with $X_0=0$. The last step is outside because the flags of $b$ and $b+1$ depend on it. Given the outside, $X$ is a bridge with $n_1$ steps, and it visits all interior points of $c$. An inside is *calm* if $\max|X_j|\le A\sqrt N$.

*Classes of chains.* $\mathcal A_c$: no knot in the open window. $\mathcal O_c$: exactly one knot in it, with both bins in $[\frac\rho2,4Y]$, measured from $a$. $\mathcal X_c$: all others. *Untaxed* means that the tax of the knot in $c$ is left out. Let $a_c$ be the least $F_*$ in $\mathcal A_c$, a function of the outside. Let $\hat v_c$ and $\hat v_c^e$ be the least untaxed costs in $\mathcal O_c$ with the window fine and coarse, and
$$\hat G_c=\min(\hat v^e_c,a_c)-\min(\hat v_c,a_c).$$

*The event $\mathcal H_c$*, a function of the outside. The *straight* inside is the linear one with the given end $X_{n_1}$. $\mathcal H_c$ means: (H1) $|X_{n_1}|$ and $|g_{b-1}|$ are at most $\frac14A\sqrt N$; (H2) for the straight inside some chain in $\mathcal O_c$, on the fine mesh, costs at most $V(S\setminus c)+K_2z_0$ and has a kink of size at least $\frac34\sigma$ in $c$; (H2') there is a chain with exactly one knot in the closed window, at the place $a$ and at the height $W(a)\pm A\sqrt{N\delta}$, where $\pm$ is the sign of its kink, with bins as in $\mathcal O_c$ and a kink of size at least $\frac\sigma2$, whose untaxed cost is at most $a_c+K_3N\delta$; (H3) $c$ is not *tied*: for the straight inside no interval of Lemma 11 (with $r_1=\frac\rho{32}$) at a distance at most $4Y+\rho$ from $c$ is tied. Here $z_0=K_{A,N,e,\Lambda}\sqrt\delta$ is defined below. $K_2$ and $K_3$ depend on $e,Y,\rho$ only. There are finitely many chains, so this is measurable. The outer knots of the chain in (H2') are outside $c$, so (H2') does not depend on the inside.

*The part of (H2) and (H2').* If (H1) and (H3) hold and $P(S\setminus c)$ or $P(S\cup c)$ has a good knot in $c$ for some calm inside, then $\mathcal H_c$ holds. This is all that is needed from below. (H2) gives the slopes in (9.2). It cannot give the count in 9.5(a): it admits costs up to $V+K_2z_0$, and $z_0$ depends on $A$, $N$ and $\Lambda$. With the estimate of (5.3) this gives only the slack $K_1z_0$, and the count $K_1\frac{z_0^2}{N\delta}$, which may be as large as $K_1\frac{A^4N\Lambda^2}e$. (H2') compares with $a_c$ and not with $V$. So its slack is $KA\sqrt{N\delta}$.

*Proof of (H2').* Let $p\in c$ be the good knot, with $\kappa_p>0$, say. The cost of $P$ is $V(S\setminus c)$ or $V(S\cup c)$, and both are at most $a_c$, since the chains in $\mathcal A_c$ are allowed for both sets. Leave out the tax of $p$ and move $p$ to $a$ at the same height $W(p)=W(a)+\sqrt\delta X_p$. This costs at most $K_3N\delta$. The kink is still at least $\frac34\sigma$ for small $\delta$. Then raise the height to $W(a)+A\sqrt{N\delta}$. This is a change by at most $2A\sqrt{N\delta}$, since the inside is calm. The kink falls by at most $\frac8\rho A\sqrt{N\delta}\le\frac\sigma4$. So it stays positive, and the cost falls. $\square$

*Calm insides cost little.* Let two calm insides be given. The optimal chain $P$ of the first has the cost for the second at most
$$2\sqrt\delta A\sqrt N\sum_{p\in P\cap c}|\kappa_p|+4\delta A^2N\sum_{p\in P\cap c}\Bigl(\frac1L+\frac1{L'}\Bigr)+2\sqrt{e\delta}\sum_{p\in P\cap c}\lambda_p\ \text{ more.}$$
By Lemma 1 this is at most $K_{A,N,e}\sqrt\delta\,\Lambda$, since the bins at $c$ are at most $\Lambda$ (no long bin near an interval that is not tied). This holds in both directions. So the values $V(S\setminus c)$ and $V(S\cup c)$, over all calm insides, are within $z_0=K_{A,N,e,\Lambda}\sqrt\delta$ of each other. For the difference of the two round the knots in $c$, as in 9.2. For a calm inside this costs at most $K_{A,N,e,\Lambda}\sqrt\delta$. A chain in $\mathcal O_c$ with cost at most $V+Kz_0$ has $\kappa_p^2\le K_{\rho,Y}$, since removing $p$ does not gain more than $Kz_0$. So another calm inside changes its cost at most by $K_{\rho,Y}A\sqrt{N\delta}$ and its kink at most by $K_\rho A\sqrt{N\delta}\le\frac\sigma{16}$. We choose the constant in $z_0$ larger than all these. Hence: if (H1) holds and $P(S\setminus c)$ or $P(S\cup c)$ has a good knot in $c$ for some calm inside, then (H2) holds. And if (H2) holds, then for every calm inside $\hat v_c$ and $\hat v_c^e$ are at most $V+Kz_0$. For small $\delta$ this is less than $V+\gamma$, and Lemma 11(a) applies to all these chains, with the straight inside. Chains without a knot in $c$ have the same cost for all insides with the same end.

(9.2) *On $\mathcal H_c$ there are numbers $s_c,s_c'$, functions of the outside, with the following property. Let $\pi$ be a chain on the fine mesh that is allowed for some set $S'$ of windows, with cost at most $V(S')+Kz_0$ for some calm inside, and with no knot in $c$ or with exactly one knot in $c$ as in $\mathcal O_c$. Then the mean slope of $\pi$ on each grid interval of length $\frac\rho{32}$ at a distance in $[\frac\rho8,\frac\rho4]$ is $s_c\pm\sigma'$ on the left of $c$ and $s_c'\pm\sigma'$ on the right.* This is about means, since a chain without a knot in $c$ may have knots at these distances. A chain in $\mathcal O_c$ has none there, and its slopes are these means. For $s_c,s'_c$ take the chain of (H2). Let $\kappa_c=s_c'-s_c$, so $|\kappa_c|\ge\frac34\sigma$. For a chain with one knot $p$ in $c$ as above $|\kappa_c-\kappa_p|\le2\sigma'$. Say $\kappa_c>0$, else take $-W$.

*The model.* Let $\Psi(x)$ be the least cost of a chain with one knot at the place $a$, at the height $W(a)+\sqrt\delta x$, over all outer knots allowed in $\mathcal O_c$, untaxed. For fixed outer knots the derivative in $x$ is $-2\sqrt\delta\kappa$, where $\kappa$ is the kink of this chain. For $|x|\le A\sqrt N$ the minimal chains are as in (9.2). So $\Psi$ is decreasing there, with derivative in $-2\sqrt\delta(\kappa_c\pm2\sigma')$. A knot at $p\in c$ instead of $a$, at the same height, changes the cost at most by $K_{\rho,Y}N\delta$. Let $m\ge0$ be the solution of $\Psi(m)=a_c$, with $m=0$ if $\Psi(0)\le a_c$, and any value above $A\sqrt N$ if there is none. (A knot at the coarse point $a$ is allowed in $\mathcal A_c$, but it may be taxed. So $a_c\le\Psi(0)+8\sqrt{e\delta}\,Y$, and $\Psi(0)<a_c$ is possible. See 9.5(f).) Let $M,M^e$ be the maxima of $X_j$ over all $j\le n_1$ and over even $j$. Then on $\mathcal H_c$, for every calm inside, except in the case of 9.5(f),
$$\hat G_c=2\sqrt\delta\,(\kappa_c\pm2\sigma')\bigl[(M\vee m)-(M^e\vee m)\bigr]\pm K_{\rho,Y}N\delta .\tag{9.3}$$
$m$ and $\kappa_c$ are functions of the outside. The last error is needed only if a chain in $\mathcal O_c$ is within $KN\delta$ of $a_c$ or better.

*Firm windows.* Let $C_1=8\sqrt eY+1$ and $C=\frac{4C_1}\sigma$. The window is *live* if $M>m$, and *firm* if in addition $M^e>m+C$. If it is firm, then $\hat v_c^e\le a_c-C_1\sqrt\delta$ for small $\delta$. If it is not live, or live and not firm, then $0\le\hat G_c\le2\sqrt\delta(\kappa_c+2\sigma')D$ with $D=M-M^e$ after $\tau$.

**9.5 Counting windows.** Numbers are per unit length. $K_1$ depends on $e,Y,\rho,\sigma$, not on $A,N,\sigma',\delta$.

(a) $\sum_c\mathbb P(\mathcal H_c)\le K_1A^2$. Let (H2') hold with a positive kink. Move the knot of this chain to a coarse point $t$ outside $c$ or at an end of $c$. The new chain is in $\mathcal A_c$, so it costs at least $a_c$, and its tax is at most $9\sqrt{e\delta}\,Y$. So as in (5.3), with $W(a)+A\sqrt{N\delta}$ in place of $W(i)$,
$$W(t)\le W(a)+A\sqrt{N\delta}+K_1(\sqrt\delta+N\delta+|t-a|)\qquad(|t-a|\le\rho').$$
For small $\delta$ this is one-sidedness up to $2A\sqrt{N\delta}+K_1|t-a|$. On the right of $c$ compare with $W(b)$, which differs from $W(a)$ by at most $\frac12A\sqrt{N\delta}$ by (H1). The parts of $W$ on the left of $a$ and on the right of $b$ are independent. So by (4.3) with $\frac{\rho'}\delta$ steps on both sides the probability is at most $K_1A^2N\delta$. There are $\frac1{N\delta}$ windows. A negative kink is the same with $-W$.

(b) *Not calm.* $\sum_c\mathbb P(\mathcal H_c,\text{not calm})\le K_1A^2e^{-cA^2}$, since the bridge has an end of size at most $\frac14A\sqrt N$. This uses (a), that $\mathcal H_c$ is a function of the outside, and (H1). The windows in which $P(S)$ has a good knot and $|X_{n_1}|$ or $|g_{b-1}|$ is above $\frac14A\sqrt N$, or the inside is not calm: sum (6.1) over the size $a\sqrt N$ of the maximum. This gives $K_1\sum_{a\ge A/4}a^2e^{-ca^2}\le K_1A^2e^{-cA^2}$. Here $\mathcal H_c$ is not used.

(c) *Tied.* Good knots of $P(S)$ in tied windows: their number is at most $\frac{K_{Y}}{\rho^2}$ times the density of the tied intervals, since good knots have distance at least $\rho$. The same for firm windows, by 9.6. (Being tied is defined with the straight inside in $c$. If the inside is calm, the path $W$ itself differs from it by at most $2A\sqrt{N\delta}$, in one window. The least costs in $\mathrm{second}_k(t)$ and in $\Delta_B$ then change at most by $z_0+K\sqrt{e\delta}\,l$: compare least costs of $F_*$ as above, and use the price in Lemma 1. So $c$ is tied only if $W$ satisfies (T1) to (T4) near $c$ with $50\gamma$, $\frac\gamma2$ and $\frac\Lambda2$ in place of $40\gamma$, $\gamma$ and $\Lambda$. The bound (b) in Lemma 11 holds for these too.)

(d) *Live windows by the first passage.* Let $\tau$ be the first passage of $m$, $n=n_1-\tau$ and $y=X_{n_1}-X_\tau$. For calm insides
$$\sum_c\mathbb P\bigl(\mathcal H_c,\text{ live},\ n\in[2^i,2^{i+1}),\ |y|\ge B2^{i/2}\bigr)\le K_1\frac{2^i}Ne^{-cB^2}\qquad(B\ge0).$$
*Proof.* Let $p$ be the point of the maximum $M$. It is among the last $2^{i+1}$ interior points of $c$. The model chain at $p$ costs less than $a_c$. Moving the knot to a coarse point $t$ outside $c$ gives a chain in $\mathcal A_c$. So as in (5.3) $W(t)\le W(p)+K_1(\sqrt\delta+|t-p|)$ for these $t$ up to $\rho'$, and inside $c$ this is clear. The slack is $K_1\sqrt\delta$ and does not depend on $N$. This is why the first passage and not a tie of size $z_0$ is used here. The set of the points has density $\frac{2^{i+1}}{N\delta}$, and (6.1) gives $K_1\frac{2^i}N$. If $|y|\ge B2^{i/2}$, then the path moves by $\frac B22^{i/2}$ away from $W(p)$ within $2^{i+1}$ steps on one side of $p$, or by this amount between $\tau$ and $p$. With (4.3') this gives the factor $K(1+B)e^{-cB^2}$. $\square$
*The case $n=0$.* Here the first passage is at the last interior point, and this is the maximum. So $\sum_c\mathbb E[1+X_\tau-m;\mathcal H_c,\text{ live},\ n=0]\le\frac{K_1}N$ by (6.1), since $X_\tau-m$ is at most the last step, and $1+|g|$ may be included there.

(e) *Live but not firm.* $\sum_c\mathbb P(\mathcal H_c,\text{live, not firm})\le\frac{K_1}{\sqrt N}$, plus (b). Given the outside and the path up to $\tau$, by Lemma 7 the probability of $M^e\le m+C$ is at most $(1+C)q(n,y)$. By (d) the sum over $i$ and $B$ is at most $K_1\sum_i\frac{2^i}N2^{-i/2}\le\frac{K_1}{\sqrt N}$.

(f) *Ends.* Good knots at the ends $a,b$ of windows have number at most $\frac{K_1}N$, by (6.1). The windows in $\mathcal H$ with $\Psi(0)<a_c$ and $M^e\le C$ have number at most $\frac{K_1}N$ too: moving the knot from $a$ to a coarse point outside $c$ does not help, so $W(t)\le W(a)+K_1(\sqrt\delta+|t-a|)$ outside $c$ and at the even points in $c$, and (6.1) applies to the points $a$. If $\Psi(0)<a_c$ and $M^e>C$, then the best points have $X_p>0$, and (9.3) holds with $m=0$. In the exceptional windows $\hat G_c\le K_1\sqrt\delta(1+D)$, so they give at most $\frac{K_1}{\sqrt N}\sqrt\delta\,\ell$.

**9.6 Separation and packing.** (a) *Two firm windows in $\mathcal H$ with calm insides, for the same $S$, have distance at least $\frac\rho2-2N\delta$.* *Proof.* Let $c,c'$ be closer. A chain in $\mathcal O_{c'}$ has no other knot within $\frac\rho2-N\delta$ of its knot in $c'$, so it is in $\mathcal A_c$. The chain of $\hat v^e_{c'}$ uses a coarse point, so it is allowed for $S\setminus c$ and $S\cup c$ and its tax is at most $8\sqrt{e\delta}Y$. So $a_c\le\hat v_{c'}^e+8\sqrt{e\delta}\,Y<\hat v^e_{c'}+C_1\sqrt\delta\le a_{c'}$. By symmetry $a_{c'}<a_c$. $\square$ (With $M>m$ in place of $M^e>m+C$ this is false for windows in $S$, because an odd point is not allowed there. And the tax would spoil it.)

(b) *Packing.* For each firm window $c\in\mathcal H$ with a calm inside let $\pi_c$ be a chain in $\mathcal O_c$ with cost at most $V(S\setminus c)+z_0$. Then
$$\sum_c\lambda(\pi_c)\le5\ell+K_Y,$$
where $\lambda(\pi_c)$ is the $\lambda$ of the knot in $c$. The bound has no factor $\frac1\theta$ and does not depend on $\rho$. *Proof.* Let $c_1<c_2$ be firm, $L_1'$ the right bin of $\pi_{c_1}$. Suppose $c_2$ lies in this bin at a distance at least $\frac\rho4$ from its ends. Then $\pi_{c_1}$ has no knot in $c_2$ and has the same slope on both sides of $c_2$. It may have an odd knot in $c_1$ although $c_1\in S$. So it is allowed for $S'=S\setminus c_1$ and perhaps not for $S\setminus c_2$. This is why (9.2) is stated for all $S'$. By (9.2) for $c_2$, $\kappa_{c_2}\le2\sigma'<\frac34\sigma$, a contradiction. By (a) $c_2$ is not closer than $\frac\rho2-2N\delta$ to $c_1$. So $L_1'\le(p_2-p_1)+\frac\rho4+N\delta\le\frac53(p_2-p_1)$ for neighbouring firm windows and small $\delta$. Sum. The left bins are the same. The factor is at most $\frac{10}3$. $\square$

**9.7 From above.** Let $P=P(S\setminus c)$. If $P$ has no knot in $c$, then $G_c=0$. If it has knots in $c$ that are not good, use (9.1) and 9.3, restricted to $c\notin S$. (A good knot is the only knot in $c$.) If it has a good knot $p$ in $c$ and $c\notin\mathcal H$, or the inside is not calm, use (9.1), Lemma 2 and the small numbers in 9.5 (b), (c), with $\lambda_p\le Y$.

Let $P$ have a good knot $p$ in $c\in\mathcal H$, with a calm inside. Then $\Psi(X_p)\le a_c+KN\delta$, so $c$ is live up to the error in (9.3). Move $p$ to the best even point, with the same outer knots. This costs $2\sqrt\delta\kappa_p(X_p-M^e)+KN\delta$ and at most the tax $\sqrt{e\delta}(\lambda_p+2N\delta)$. Also $V(S\cup c)\le a_c$. So
$$G_c\le\hat G_c+\sqrt{e\delta}\,\lambda_p+K_1(N\delta+\sigma'\sqrt\delta D).$$
The taxes: over the firm windows at most $5\sqrt{e\delta}\,\ell$ by 9.6(b), over the others $\frac{K_1}{\sqrt N}\sqrt\delta\,\ell$. Here it is essential that the first sum does not carry the factor $\frac1{1-\theta}$, since $\theta_0$ below depends on $e$. So
$$\sum_c\mathbb EG_c\le\sum_c\mathbb E[\hat G_c;\mathcal H_c]+\sqrt\delta\,\ell\Bigl(5\sqrt e+\frac{\zeta+\text{small}}{1-\theta}\Bigr).\tag{9.4}$$

**9.8 The mean.** Given the outside, use Lemma 7 for the bridge $X$. (9.3) holds for calm insides. For the others both sides of (9.3) are controlled by 9.5(b) and the second moments in (4.4). So
$$\sum_c\mathbb E[\hat G_c;\mathcal H_c]=2\gamma_2\sqrt\delta\,\mathcal K+{\rm error},\qquad\mathcal K=\sum_c\mathbb E[\kappa_c;\mathcal H_c,\text{ live}].$$
The error divided by $\sqrt\delta\,\ell$ is at most: $K_1\sigma'A^2$ from $\sigma'$; $K_1A^3e^{-cA^2}$ from the insides that are not calm; $K_1N\sqrt\delta$; and from $q$ in Lemma 7, by 9.5(d),
$$K_1\sum_i\frac{2^i}N\sum_{B\ge0}(1+B)2^{-i/2}e^{-cB^2}\le\frac{K_1}{\sqrt N}.$$
The last term in Lemma 7, for $\tau=n_1$ (this is odd), gives $\frac{K_1}N$ by the case $n=0$ in 9.5(d).

**9.9 The kinks.** *$|\mathcal K-\mathbb E\sum_{p\in P(S_\theta)}|\kappa_p||\le(\text{small})\,\ell$, without a factor $\frac1\theta$. In particular $\mathcal K\le4\ell$.*

*Proof.* By 9.5(e) and (b) we may restrict $\mathcal K$ to firm windows and calm insides. As $\{c\in S\}$ is independent of all quantities with the index $c$,
$$\mathcal K=\mathbb E\sum_{c\notin S}\kappa_c1\{\mathcal H_c,\text{firm}\}+\mathbb E\sum_{c\in S}\kappa_c1\{\mathcal H_c,\text{firm}\}+{\rm small},$$
and I compare the first sum with the knots of $P(S)$ in the windows not in $S$, and the second one with those in $S$. Let $P=P(S)$.

*Good knots are counted.* A good knot of $P$ in a window $c$ with $\mathcal H_c$ and a calm inside makes $c$ live up to $KN\delta$, for $c\in S$ even $M^e\ge m$. And $|\kappa_c-|\kappa_p||\le2\sigma'$. The other good knots have small number by 9.5. The knots that are not good have a small sum of $|\kappa_p|$: at most $KY^{-1}+\mathcal M(\rho)+\frac{2\sigma}\rho$.

*Firm windows have knots.* Let $c$ be firm. Then $P\notin\mathcal A_c$, since the taxed chain of $\hat v^e_c$ is better than $a_c$. If $P\in\mathcal O_c$, its knot $p$ in $c$ has $|\kappa_p|\ge\kappa_c-2\sigma'$. If $P\in\mathcal X_c$, then the slopes of $P$ at the distances in $[\frac\rho8,\frac\rho4]$ from $c$ are $s_c\pm\sigma'$ and $s_c'\pm\sigma'$. These are mean slopes as in (9.2). (Here Lemma 11 is used for $W$ itself, and $P$ is allowed for $S$ with cost $V(S)$. The firm windows near an interval that is tied in this sense have small number by 9.6(a).) So
$$\kappa_c\le2\sigma'+\sum_{p\in P,\ {\rm dist}(p,c)\le\rho/4}|\kappa_p| .$$
In the class $\mathcal X_c$ there are two or more knots in $c$, or one with a bin shorter than $\frac\rho2$, or one with a bin longer than $4Y$. In the first two cases all knots in this sum have a bin shorter than $\rho$. In the third case either this is so for all but the knot in $c$, or this knot is the only one, and its $\lambda$ is above $Y$. By 9.6(a) each knot occurs for at most two firm windows. So
$$u:=\frac1\ell\mathbb E\sum_c\kappa_c1\{\mathcal H_c,\text{firm},P(S)\in\mathcal X_c\}\le2\mathcal M(\rho)+KY^{-1}+K_1\sigma' .$$
This proves the claim, for $c\notin S$ and for $c\in S$. $\square$

**9.10 From below.** Let $P'=P(S\cup c)$, $\mathcal H_c$ hold, the inside be calm, $c$ firm and $P'\in\mathcal O_c$, with the knot $p'$ at an even point. Move $p'$ to the best fine point. Then
$$G_c\ge2\sqrt\delta\,|\kappa_{p'}|(M-X_{p'})-\sqrt{e\delta}(\lambda_{p'}+2N\delta)-K_1N\delta,\qquad X_{p'}\le M^e .$$
So $G_c\ge\hat G_c-\sqrt{e\delta}\lambda_{p'}-K_1(N\delta+\sigma'\sqrt\delta D)$. In the other cases $G_c\ge0$. The taxes sum to at most $5\sqrt{e\delta}\,\ell$ by 9.6(b). The loss is
$$\sum_c\mathbb E\bigl[\hat G_c;\mathcal H_c,\ (\text{not calm, or not firm, or }P'\in\mathcal X_c)\bigr].$$
In $\hat G_c\le2\sqrt\delta(\kappa_c+2\sigma')D$ split at $D=T$. The part with $D>T$ is at most $3\sqrt\delta\,\omega(T)\mathcal K\le12\,\omega(T)\sqrt\delta\,\ell$ by (4.4), given the outside and the path up to $\tau$, for $|y|\le n$. The windows with $|y|>n\ge1$ have number at most $K_1\sum_i\frac{2^i}Ne^{-c2^i}\le\frac{K_1}N$ by 9.5(d), with the weight $(1+\frac{|y|}n)^2$ too. Those with $n=0$ give $\frac{K_1}N$, also with the weight $D$. The part with $D\le T$ is at most $K_YT\sqrt\delta$ times the number of the windows that are not calm or not firm, plus $3T\sqrt\delta$ times the sum of $\kappa_c$ over firm windows with $P(S\cup c)\in\mathcal X_c$. The last sum is at most $\frac{u\ell}\theta$, by the restriction to $c\in S$. So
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
| 7 | $Y$ | slopes, $\lambda$ | $K_eY^{-1/2}\le\zeta$, $TY^{-1}\le\epsilon\theta_0$ | 9.3, 9.9, 9.10 |
| 8 | $\rho_1;\sigma_1,B_1;\rho_4$ | cases of 9.3 | 9.3 | 9.3 |
| 9 | $\rho$ | long bins | $\mathcal M(\rho)\le\sigma_1\zeta^2/K_{e,Y}$, $T\mathcal M(\rho)\le\epsilon\theta_0$ | 9.3, 9.9, 9.10 |
| 10 | $\sigma$ | kinks | $\sigma\le\min(\sigma_1,\zeta\rho)$ | 9.3, 9.9 |
| 11 | $K_1$, $C_1$, $C$ | from $e,Y,\rho,\sigma$ | defined, no $A$ and no $N$ | 9.4, 9.5 |
| 12 | $A$ | calm | $K_1TA^3e^{-cA^2}\le\epsilon\theta_0$ and $K_e(YK_1A^2e^{-cA^2})^{1/2}\le\epsilon\theta_0$ | 9.5(b), 9.7, 9.8, 9.10 |
| 13 | $N$ | cells in a window | $K_1T/\sqrt N\le\epsilon\theta_0$ | 9.5(e), 9.8, 9.10 |
| 14 | $\sigma'$ | ties | $\sigma'\le\frac\sigma{16}$, $K_1TA^2\sigma'\le\epsilon\theta_0$ | 9.4 to 9.10 |
| 15 | $t;\gamma;N_0;\Lambda;l$ | Lemma 11, Lemma P | density $\varpi$ of ties: $K_1T\varpi\le\epsilon\theta_0$ and $K_e(YK_1\varpi)^{1/2}\le\epsilon\theta_0$ | 9.5(c), 9.7, 9.9 |
| 16 | $\delta$ | mesh | $z_0=K_{A,N,e,\Lambda}\sqrt\delta\ll\gamma$, $K_1N\sqrt\delta\le\epsilon$, all $o(1)$ | all |
| 17 | $\ell$ | length | large | 9.1, 9.3 (short bins at the ends) |

Inside Corollary 10, for given $e$ and a tolerance: $Y,\rho_1,\tau,\rho_2$; then inside Lemma 8(c) with $\rho=\rho_2$ the constants of Lemma 9 with their own $\Lambda$ and $Y$, $a,b,h_0,B,m,\sigma,d_0$, and $Y'$; then $d_1$; then $w,\rho_0$; then $\delta$. These constants are internal. They give only the function $\omega$ in $\mathcal M(\rho)\le\omega(\rho)+o(1)$, which depends on $e$ and on nothing else in the table.

The places where a circle could arise, and why there is none: (i) $K_e$ does not depend on $Y,\rho$. (ii) The tax error is $\sqrt e$ without $\frac1{\theta_0}$, by 9.6(b). With this factor there would be a circle, since $\theta_0$ depends on $e$. (iii) $T$ is chosen before $\rho$, because $\omega(T)$ in (4.4) is uniform in the drift and is multiplied by $\mathcal K\le4\ell$, not by the number of live windows. (iv) The numbers in 9.5(d), (e) have $K_1$ without $N$, because live windows have the slack $K_1\sqrt\delta$, not $z_0$. $\mathcal H_c$ depends on $A$, but the proof of (d) uses only that the best chain in $\mathcal O_c$ beats $\mathcal A_c$. The count of all windows in $\mathcal H$ is $K_1A^2$, without $N$ and $\Lambda$, because of (H2'). With (H2) alone it would contain $N\Lambda^2$. Then row 12 would need $A$ large against $\Lambda$, while $\Lambda$ in row 15 is chosen after $\sigma'$ and $\sigma'$ after $A$. This would be a circle. Rows 12 and 13 use only this count and the live windows. Row 15 counts good knots and firm windows in tied windows, by their distance, and not the windows in $\mathcal H$. So with (H2') the rows 12 to 15 are right as they stand. (v) *Why $A$ can be chosen before $N$.* The insides that are not calm have number at most $K_1A^2e^{-cA^2}$, and this has no $N$: there are $\frac1{N\delta}$ windows, each with probability $\frac{KA^2N\delta}{\rho'}$ for the outside. They are multiplied by the loss $D$, or by $g_{p-1}^2$. The second moment of $D$ in (4.4) does not depend on $N$, because $D$ is one step at the maximum and not the largest step in the window. With the largest step there would be a factor $\sqrt{\log N}$. Then $A$ would have to grow with $N$, while $N$ is chosen large against $K_1$ and $T$. This would not be a circle at once, but the order of the rows 12 and 13 would be lost. In 9.7 the step $g_{p-1}$ is controlled by Lemma 2, which has no $N$ either. (vi) The rows 12 and 15 contain a square root, because the good knots outside $\mathcal H$ are estimated by (9.1) and Lemma 2 through their mass.

## 10. Lean, in stages

Every stage ends with a theorem that is worth having alone. The files of a stage are used later only through this theorem and the ones named. Lemma 9 and Corollary 10 come as early as their needs allow. "Lines" are my estimate without the factor below.

| Stage | Theorem at the end | Needs | Lines |
|--:|---|---|--:|
| 1 | **A walk stays on one side.** Lemma 6: $\mathbb E(\min_{1\le j\le k}S_j)^+=\frac1k\mathbb ES_k^+$ for exchangeable steps. (4.3), (4.3'), for $J\ge1$, $y,z\ge0$ and every drift with $\lvert\mu\rvert\sqrt J\le1$: $\mathbb P(y+S_j\ge0,\ j\le J)\le\frac{K(1+y)}{\sqrt J}$, and with the end in $[z,z+1]$ at most $K(1+y)(1+z)J^{-3/2}$ | `gaussLaw_comp`, `stay` in `MeshExcess/LowerWalk` | 800 |
| 2 | **Points of increase are rare.** The claim in (7.7): $\mathbb P(\exists k<\frac{n_*}4:\ A_k)\le\frac{K(1+a)^3}{\log n_*}$ for a normal walk with drift, $\lvert\mu\rvert\sqrt{2n_*}\le1$, $a\ge1$, $n_*\ge2$, with $n_*$ steps before $0$ | 1, `barrier`, `stay_append` | 700 |
| 3 | **Shape at a knot of the optimal chain.** For $F_*$ and every path: Lemma 1, (2.1), (5.1). In the mean: $\mathbb EV\le4\ell$, (2.2). And Lemma 2a, with one event for all $W'$ at distance at most $2$ from $W$ | `cut_change`, `stepOf_split`, `UpperCost` as a pattern | 900 |
| 4 | **Lemma 9.** For all $e,\rho,\varepsilon$ there are $d_0,\sigma,\delta_0$ such that for all $\delta\le\delta_0$, all even $M$ with $\delta M\ge1$ and all sets $S$ of forbidden odd points the expected number of isolated clusters with $\lvert\kappa_C\rvert\le\sigma$ and size at most $d_0$ is at most $\varepsilon\,\delta M$ | 1, 2, 3, `lintegral_shift`, `dens_mean`, `dens_sq` | 1700 |
| 5 | **Corollary 10.** $\frac1\ell\mathbb E\sum_p\lvert\kappa_p\rvert1\{p\text{ has a bin shorter than }\rho_0\}\le\varepsilon$ for $\rho_0\le c(\varepsilon,e)$, $\delta\le\delta_0$, all $S$, $\ell\ge1$ | 1, 3, 4; (5.2) to (5.6), Lemma 8 | 4000 to 5700, see the plan below |
| 6 | **The kinks have a limit.** Proposition 5: the optimal chains of two fine meshes with a rational ratio have $\lvert\beta(S)-\beta(S')\rvert\le\varepsilon$ | 5, Lemma P, `slope_compare`, `second_mean`, `flat_prob`, `no_pin`, `pick_shift`, `local_excess` | 1200 |
| 7 | **The loss at a maximum.** (4.2) and Lemma 7: for a normal bridge the maximum minus the maximum over even times has mean $\gamma_2+O\bigl(\frac{1+\lvert x\rvert/\sqrt n}{\sqrt n}\bigr)$, $\gamma_2=\frac1{\sqrt{2\pi}}\sum\frac{(-1)^{k+1}}{\sqrt k}$, with (4.4) and the version with a threshold | 1 | 1300 |
| 8 | **Bad knots cost little.** Lemma 2, (9.1), 9.3: rounding all knots of $P(S)$ that are not good costs at most $\zeta\sqrt\delta\,\ell$. With 9.11: $f(\theta_0)-f(0)$ and $f(1)-f(1-\theta_0)$ are at most $\epsilon\sqrt\delta\,\ell$ | 1, 3, 4, 5, (6.1), `MeshExcess/Upper*` (about 2800 lines) as a pattern, `round_le`, `extra_sum` | 1900 |
| 9 | **The local law.** Proposition 4, with Lemma 11 | all of 1 to 8 | 2700 |
| 10 | **`PhiLaw c` for some $c>0$.** Section 3 | 6, 9, `phi_cont`, `phi_refine`, `mesh_excess_upper`, `mesh_excess_lower`, `gridC_tendsto` | 300 |
| | Sum | | 14000, with 2500 for stage 5 |

In earlier plans of this project the files became up to one and a half times as long. So I expect 14000 to 21000 lines. The version before the review said 13000 to 20000. New are Lemma P, the general statement of Lemma 11 and the explicit events.

*The statements of stages 1 to 4 in Lean.* They are in [wip/phi-law-stages.lean](wip/phi-law-stages.lean), with `sorry` for all proofs, and elaborate against `MeshExcess/UpperCost` and `MeshExcess/LowerWalk`. The definitions are in `PhiFinite/Defs`. The choices made there:

* Lengths are counted in cells, with $\eta=\delta^{3/2}$, `psum`, `baseCost`, `slope` and `prev` as they are. $\delta$ is a real number. The flags have the new condition for odd points.
* A forbidden point has the site cost $1+F_*([0,\ell])$. The theorems of stage 3 allow every nonnegative site cost that vanishes at the even points, also one that depends on the path. So they cover forbidden sets.
* Ties are decided by `prev`. The chain is the finite set of its points, and the clusters are counted by the pairs of their first and last knot. The count in Lemma 9 is a `lintegral`, so it needs no integrability. Its measurability is a theorem of its own.
* The probabilities in stages 1 and 2 are those of `gaussLaw` on sequences. The block in stage 2 is $[n_*,\frac54n_*)$.
* Stage 1 also has the rotation lemma for one sequence. (7.8) is not a final theorem. It is inside stage 2.

The deterministic statements of stage 3 (Lemma 1, (5.1) with the constants $\frac16$ and $32$) were tested on $720$ optimal chains with random site costs and also with large steps, and (2.2) on the $360$ of them with normal steps. All held.

*Stage 4 in Lean.* Lemma 9 is proved, in `PhiFinite/Cluster*.lean`, with the four statements of the wip file: `flatCount_mono`, `flatCount_measurable`, `flat_clusters_site` and `flat_clusters_rare`. First `flat_clusters_site`, with a fixed site cost $b$. Then `flat_clusters_rare` by Fatou with $b=R1_S$, $R\to\infty$. The proof is that of section 7 with four simplifications.

1. *All scales are regular.* In (7.6) take only what (7.3) needs: at some cell end at distance about $bh^2$ the depth is at most $h$, and at one at distance about $\frac{h^2}b$ it is at least $h$. A cluster fails this at one scale with relative probability at most $Kb^{3/2}$. The number of scales needed is $m=O(\frac1{c_1}\log\frac1{\varepsilon'})$ with $c_1=c(\rho)b$. So the relative probability that one of the $m$ scales fails is $O(\sqrt b\log\frac1{\varepsilon'})$, small for small $b$. There is no Markov inequality, no first passage and no strong Markov property.
2. *No nested grids.* (7.5) is replaced by an induction over intervals: if for every $\theta\in\Gamma$ some interval of length $c_1h$ in $[\theta,\theta+3h]$ does not meet $\Gamma$, then an interval of length $L$ is cut into at most $\frac L{4h}+1$ pairs of intervals, each pair of total length $(4-c_1)h$. With scales chosen one after the other, $|\Gamma|\le(1-\frac{c_1}4)^m+\varepsilon'$. The scales need no fixed ratio.
3. *No derivative of $v^\circ$.* In (7.4) one of $N$ equal pieces $[t,t+s]$ of $[\theta,\theta+h]$ has $v^\circ(t+s)-v^\circ(t)\le-ch\,s$. By concavity the difference quotients of $v^\circ-K_\rho\theta^2$ after $t+s$ are not larger. The gap is $[t+2s,t+3s]$.
4. *Bad events do not depend on $\theta$.* On $J$ the paths $W^\theta$ and $W$ differ by a constant. So there is one event $\mathcal B(J)$ of $W$, with small probability, such that $|\Gamma|\le\varepsilon'$ outside it, for all $\theta$ at once. This replaces Fubini in (7.6) and (7.7). The change of density is done twice, once for each part of $T$. This gives a fourth root in place of the square root in (7.0).

| File | Content | Section | Lines |
|---|---|---|--:|
| `ClusterCount` | the chain as a set of points, cut and paste, `flatCount_mono`, `flatCount_measurable` | 2 | 300 |
| `ClusterShift` | the path with the height $\theta$ on $J$ (`lift`), the change of the law: $\mathbb P(A)^4\le e^{3/w'}\,\mathbb E\lvert\{\theta\in[0,1]:g^\theta\in A\}\rvert$, with $w'$ the length of one part of $T$ | 7, opening | 260 |
| `ClusterGap` | gaps from a drop (`gap_of_drop`), gaps at many scales (`gap_cover`) | (7.4), (7.5) | 230 |
| `ClusterConcave` | $v^\circ$, its concavity, and $v^\circ\le v\le v^\circ+\eta_\delta$ | (7.1) | 270 |
| `ClusterMove` | the same chain at another height, and the new chain at a regular scale | (7.2), (7.3) | 400 |
| `ClusterWalk` | the height of a walk that stays on one side | (7.6) | 430 |
| `ClusterCell` | one coarse cell: oscillation and the walks on both sides | (7.6) | 530 |
| `ClusterOpp` | opposite signs, from `increase_rare` | (7.7) | 170 |
| `ClusterSign` | the signs of the path at a cluster, the drop at a regular scale | (5.1), (7.3) | 530 |
| `ClusterGood`, `ClusterHere` | outside the bad event $\lvert\Gamma\rvert$ is small | (7.4) | 410 |
| `ClusterBad` | the bad event is rare | (7.6), (7.7) | 260 |
| `ClusterSum` | from one block to the number of clusters | (7.0) | 310 |
| `ClusterConst` | the choice of the constants | conclusion | 540 |
| `ClusterWall`, `ClusterMain` | the limit $R\to\infty$, Lemma 9 | | 210 |

Stage 4 uses `stay_side` and `stay_end`, `increase_rare`, `one_side`, `mean_price` and `long_bin`. It does not use `knot_shape`.

*Other proofs than in this note.* In `LongBin` the event of Lemma 2a is simpler: near $n$ the path moves by more than $c(m\Lambda)^2$ within the distance $m\Lambda$, for some $m\ge1$. In `Increase` the claim in (7.7) is proved without the scan. It is replaced by disjoint events, one for each $q$: the condition on the steps before $q$ holds, and the next $n_*$ values are at least $S_q-2a$.

*Stage 5.* **Proved in Lean**, all 21 statements: `short_kinks_rare` in `PhiFinite/Corollary.lean`, check with `oracle/lean/PhiFiniteCheck.lean`. It took about 4600 lines. The text below is the plan from before. The statements are in [wip/phi-law-stage5.lean](wip/phi-law-stage5.lean) and elaborate against `PhiFinite.ClusterMain`, with `sorry` for the proofs. The final theorem is `short_kinks_rare`, with `shortKink_mono` and `shortKink_measurable`. The parts A, B and C do not depend on each other. Part D uses only their statements, so it can be started at the same time.

| Part | Theorems | Here | Lines |
|---|---|---|--:|
| A | `bin_ge_left`, `bin_ge_right`; `exchange`; `peak_of_cluster`, `twin_of_cluster`; `twin_of_run_left`, `twin_of_run_right`; `kink_steep`, `kink_short` | (5.2) to (5.5), (i), (ii) | 1100 to 1500 |
| B | `twin_rare`, `calm_rare` | Lemma 8(b) | 900 to 1300 |
| C | `flat_step`, `short_len_rare`; `start_rare`, `finish_rare` | Lemma 8(a), (5.6), (iv) | 1100 to 1600 |
| D | `run_left`, `run_right`, `clusters_rare`, `shortKink_mono`, `shortKink_measurable`, `short_kinks_rare` | Lemma 8(c), Corollary 10 | 900 to 1300 |
| | Sum | | 4000 to 5700 |

The row of the table above said 2500 lines. The estimate for stage 4 was 1700, and it became 4860. The new proof is shorter on paper, since Lemma B is gone, but I do not count this as a gain against the old number. Three agents take A, B and C. The first one that is ready takes D. In D `clusters_rare` and the last theorem are separate and can be given to two agents.

*What exists and is used.*

* A: `opt_le`, `next_opt`, `mid_sq`, `sq_split`, `pts_sub`, `base_real` for `exchange`. `knot_shape` for the slopes in a run and for $c_e\sqrt\delta$; stage 4 did not need it. `fin_minus`, `psum_minus`, `slope_minus` for $-W$. `insert_opt` is not enough, since more than one point is replaced. The algebra of (5.2') should be one lemma on real numbers, with $u$ of any sign. Then the left and the right run use the same lemma.
* B: `stay_side`, `stay_end`, `side_prob`, `drift_left`, `drift_right`, `cellOsc`, `cellOsc_le`, `wide_prob`, and the proof of `cell_sum` as a pattern. `cell_sum` itself has one cell and two walks. Here there are two cells and three walks, so a new version is needed. This is the main work in B. `stay_above`, `stay_below` and `opp_rare` are not needed.
* C: `walk_max`, `far_prob`, `gauss_unit` for `flat_step`. `steep_cost`, `dear_card`, `mean_price`, `pts_measurable` for `short_len_rare`. `one_side`, `stay_side`, `side_prob` for the ends. `bent_prob`, `smooth_prob` and `block_max` are not needed.
* D: `flat_clusters_rare`, `flatCount_mono`, `flatCount_measurable`, `dear_card`, `steep_cost`, `cluster_snd`, `mean_price`, `small_all`. `site_of_here` is a pattern for the sum over unit intervals.
* `long_bin` is not needed, since long bins are counted by their cost. The shift of the path in `ClusterShift` and `ClusterMove` is not needed. It is inside Lemma 9.

*Choices in the statements.*

* The sum in Corollary 10 is over triples of neighbours $(i,p,j)$ of the chain, so it has only interior knots, each one once. It is a `lintegral` of `ENNReal.ofReal`. With measurability and (2.2) this also gives the real integral.
* Events are bounded with `gaussLaw` as an outer measure. So `start_rare` can say "for some site cost", and no measurability is needed for the path-dependent site cost of $S$.
* In part D the sum on each path is bounded with the indicators of `toMeasurable gaussLaw E` for these events. They are measurable and have the same mean. Without this the `lintegral` of a sum cannot be split.
* `bin_ge_left` and `bin_ge_right` give the least distance $c_e\sqrt\delta$ of the twins. Part D needs them for `twin_rare`, and part A for the penalty.
* `twin_rare` and `calm_rare` contain no chain, no $e$ and no $S$.
* The range of the coarse points is centred at the left twin $i$. So in `twin_of_run_left` the short bin has to be at most $w$. This is a condition for $\rho_0$, which is chosen after $w$.

*Tests.* `exchange` held for $240000$ random choices of points on $60$ optimal chains, with $\delta=2^{-6},2^{-8},2^{-9}$, $e=1,0.2,0.02$, with and without random site costs, and also with steps of size $3$. The constants in `kink_steep` and `kink_short` were at most $2.2$ (claimed $1400$) and $0.31$ (claimed $3$) there. For the twins see the test after Lemma 8(b).

*Order and decisions.*

* **Stages 1 to 4 first.** (Done.) They are the least that is needed for Lemma 9, about 4100 lines. Stages 2 and 3 do not depend on each other. If stage 4 fails, only stages 1, 2, 3 and 7 keep their value, and the whole plan stops. So nothing else should be started before it, except stages 7 and 10.
* **Stage 5** is the second risk. After it Corollary 10 is available and what remains is long but of a known kind. Here one can decide again whether the full Theorem H is worth another 7000 to 10000 lines. The referee remarks that slow variation of $\sqrt r(\varphi(r)-C)$ would be enough for the best density, but that it does not save work on this route.
* **Stage 10** can be written at once with Propositions 4 and 5 as hypotheses. It fixes the two statements. It is cheap and shows that they are the right ones.
* **Stage 7** is elementary and independent. It can fill gaps at any time.
* **Stage 9** should be started only after its statements are written in Lean without proofs, in this order: *tied* with (T1) to (T4), Lemma 11(a), $\mathcal H_c$, (9.2), (9.3), 9.5(d), 9.6(b), and 9.12 as one theorem with the quantifiers in the order of the table.

*Points where existing lemmas do not fit.*

* `dens_second` assumes `card * θ² ≤ 1`. Section 7 has $\int\psi'^2=\frac{16}\rho$ on two intervals with different signs. Use `dens_mean` and `dens_sq` twice, once for each interval.
* `pin_cut` is a statement on least costs. Lemma P is new, but its proof is the one of `pin_cut`.
* `flat_prob` has a probability that does not depend on $\Lambda$. This is what the order $\gamma,N_0,\Lambda$ needs.

*The route with ground states.* The paper proof in limit-constants.md needs in Lean: Brownian motion or limits of walks on the whole line, existence and uniqueness of the ground state, the local limit (Lemma 9 there), Lemmas 10 to 14, and section 4.4 of mesh-excess.md, which is not the proof in Lean. My guess, without a plan, is 10000 to 15000 lines. It does not avoid Lemma 12, and Denisov's theorem and Bessel processes are not in Mathlib as far as I know. I did not search Mathlib for this note. So I would not take it.

## 11. What is not checked

1. *The repairs after the first report* were read by the same referee and found right, except 9.5(a). *The changes after this second reading* have been read by nobody else, except for what is now in Lean. The statements used in stages 1 to 4 are proved in Lean. For stage 5 (5.2) to (5.6), Lemma 8, Corollary 10 and the end of 9.3 are new. The referee has read them. The corrections after this report are in 9.3 (short bins at the ends) and in the constants of (5.4) and Lemma 8(a), (b). The changes of the second round are the condition (H2') with the new proof of 9.5(a), the explicit event in Lemma 2a, (2.2), and the opening, (7.0), (7.1), (7.3) and the conclusion of section 7. No human has read any of the note.
2. *Constants are named, not computed.* The order is in 9.12.
3. *Lemma P* is not in Lean. Its proof is taken from the proof of `pin_cut`, which I read line by line for this.
4. *The most technical proofs* are 9.4 to 9.10. They are written out, but their standard parts (Gaussian tails of the oscillation, the overshoot, the first odd step) are only named.
5. *Numbers.* Tested by small programs: Lemma 6, (4.1) in all parities, (4.4), Lemma 7 with the new term, (5.2) on optimal chains, Lemma 8(b), Lemma P, and the scan in (7.7). The referee tested Lemma 1 and the comparison in Lemma 2. Another agent simulated exact optimal chains up to $r=65536$, without the tax ([sim/philaw](../sim/philaw/result.txt)).
   * *Lemma 9* is supported. For $e=0$, $\rho=0.2$, $r=65536$, $|\kappa_C|\le\frac1{64}$ the number of clusters is $0.358,0.186,0.088,0.044,0.023$ for sizes up to $\frac14,\frac1{16},\frac1{64},\frac1{256},\frac1{1024}$ (errors $0.026$ to $0.005$), about like $\sqrt{d_0}$. For fixed $d_0$ it does not seem to tend to $0$ with $\sigma$ alone. The lemma does not claim this, and both uses, in 9.3 and in Corollary 10, let $d_0\to0$ too. For opposite signs the data do not exclude a decrease like $\frac1{\log(1/d_0)}$. The runs with $e=0.2$, $\rho=0.1$ are inconclusive.
   * *Corollary 10* converges slowly. At $r=65536$, $e=0$ the knots with a bin shorter than $\frac1{32}$ still carry $0.066$ of $\beta=0.171$, and for fixed $\rho_0\le\frac1{32}$ the value of $\mathcal M(\rho_0)$ was still rising with $r$, within the errors.
   * *Proposition 4* is not confirmed by the numbers. $D(r)$ is $0.71$ to $0.78$ of the formula with $\beta(r)$, with no visible trend to $1$ up to $r=32768$. The slow Corollary 10 may explain this, since knots with bins of a few $\sqrt\delta$ count in $\beta$ and gain less. This is not shown. The extrapolated value $\beta=0.129$ of limit-constants.md gives $0.044$, in agreement with the last two values of $D$, $0.046\,(0.004)$ and $0.042\,(0.003)$.

## 12. The routes in the question

* *(a) Rigidity as uniqueness in both halves.* This works, but for the slopes and not for the curves. Closeness of the curves (the form (R) in section 15.2 of limit-constants.md) does not control the kinks: two close knots with opposite kinks change the curve very little and the sum of the kinks by a constant. The total variation at a fixed scale does not see such pairs. Corollary 10 shows that they are rare. (R) itself is not needed.
* *(b) Density of isolated kinks with a chain on a fixed coarse mesh.* I first tried to compare the chain of $r$ with the chain on a fixed mesh $\frac1{r_0}$. It fails. The coarse chain has excess of order $r_0^{-1/2}$. So a knot that splits a coarse bin into $\alpha$ and $\beta$ is only known to have $\alpha\beta\le Kr_0^{-1/4}$ by `inner_knot`, while the coarse bins may be as short as $\frac1{r_0}$. Two chains that both have excess tending to $0$ are needed.
* *(c) An inequality between two values of $r$.* This is the form of the proof: $D(r)$ and $D(r')$. The unknown $\beta$ cancels as in section 6.1 of limit-constants.md.
* *Subadditivity.* I found none. $\sqrt r(\varphi(r)-C)$ is not known to be monotone along $r,4r,\dots$, and the errors of a direct comparison are of order one for neighbouring scales.
* *First moment for all bad knots.* It fails for flat isolated clusters: the count is $K_\rho$ and does not tend to $0$. It also fails for the end points of accumulations of knots. These are typical and flat. They have to be allowed, and in 9.3 the penalty makes their contribution small.
* *A forbidden length $B\sqrt\delta$ in place of the penalty.* The price is $B\sqrt\delta$ times the number of flat isolated pairs. So it needs Lemma 9 again.
* *Only the lower half.* Without Lemma 9 the windows give $\liminf D(r)\ge2\sqrt{1/2}\,\gamma_2\liminf\beta^{\rm good}$, where only good knots are counted. This is no limit.
