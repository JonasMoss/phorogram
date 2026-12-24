# The limit of $\sqrt r(\varphi(r)-C)$ with finite Gaussian chains only

**Status.** Paper proof, written by one agent. All steps are written out. A referee, another agent, read the version of commit 8b44185 completely ([report](../reviews/phi-law-referee.md)): the route is right, there is no circle in the constants, and four statements were false as written. These (E1 to E4 there) and the smaller points E5 to E11 are repaired. The same referee then read the version of commit 84d468c. This second reading confirmed the repairs, found one new error, in 9.5(a), and named eleven points that were missing for Lean in stages 1 to 4. All of this is put in here. Stages 1 to 4, up to Lemma 9, are now proved in Lean (section 10). After that (5.2) to (5.6), Lemma 8 and Corollary 10 were written anew for stage 5. This repairs one gap, a run of short bins at an end of $[0,\ell]$, and removes the old Lemma B. The same referee read the new version ([report](../reviews/phi-law-stage5-referee.md)) and found no error in the proof of Corollary 10, one gap in 9.3 and some missing constants. These are repaired. **All ten stages are now proved in Lean**, with the axioms propext, Classical.choice and Quot.sound only: `phi_limit` and `lawC_pos` in [LawFinal.lean](../lean/PhiFinite/LawFinal.lean), and $c_H=2\gamma\beta$ in `lawC_eq_zeta` ([ConstZeta.lean](../lean/PhiFinite/ConstZeta.lean)), check with `oracle/lean/PhiFiniteCheck.lean`. Section 9 replaces the earlier proof of Proposition 4 (commit 4211ecc) by a shorter one. The same referee read it and the statements of stages 8 and 9 ([report](../reviews/phi-law-stages-6-7-10-referee.md)). They found no false statement, one condition missing in Lean and two small gaps in the text. These are repaired. No human has read any of the note. The statements in Lean do not depend on that, but the text may still differ from the Lean proof in details. Constants are named, not computed. Their order is in 9.12, and section 11 lists what I did not check. The result was the last hypothesis of the Lean project, `ScoreWeight.PhiLaw`.

**Statement.** There is $c_H>0$ with $\sqrt r\,(\varphi(r)-C)\to c_H$ as $r\to\infty$ over the real numbers.

**Answer to the question.** I found no obstruction. The proof below uses no ground state, no Brownian motion on the line, no Bessel process and no value of $c_H$. The two price trick is replaced by a comparison of $r$ and $2r$. The unknown density $\beta$ cancels, because two nearly optimal chains have nearly the same total variation of the slope. The proof is not short. In Lean it takes about 32600 lines (section 10). The hardest part is Lemma 9, a finite form of Lemma 12 of [limit-constants.md](limit-constants.md). It is needed for the bound of $D(r)$ from above, and for the comparison of the kinks.

## 1. The five ideas

1. *One halving at a time.* Let $D(r)=\sqrt r(\varphi(r)-\varphi(2r))$. It is enough that $D(r)$ converges. Fine and coarse mesh differ only in the odd points, so the lost height at a knot is one normal step.
2. *The local constant is an alternating series.* The mean of (maximum of a walk) minus (maximum over even times) tends to $\gamma_2=\frac1{\sqrt{2\pi}}\sum_{k\ge1}\frac{(-1)^{k+1}}{\sqrt k}=0.2413$. The same holds for a walk with a fixed end, by the same formula. So no law of the path near a maximum is needed.
3. *Independence by windows.* Cut the line into windows of $N$ fine cells, $N$ fixed. Given the path outside one window and the increment over it, the inside is a Gaussian bridge. The least cost of a knot in the window is a concave function of its height, and this function is fixed by the outside. For each size $u$ there is one level from which on the kink is larger than $u$. After its first passage of this level the bridge starts afresh. The integral over $u$ gives the kink times $\gamma_2$. So the kink and the missed height need not be independent, and no uniqueness of the chain is needed.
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

**The good knots.** A knot $p$ is *good* if both bins are at least $\rho$, $\sigma\le|\kappa_p|\le U$, and $|s|,|s'|,\lambda_p\le Y$. The *mass* of a set of knots is $\mathbb E\sum\lambda_p/\ell$. The total mass is at most $2$. The mass of the knots with a slope or $\lambda$ above $Y$ is at most $KY^{-1}$, from the bound for $\mathbb EF$. The order of all constants is in 9.12.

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

Let $H$ be a number of cells of the common mesh of both chains, with $H$ cells of length $r_1$ together. For a chain $\pi$ let $m_k(\pi)$ be the mean slope on the $k$th interval of length $r_1$, and $T(\pi)=\sum_k|m_{k+1}-m_k|$.

**Step 1.** $0\le\sum_p|\kappa_p|-T(\pi)\le\sum_p|\kappa_p|1\{p\text{ has a bin shorter than }3r_1\}$. *Proof.* $T$ is at most the total variation of the slope. A knot whose bins are both at least $3r_1$ is the only knot in three intervals around it. It contributes $|\kappa_p|$ to $T$. So by Corollary 10 the means differ by at most $(\omega(3r_1)+o(1))\ell$.

**Pins.** Lengths are real, $\gamma\le\frac1{64}$, $\delta$ is small against $\gamma$. A coarse point $c$ is *flat up to $\Lambda$* if $|W(x)-W(c)|\le\gamma$ for $|x-c|\le2$ and $|W(x)-W(c)|\le\frac{|x-c|^2}{32}$ for $2\le|x-c|\le\Lambda$. This is `FlatAt`.

**Lemma P (`pin_replace`).** Let $\pi$ be any partition of $[s,m]$, and let $G\delta\in[\frac\gamma2,\gamma]$ with $s+G\delta\le c\le m-G\delta$. Let $p\le c-G\delta$ be the largest knot of $\pi$ up to $c-G\delta$, and $q\ge c+G\delta$ the least knot from there on. Suppose that $c$ satisfies the flatness condition for all $x\in[p,q]$. Let $R_c\pi$ be the partition with the knots of $\pi$ in $[s,p]\cup[q,m]$, the knot $c$, a coarse point next to the middle of $[p,c]$ if $c-p\ge2$, and one next to the middle of $[c,q]$ if $q-c\ge2$. Then
$$F(R_c\pi)\le F(\pi)+6\gamma .$$
$R_c\pi$ has the same bins as $\pi$ outside $[p,q]$, and its bins in $[p,q]$ are at least $\frac\gamma2$ long.

*Proof.* This is the proof of `pin_cut` with $\eta=0$. By `old_cost` $\pi$ costs at least $\frac{(c-p-G\delta)^3+(q-c-G\delta)^3}{12}$ on $[p,q]$. The new bins on the left cost at most $2\gamma+\frac{(c-p)^3}{12}$ if $c-p\le2$ and at most $\frac3{100}(c-p)^3$ if not (the bins in the proof of `left_cost`; `two_bins` allows the halves to differ by $\frac1{64}$, so the middle point may be coarse). By `side_compare` with $\kappa=0$ this is at most $\frac{(c-p-G\delta)^3}{12}+3\gamma$. The right side is the same. $\square$

The plain insertion of $c$ into $\pi$ does not have this property. If $\pi$ has a knot $c+\delta$ with $W(c+\delta)-W(c)=\sqrt\delta$, the bin $[c,c+\delta]$ costs $1$. In 6000 random tests at $\delta=2^{-8}$ the rise of $F$ under $R_c$ was at most $2.6\gamma$. The referee found $4.0\gamma$ in $144262$ cases.

*Use.* Take blocks of length $l$. Each has $N_0$ candidates for a pin near each end, in disjoint neighbourhoods of radius $\Lambda$. With probability at least $1-2(1-p(\gamma))^{N_0}$ a block has pins $P$ and $Q$, which are flat up to $\Lambda$ (`flat_prob`, `no_pin`), and $p(\gamma)$ does not depend on $\Lambda$. They do not depend on the path between the zones of the candidates (`pick_shift`).

**Step 2 (`slopes_agree`).** *For all $\vartheta,r_1,A$ there are $x,\delta_0,\ell_0$ with the following property. Let $\pi,\pi'$ be two partitions of a mesh $\delta\le\delta_0$ that are functions of the path, with mean cost at most $A\ell$ and mean excess over the least cost at most $x\ell$. Then $\mathbb E\sum_k|m_k(\pi)-m_k(\pi')|\le\vartheta\ell$ for $\ell\ge\ell_0$.* Nothing else is asked of $\pi$ and $\pi'$.

*Proof.* A block is good if it has pins and no bin of $\pi$ or $\pi'$ longer than $\frac\Lambda2$ meets it. The blocks with a long bin are counted by the cost of the long bins: their number is at most $K\bigl(\frac1{\Lambda^2l}+\frac1{\Lambda^3}\bigr)(F(\pi)+F(\pi'))$ (`long_blocks`). Put the pins of all good blocks into $\pi$ by Lemma P. The replaced parts are disjoint, and the slopes farther than $\Lambda$ from the pins do not change. The excess of $\pi$ on the intervals $[P,Q]$ is in sum at most the whole excess plus $12\gamma$ for each block. The same holds for $\pi'$. By `slope_compare` with $\pm t$, for an interval $k$ of a good block outside the zones
$$2tr_1|m_k(\pi)-m_k(\pi')|\le{\rm second}_k(t)+z_B(\pi)+z_B(\pi'),$$
where $z_B$ is the excess on $[P,Q]$. The mean of ${\rm second}_k(t)$ is at most $Ct^2$ (`second_mean`). On all other intervals use $|s|\le\tau s^2+\frac1{4\tau}$. Their share is at most $\frac{KN_0\Lambda}l+2(1-p(\gamma))^{N_0}+K_A(\ldots)$ from the count of the long bins. The order is $t,\tau,\gamma,N_0,\Lambda$, $l$ of order $\Lambda^2$, $x$, $\delta$. $\square$

**Step 3.** For the chains of $r$ and $r'$ the excess is small. By `chain_mean` $\mathbb EV(S)\le(C+\varepsilon)\ell$ for every $S$, small $\delta$ and large $\ell$. The new chain in this proof is one on a fixed coarse mesh, so the price in Lemma 1 is not needed. And $\frac1\ell\mathbb E\min F\ge C$ on every mesh.

The two chains are partitions of a common mesh. $r_1$ is a multiple of the width of this mesh, and need not be one of $\delta$ or $\delta'$. Choose $r_1$ in Step 1, then $\delta$ in Step 2. This proves Proposition 5. $\square$

*In Lean* this section is proved: `pin_replace`, `slopes_agree`, `chain_mean`, `kinks_agree`. The long bins are counted by their cost, so Lemma 2a and the words *nearly optimal* and *clean* of the earlier version are not needed here.

## 9. Proof of Proposition 4

*This section is new.* The earlier version is in commit 4211ecc. The referee has read both. The idea is the same, but nine of its notions are gone. 9.13 lists them. The statements are in [wip/phi-law-stage8.lean](wip/phi-law-stage8.lean) and [wip/phi-law-stage9.lean](wip/phi-law-stage9.lean), and the Lean names are given below.

**9.1 Interpolation.** Let $f(\theta)=\mathbb EV(S_\theta)$ and $G_c(S)=V(S\cup c)-V(S\setminus c)\ge0$. $f$ is a polynomial and $f'(\theta)=\sum_c\mathbb EG_c(S_\theta)$ (`winMean_deriv`). By Lemma 1 $\frac{f(1)-f(0)}\ell$ is $\varphi(r)-\varphi(2r)$ up to $6\sqrt{e\delta}+o_\ell(1)$ (`dgap_cost`). A quantity with the index $c$ that does not depend on whether $c\in S$ is independent of this event. So
$$f'(\theta)=\frac1{1-\theta}\,\mathbb E\sum_{c\notin S_\theta}G_c=\frac1\theta\,\mathbb E\sum_{c\in S_\theta}G_c .$$
The first form is used from above, with the one chain $P(S)=P(S\setminus c)$. The second is used from below, with $P(S)=P(S\cup c)$. The factors are harmless, because $\theta_0\le\theta\le1-\theta_0$ and $\theta_0$ is chosen before $e$. See 9.4.

**9.2 Rounding (`round_set`).** *Let $S,A$ be sets of odd points. Then on every path*
$$V(S\cup A)\le V(S)+\sum_{p\in P(S)\cap A}(K R_p+K_eE_p),\quad R_p=\sqrt\delta|\kappa_p||g_{p-1}|+\delta g_{p-1}^2\bigl(\tfrac1L+\tfrac1{L'}\bigr),\quad E_p=\delta\bigl(\lambda_p+\lambda_p^3+Ls^2+L's'^2\bigr).\tag{9.1}$$
*Proof.* Move all knots of $P(S)$ in $A$ one step to the left. By (2.1) there is no new tax. The change of the squares is that of Lemma 4 of mesh-upper.md, and every term belongs to one knot. The first two terms there give $R_p$. The others are at most $E_p$, up to $K_e$: $\delta|\kappa||s+s'|$, since $|\kappa|\le\frac32\lambda$ and $\lambda|s|\le K(\lambda+\lambda^3+Ls^2+L's'^2)$ (use the longer bin for the slope); $\frac{\delta^2s^2}L$ and the change of the penalty $\frac{2e\delta^2}{L^2}$, since $LL'\ge\frac12\sqrt{e\delta}$; the cubes $\delta\lambda^2$; and the change of the lengths in the tax, $\sqrt{e\delta}\,\delta$ for each knot, since $\lambda_p\ge c_e\delta^{1/4}$. $\square$

$\sum_pE_p\le K\delta(\ell+V)$ is $o(\sqrt\delta)\,\ell$ in the mean. By Lemma 1 $R_p\le K_e\sqrt\delta\lambda_p(1+g_{p-1}^2)$, and by Lemma 2 a set of knots of mass $\mu$ gives at most $K_e\sqrt{\mu\delta}\,\ell$. With $A=c$ this bounds $G_c$, and with a random union of windows it is used in 9.4. (Test with 157 optimal chains with $M\le400$, $\delta$ from $2^{-3}$ to $2^{-7}$, also with large steps: the rise was at most $4\sum R_p$.)

**9.3 Bad knots give little.** *The knots of $P(S)$ that are not good give at most $\zeta\sqrt\delta\,\ell$ in (9.1), for large $Y$, then small $\rho$ and $\sigma$, then small $\delta$.* Cases, with the bins $n\le n'$:

* A slope or $\lambda_p$ above $Y$: small mass.
* $n'<\rho_1$: small mass by Lemma 8(a).
* From here on $n'\ge\rho_1$. By Lemma 2 $\sum(1+g_{p-1}^2)$ over these knots is at most $\frac{K_e}{\rho_1}$ per unit length.
* $|\kappa_p|\le\sigma_1$, first term: at most $\frac{K_e\sigma_1}{\rho_1}$.
* $n<\rho$ and $|\kappa_p|\ge\sigma_1$: their number is at most $\frac{\mathcal M(\rho)}{\sigma_1}$, and $\lambda_p\le Y$. So the mass is small by Corollary 10.
* *The second term.* If $n\ge B_1\sqrt\delta$ it is at most $\frac{2\sqrt\delta}{B_1}g^2$, in total $\frac{K_e}{B_1\rho_1}\sqrt\delta$. Let $n<B_1\sqrt\delta$, and let $n_2$ be the bin behind the short bin. If $n_2\le\rho_4$, then $n\ge\frac{\sqrt{e\delta}}{2\rho_4}$ by Lemma 1, and the term is at most $\frac{K\rho_4}{\sqrt e}\sqrt\delta g^2$, in total $\frac{K_e\rho_4}{\rho_1}\sqrt\delta$. If the short bin is $[0,p]$ or $[p,\ell]$, there is no bin $n_2$. There are at most two such knots on each path, with $\lambda_p\le Y$. So their mass is at most $\frac{2Y}\ell$, and $\ell$ is chosen last (row 15 of 9.12). For all $\ell\ge1$ one can use the estimate in (iv) of Corollary 10 instead: for small $\delta$ their mean number is at most $2\varepsilon_3$. If $n_2>\rho_4$, then the two knots are an isolated cluster at threshold $\min(\rho_1,\rho_4)$, of size less than $B_1\sqrt\delta$. Their slopes on the far side may be above $Y$. Lemma 8(c) has no condition on the slopes. So their number is at most $\varepsilon$ as soon as $B_1\sqrt\delta$ is at most the $d$ there.

The order is $\zeta,Y,\rho_1,(\sigma_1,B_1),\rho_4,\rho,\sigma$ with $\sigma\le\min(\sigma_1,\zeta\rho)$. A shorter way: take $\rho_4$ small and then $B_1=\frac{\sqrt e}{2\rho_4}$. If $n_2\le\rho_4$, Lemma 1 gives $n\ge\frac{\sqrt{e\delta}}{2\rho_4}=B_1\sqrt\delta$. So the case $n<B_1\sqrt\delta$, $n_2\le\rho_4$ does not occur. $B_1$ is still large against $\frac{K_e}{\zeta\rho_1}$ if $\rho_4$ is small, and the order becomes $\zeta,Y,\rho_1,\sigma_1,\rho_4,B_1,\rho,\sigma$. So Lemma 8(c), and with it Lemma 9, is used twice, here and in Corollary 10.

In Lean this is `bad_round`. It needs large $\ell$, for the bins at the ends. In the definition of a good knot also ask $|\kappa_p|\le U$. A larger kink has $\lambda_p\ge\frac23U$, so this is a case of the first line. The statement stays true for smaller $\rho,\sigma$ and larger $U,Y$, since then more knots are good (`good_mono`).

**9.4 The ends of $[0,1]$, and the tax.** *For every $e$ and $\epsilon$ there is $\theta_0$ with $f(\theta_0)-f(0)\le\epsilon\sqrt\delta\,\ell$ and $f(1)-f(1-\theta_0)\le\epsilon\sqrt\delta\,\ell$* (`ends_small`). *Proof.* First: round the knots of $P(\emptyset)$ in the windows of $S_{\theta_0}$. $S$ is independent of $P(\emptyset)$, so these knots have mass at most $2\theta_0$, and (9.1) gives $K_e\sqrt{\delta\theta_0}\,\ell$. Second: round the knots of $P(S)$, $S=S_{1-\theta_0}$, in the windows that are not in $S$. The knots that are not good give at most $\frac\epsilon2\sqrt\delta\,\ell$ by 9.3. By (6.1), for fixed $S$ and the fixed set $A$ of the points of the windows not in $S$, the good knots in $A$ have number at most $K\delta|A|$. In the mean this is at most $K\theta_0\ell$, and $\lambda_p\le Y$. $\square$

Here $\theta_0$ depends on $e$. But the tax gives in 9.11 the error $\frac{2\sqrt e}{\theta_0}\sqrt\delta\,\ell$. This looks like a circle. It is none, because of the price in Lemma 1. Write $f_e$ for $f$ with the factor $e$. For $e\le e_0$ and every $\theta$
$$f_e(\theta)\le f_{e_0}(\theta)\le f_e(\theta)+6\sqrt{e_0\delta}\,\ell+\tfrac{e_0\delta}\ell .$$
So take $e_0=c\epsilon^2$, then $\theta_0$ for this $e_0$. *Then both bounds hold with $2\epsilon$ for all $e\le e_0$ with the same $\theta_0$* (`ends_small_all`). $f$ increases, so $\theta_0$ may be made smaller. We also take $\theta_0\le\epsilon$, for the integral of $\beta$ over the ends in 9.11. After this choose $e\le c(\epsilon\theta_0)^2$. This replaces the packing of the earlier version.

**9.5 Lines and levels.** Fix $c=[a,b]$, $b=a+N\delta$, and $S$. *The outside* is the path outside $c$, the last step $g_{b-1}$ and the end $X_{n_1}$, $n_1=N-1$. Here $X_j=\delta^{-1/2}(W(a+j\delta)-W(a))$, $0\le j\le n_1$. Given the outside, $X$ is a bridge (`window_fresh`). Let $M$ and $M^e$ be the maxima of $X_j$ over all $j$ and over even $j$. The path is *quiet* at $c$ if all steps at distance at most $2Y+1$ are at most $\delta^{-1/16}$. This fails with probability at most $\delta^4$, while there are $\frac\ell{N\delta}$ windows. So quiet may always be assumed, and there is no constant $A$ for calm insides.

*Mild knots.* A knot $p$ of a chain in the open window is *mild* if both bins are at least $\rho$, and $\lambda_p,|s|,|s'|\le Y$, and $\kappa_p>0$. Negative kinks are those of $-W$, which has the same chains and the same law. So everything below is stated for positive kinks.

*Lines.* Take outer knots $i<a$ and $j\ge b$ with $a-i$, $j-a$ in $[\frac\rho2,2Y]$, with slopes of the chords to $a$ at most $2Y$, and with a positive kink $\kappa_{ij}=\frac{W(j)-W(a)}{j-a}-\frac{W(a)-W(i)}{a-i}$. Let $\alpha_{ij}$ be the least $F_*$ of a chain with the neighbours $i,a,j$, without the tax of $a$, and
$$l_{ij}(x)=\alpha_{ij}-2\sqrt\delta\,\kappa_{ij}x .$$
On a quiet path the chain with the neighbours $i,p,j$, $p\in c$, costs $l_{ij}(X_p)$ plus the tax of $p$, up to $K_{\rho,Y,N}\delta^{7/8}$. For the squares are $l_{ij}$ plus $\delta X_p^2(\frac1L+\frac1{L'})$, and the change of the place costs $K_{\rho,Y}N\delta$. The square $\delta X_p^2(\frac1L+\frac1{L'})$ that the line leaves out is typically of order $\frac{N\delta}\rho$. It is small against $\sqrt\delta$ only if $\delta$ is small against $\rho^2N^{-2}$. So $\delta$ has to be chosen after $\rho$ and $N$. All steps do this. For meshes that can be simulated the lines are too cheap, and one has to use the exact costs. The tax is at most $5Y\sqrt{e\delta}$. Let $a_c$ be the least $F_*$ of the chains without a knot in the open window. $l_{ij}$ and $a_c$ are functions of the outside, and they do not depend on whether $c\in S$.

*The level.* $\Phi(x)=\min(a_c,\min_{i,j}l_{ij}(x))$ is concave and does not increase. For $u>0$ let $m_u\ge0$ be the least height from which on the slope of $\Phi$ is steeper than $-2\sqrt\delta u$. Exactly: $m_u$ is the least $x\ge0$ for which some line with $\kappa_{ij}>u$ is at $x$ at most $a_c$ and at most all lines with $\kappa_{ij}\le u$. If there is none, $m_u=\frac1\delta$, which no quiet path reaches. This is `lev`. $m_u$ is a function of the outside, increasing in $u$ (`lev_bend`, `lev_win`). The window *passes* $u$ if $M>m_u$. It is *firm* at $u$ if $M^e>m_u+h$.

The reason for this definition: the gain of the better height is $\Phi(M^e)-\Phi(M)=2\sqrt\delta\int_{M^e}^M\kappa(x)\,dx$, where $\kappa(x)$ is the kink of the least line at $x$. And $\kappa(x)=\int1\{x>m_u\}\,du$. So
$$\Phi(M^e)-\Phi(M)=2\sqrt\delta\int_0^\infty\bigl[(M\vee m_u)-(M^e\vee m_u)\bigr]\,du ,\tag{9.2}$$
and for each fixed $u$ Lemma 7 applies, with the fixed level $m_u$. The mean is $2\sqrt\delta\gamma_2\int\mathbb P(M>m_u)\,du$, and this is $2\sqrt\delta\gamma_2$ times the mean of the kink that is really used. So the kink need not be a function of the outside, and ties need not be excluded. In the proof only (9.3) to (9.5) are used, not (9.2) itself.

**9.6 One window on one path.** Let $\sigma_0<U$ be the smallest and the largest $u$, and $x$ a small number. $h\ge h_0(e,\rho,Y,\sigma_0,x)$ is a fixed height. $\delta$ is small against all of them and against $N$, and the path is quiet.

(a) *Moving the knot* (`move_even`, `move_fine`). *If $c\notin S$ and $p$ is a mild knot of $P(S)$ in $c$, and if $c\in S$ and $p$ is a mild knot of $P(S)$ in $c$, then*
$$G_c\le2\sqrt\delta\,\kappa_pD+\sqrt{e\delta}\,\lambda_p+\varepsilon'\sqrt\delta,\qquad G_c\ge2\sqrt\delta\,\kappa_pD-\sqrt{e\delta}\,\lambda_p-\varepsilon'\sqrt\delta ,\qquad D=M-M^e .\tag{9.3}$$
*Proof.* Keep the outer knots, and move $p$ to the highest even point, or to the highest point. The height changes by at most $M^e-X_p$ with $X_p\le M$, or by $M-X_p$ with $X_p\le M^e$. $\square$ The tax is the one at $p$ itself. So it adds up to at most $2\sqrt{e\delta}\,\ell$, whatever the number of windows is.

(b) *Level and kink* (`LevelKnot`). *Let $p$ be a mild knot of $P(S)$ in $c$. If $\sigma_0<u\le(1-x)\kappa_p$, then $m_u\le M+h$. If the window is firm at $u$, then $\kappa_p\ge(1-x)u$.* *Proof.* Let $l_p$ be the line of the outer knots of $p$. Let $M'=M$ if $c\notin S$, and $M'=M^e$ if $c\in S$. The chain with the least line at $M'$ and its knot at this point is allowed. So with $\eta=6Y\sqrt{e\delta}$ and small $\delta$
$$l_p(M')\le l_p(X_p)\le V(S)+\tfrac\eta6\le\Phi(M')+\eta .$$
First claim: at $M'+h$ a line or constant with kink $\kappa'\le u$ is higher than $l_p$, since $l'(M'+h)-l_p(M'+h)\ge-\eta+2\sqrt\delta(\kappa_p-\kappa')h>0$ if $h>\frac{3Y\sqrt e}{x\sigma_0}$. So the least line at $M'+h$ has a kink above $u$. Second claim: suppose $\kappa_p\le u$. At $m_u$ some line $l$ with $\kappa_l>u$ satisfies $l(m_u)\le l_p(m_u)$, and $M'\ge m_u+h$. So $\Phi(M')\le l_p(M')-2\sqrt\delta(\kappa_l-\kappa_p)h$, hence $u-\kappa_p\le\frac{3Y\sqrt e}h\le x\sigma_0$. This needs $l_p$ among the lines. If $\kappa_p$ is tiny, the kink of $l_p$ at the place $a$ can be $\le0$, and then it is not among them. In this case move $p$ to $a$. The new chain has no knot in the open window, so $a_c\le l_p(0)+5Y\sqrt{e\delta}+o(\sqrt\delta)$, and $l_p(0)\le l_p(M')+o(\sqrt\delta)$. But $l_p(M')\le l(M')+\eta\le a_c-2\sqrt\delta\sigma_0h+\eta$. This is impossible for $h>\frac{6Y\sqrt e}{\sigma_0}$. In the first claim this case does not occur, since there $\kappa_p>\sigma_0$. $\square$ Only the concavity of $\Phi$ was used. This is a comparison of slopes at $M'$ and $M'\pm h$.

*A shorter proof of (b).* Since $p\notin S$, the point $p$ itself is an allowed place for all the other lines. So $V(S)\le l'(X_p)+4Y\sqrt{e\delta}+o(\sqrt\delta)$ for every line $l'$, and $l_p(X_p)\le V(S)+o(\sqrt\delta)$. $M'$ and its two cases are not needed. First claim: compare at the height $M+h$ directly, from $X_p\le M$. There $l_p$ is at most $a_c$, and at most every line with $\kappa'\le u$, since $(\kappa_p-\kappa')(M+h-X_p)\ge(x\sigma_0-o(1))h$. So $m_u\le M+h$. Second claim: take the higher of $p$ and the highest even point as the place. The repair for $\kappa\le0$ at $a$ stays. The level need not be attained, heights just above it suffice. $h_0=\frac{8Y\sqrt e+5}{x\sigma_0}+1$ works.

(c) *A path that comes close to the level is under a wedge* (`LevelUnder`). *There are $K,w$, which may depend on $h$ but not on $N$, with: if $m_u<M+h+2$ for some $u\in(\sigma_0,U)$, then for all coarse $t$ outside the open window at distance at most $w$ from it*
$$W(t)\le W(a)+\sqrt\delta M+K\bigl(\sqrt\delta+{\rm dist}(t,c)\bigr) ,\tag{9.4}$$
*and $c$ has distance at least $w$ from $0$ and $\ell$.* *Proof.* Some line with $\kappa_{ij}>u$ has $l_{ij}(M)\le a_c+K_h\sqrt\delta$. Put its knot at $t$. The new chain has no knot in the open window, so it costs at least $a_c$. Compute as in (5.3), with $\kappa_{ij}\ge\sigma_0$. The steps are small, since the path is quiet. In more detail: with $Z=\sqrt\delta X_t$, $H=\sqrt\delta M$ and $D=\delta|t-a|$ the comparison gives $2\sigma_0(Z-H)\le C_h\sqrt\delta+k(Z^2+D)$, with $k$ depending on $\rho,Y$ only. So $Z-H$ is at most $K(\sqrt\delta+\delta\,{\rm dist})$, or at least $\frac{\sigma_0}{2k}$. Go from the window to $t$ in steps of two cells. The path starts low ($Z\le H$ at $a$, and $Z=o(1)$ at $a+N$). Two steps change $Z$ by at most $2\delta^{7/16}<\frac{\sigma_0}{4k}$. So the second case never occurs if $Kw\le\frac{\sigma_0}{8k}$. Here $K=\frac{C_h+3k}{\sigma_0}$, so $w$ depends on $h$ and not on $N$. $\square$ Call this event $\mathcal U_c$. It does not mention $u$, the chains or $S$.

(d) *Firm windows* (`FirmChain`, `firm_apart`). *Let $c$ be firm at some $u\in(\sigma_0,U)$. Then $P(S)$ has a knot in the open window. If $\lambda\le Y$ for all its knots there, then there is a chain $Q$, allowed for $S$, with $F_*(Q)\le V(S)+\gamma$, with one knot in the window and both bins there at least $\frac\rho4$, and its kink is at least $v-\sigma'$ for every $v$ at which $c$ is firm. Two windows that are firm for the same $S$ and path have distance at least $\frac\rho4$.* *Proof.* The least line $l$ at $M^e$ has $\kappa_l\ge v$ for all these $v$, and $l(M^e)\le l(m_u)-2\sqrt\delta\sigma_0h\le a_c-2\sqrt\delta\sigma_0h$. The chain $Q$ of this line, with its knot at the highest even point, is allowed and costs at most $a_c-2\sqrt\delta\sigma_0h+6Y\sqrt{e\delta}<a_c$. This is the first claim. For the second we need $a_c\le V(S)+\gamma$. For small $\delta$ the chain $P(S)$ has only one knot $p$ in $c$, since a bin of length at most $N\delta$ has a neighbour of length at least $\frac{\sqrt e}{2N\sqrt\delta}>Y$. Its bins are at least $\frac{\sqrt{e\delta}}{2Y}$. Move it to $a$. This costs at most $2\sqrt\delta|\kappa_p||X_p|+2\delta X_p^2(\frac1L+\frac1{L'})$, at most $|\kappa_p||s+s'|N\delta$ with $|s|\le\delta^{-1/2-1/16}$, and the taxes. All this tends to $0$. Last claim: if $c'$ is closer, the chain $Q$ of $c'$ has no knot in $c$. So $a_c\le F_*(Q)<a_{c'}$. By symmetry $a_{c'}<a_c$. $\square$

**9.7 The mean over the inside.** Everything is counted by the event $\mathcal U_c$.

(a) **One count (`under_count`).** *Let $F\ge0$ be a function of the steps in $c$. Then*
$$\mathbb E[F;\mathcal U_c]\le K_1\delta\,\mathbb E\bigl[F\,(1+M)(1+(M-X_N)^+)\bigr] ,$$
*where $X_N$ belongs to $b$. $K_1$ depends on $K,w$ only.* *Proof.* The path to the left of $a$, that to the right of $b$ and the steps in $c$ are independent. By (4.3) for the coarse points, given the inside, the two outer paths stay under their lines with probability at most $\frac{K(1+M)}{\sqrt J}$ and $\frac{K(1+(M-X_N)^+)}{\sqrt J}$, with $J$ of order $\frac w\delta$. $\square$ For $F=1$ this is $K_1N\delta$. So the number of windows in $\mathcal U$ is at most $K_1$ per unit length. No bridge and no (4.3') is needed.

(b) **One level (`level_err`).** *Let $m\ge0$ be a function of the outside such that on quiet paths $m<M+h+2$ implies $\mathcal U_c$. For every $x>0$ there is $T$, which depends on $x$ only, and for every $y>0$ there is $N_0(y,h,K,w)$ such that for $N\ge N_0$ and small $\delta$ the following numbers are at most $yN\delta$:*

1. $\bigl|\mathbb E[(M\vee m)-(M^e\vee m)]-\gamma_2\mathbb P(M>m)\bigr|$;
2. $\mathbb P(\mathcal N)$ *and* $\mathbb E[D;\mathcal N]$ *for the event* $\mathcal N=\{m\le M+h,\ M^e\le m+h\}$;
3. $\mathbb E[D;\,M^e>m+h,\,D>T]-x\,\mathbb P(M>m)$.

*Proof.* On paths that are not quiet use the second moments (`passErr_sq`, `loss_sq`). They have probability at most $\delta^4$. This closes a gap: the earlier version did not treat the error of Lemma 7 on insides that are not calm. Let $\tau$ be the first passage of $m$, $n=n_1-\tau$, $y'=X_{n_1}-X_\tau$. The error in Lemma 7 is $q=\frac{1+|y'|/\sqrt n}{\sqrt n}$. Let $\Omega$ be the oscillation of $X$ in the window, $\Omega_\eta$ that over the last $\eta N+1$ steps, and $Z=\sup_k\frac1k|X_{n_1}-X_{n_1-k}|$, which has bounded moments. If $n>\eta N$, then $q\le\frac{1+\Omega/\sqrt{\eta N}}{\sqrt{\eta N}}$. If $n\le\eta N$, then $q\le1+Z$, and the highest point is among the last steps, so $M-X_N\le\Omega_\eta$. By (a) and the inequality of Cauchy and Schwarz
$$\mathbb E[q;\,M>m]\le K_1N\delta\bigl(\tfrac1{\eta\sqrt N}+\sqrt\eta\bigr)+\text{(not quiet)} .$$
With $\eta=N^{-1/3}$ this is $K_1N\delta\cdot N^{-1/6}$. The overshoot for $\tau=n_1$ is treated in the same way. This proves 1. *For 2.* Let $m>h+1$. Then $m'=m-h-1>0$ is passed, and $M^e\le m'+2h+1$. So Lemma 7 with the level $m'$ gives $K(1+h)\mathbb E[q;M>m']$. Let $m\le h+1$ and $M\le m$. Then $M\le h+1$, and (a) with $F=1\{M\le h+1\}$ gives at most $K_h\delta\,\mathbb P(F)^{1/2}N^{1/2}\le K_1\delta N^{1/4}$ by (4.3). Let $m\le h+1$ and $M>m$. Then Lemma 7 applies with $m$ itself. The second number follows from the first with Cauchy and Schwarz, since $D$ is at most the largest step and $\mathbb E[D^2;\mathcal U_c]\le K_1N\delta\cdot N^{1/16}$. *For 3.* There $D=(M\vee m)-(M^e\vee m)$, and $\tau<n_1$ because $n_1$ is odd. For $|y'|\le n$ use (4.4) after $\tau$ (`pass_tail`). For $|y'|>n$ the mean of $D$ is at most $K\frac{|y'|}n\le KZ$ (`pass_steep`). If $n\le\eta N$, this is as in 1. If $n>\eta N$, then $\Omega>\frac{\eta N}2$, which has a very small probability. $\square$

**9.8 Ties (`ties_rare`).** *For all $e,r_1,\sigma',y$ there is $\gamma>0$ such that for small $\delta$, large $\ell$ and every $S$ the following holds. Call the $k$th interval of length $r_1$ tied if there is a chain $Q$, allowed for $S$, with $F_*(Q)\le V(S)+\gamma$ and $|m_k(Q)-m_k(P(S))|>\sigma'$. The mean number of tied intervals is at most $y\ell$.*

This is what is left of the old Lemma 11. `slopes_agree` does not give it. There one partition $\pi'$ has to be chosen for all $k$, and the chains $Q$ of different $k$ need not fit together. To glue them one needs pins with the flatness $\gamma$, one change for each block of length $l$. Then $\vartheta$ must be small against $\frac1l$, while $l$ depends on $\gamma$, and $\gamma$ on $x(\vartheta)$. This is a circle. The argument for one interval has no such circle, since there $\gamma$ is compared with $t$ only.

*Proof.* The comparison is with the optimal chain $P(S)$ and its own pins. No coarse chain and no chain for another set $S$ is needed. Take blocks of length $l$ and pins as in section 8, with even pins. A block $B$ is good if it has two pins $P_B<Q_B$ and no chain with $F_*\le V(S)+1$ has a bin longer than $\frac\Lambda2$ near $B$. By Lemma 2a (`long_none`) the second part fails with a small probability, for all these chains at once.

1. *The optimal chain with pins.* Put the pins of all good blocks into $P(S)$. The new chain $\pi_1$ has the slopes of $P(S)$ in the cores of the good blocks. The pins are even, so $\pi_1$ is allowed. The new bins are at least $\frac\gamma2$ long, so penalty and taxes are small for small $\delta$ (`pin_full`), and $F_*(\pi_1)\le V(S)+13\gamma\,\#B$ (`pin_blocks`). Let $F_B$ be the least $F$ of all partitions of $[P_B,Q_B]$, and $x_B=F_*(\pi_1;[P_B,Q_B])-F_B\ge0$. By `excess_full`
$$\sum_Bx_B\le V(S)-\min F+13\gamma\,\#B .$$
2. *One block (`tied_block`).* Let $Q$ be allowed for $S$ with $F_*(Q)\le V(S)+\gamma$. Put only the two pins of $B$ into $Q$. The new chain $Q_1$ is allowed and $F_*(Q_1)\le V(S)+14\gamma$. Replace its part on $[P_B,Q_B]$ by that of $\pi_1$. The result is allowed and costs at least $V(S)$. So $F_*(Q_1;[P_B,Q_B])\le F_B+x_B+14\gamma$.
3. By `slope_compare` for $Q_1$ and $\pi_1$: if $k$ is tied and in the core of $B$, then $2tr_1\sigma'\le{\rm second}_k(t)+2x_B+14\gamma$.
4. *The sum (`ties_bound`).* So the number of tied $k$ in the cores of good blocks is at most
$$\frac1{2tr_1\sigma'}\Bigl(\sum_k{\rm second}_k(t)+\frac l{r_1}\bigl(2(V(S)-\min F)+40\gamma\,\#B\bigr)\Bigr).$$
 The other $k$ are at the ends of blocks, or in blocks that are not good.
5. *The mean (`ties_mean`).* By `second_sum` the mean of ${\rm second}_k(t)$ is at most $Ct^2$. By `chain_mean` $\mathbb E(V(S)-\min F)\le\varepsilon\ell$ for every $S$, small $\delta$ and large $\ell$. So the three terms are at most $\frac{Kt}{r_1^2\sigma'}\ell$, $\frac{Kl\varepsilon}{tr_1^2\sigma'}\ell$ and $\frac{K\gamma}{tr_1^2\sigma'}\ell$. The rest is a small share of all $k$, if there are many candidates for the pins and $l$ is large.

The order is $t$, $\gamma$, the number of candidates, $l$, $\varepsilon$, $\delta$, $\ell$. In Lean $\Lambda$ grows with $l$. $\square$

**9.9 Firm windows have mild knots (`firm_missing`).** *Let $E$ be the mean of $\sum_c|\{u\in(\sigma_0,U):c$ is firm at $u$, but $P(S)$ has no mild knot in $c\}|$. Then $E\le y\ell$, if $\rho\le\rho_0(U,y)$, $Y\ge Y_0(\rho,U,y)$, $h\ge h_0$, and $\delta$ is small.*

*Proof.* A window that is not quiet counts at most $U$, and this has probability at most $\delta^4$ (`quiet_prob`). Let $c$ be quiet and firm for some $u$. By 9.6(d) $P=P(S)$ has a knot in $c$.

* *One of them has $\lambda>Y$ or, with both bins at least $\rho$, a slope above $Y$.* The number of these windows is at most $K(\frac1Y+\frac1{\rho Y^2})\ell$ in the mean. Each counts at most $U$.
* *Otherwise* take $Q$ from 9.6(d). It has no other knot at distance less than $\frac\rho4$ from $c$. Take intervals of length about $r_1=\frac\rho{64}$, and let $k,k'$ be two of them on the left and on the right of $c$, at distances in $[\frac\rho{32},\frac\rho8]$. If one of them is tied, count $U$. Quiet firm windows are at least $\frac\rho4$ apart. So an interval belongs to at most one of them on each side, and this is at most $2U$ times the mean number of tied intervals. If none is tied, then with $\kappa_Q$ the kink of $Q$
$$\kappa_Q\le m_{k'}(P)-m_k(P)+2\sigma'\le\sum_{p\in P,\ {\rm dist}(p,c)\le\rho/8}|\kappa_p|+2\sigma' .\tag{9.5}$$
 Take $\sigma'=\frac{\sigma_0}4$. If $c$ is firm at $u$, then $\sigma_0<u\le\kappa_Q+\sigma'$. So these $u$ are in an interval that is at most as long as the sum in (9.5).
 *A knot of $P$ in $c$ has a bin shorter than $\rho$.* Then every knot in the sum has a bin shorter than $\rho$, since its distance from this one is less than $\rho$. By 9.6(d) each knot occurs for at most one of these windows. So together they give at most $\mathcal M(\rho)\ell$ in the mean. *It has two bins that are at least $\rho$.* Then it is the only knot in the sum, and $\kappa_p\ge\kappa_Q-2\sigma'\ge\sigma_0-3\sigma'=\frac{\sigma_0}4>0$. So it is mild. $\square$

The order is $U,\rho,Y,\sigma_0,h,N$, then $\sigma'$ and $\gamma$ for 9.8, then $\delta$. $N$ need not be large here.

**9.10 The kinks.** Let $J_c=\int_{\sigma_0}^U\mathbb P(c\text{ passes }u)\,du$ (`levelKink`). It does not depend on whether $c\in S$. *Then $\bigl|2\sum_cJ_c-\ell\beta(S)\bigr|\le({\rm small})\,\ell$ for every $S$.* In particular $\sum_cJ_c\le2\ell$.

*Proof.* The positive and the negative kinks have the same mean sum, so it is enough to compare with $\sum\kappa_p^+$. *From above.* A window that passes $u$ and is not firm is in $\mathcal N$, a share $y$ by 9.7(b). If it is firm and $P(S)$ has a mild knot $p$ there, then $u\le\frac{\kappa_p}{1-x}$ by 9.6(b). The other firm windows are in 9.9. *From below.* Let $p$ be a good knot with $\kappa_p>0$ in an open window. For $\frac{\sigma_0}{1-x}<\frac u{1-x}\le\kappa_p$ we have $m_u\le M+h$. So the window passes $u$ or is in $\mathcal N$. Take $\sigma_0\le x\sigma$. The knots that are not good have a small sum of $|\kappa_p|$ (`bad_kinks`): at most $\mathcal M(\rho)+K(\frac1{U^2}+\frac1{Y^2})+\frac{2\sigma}\rho$ per unit length. The good knots at the ends of windows are at $\frac\ell{N\delta}$ fixed points. By (6.1) their number is at most $\frac{K}N\ell$. $\square$

*Size of the errors.* The windows that pass $u$ and are not firm are in $\mathcal N$. By 9.7(b) they contribute at most $K_1UN^{-1/6}\ell$, up to the smaller terms there, so this error falls only with $N$ and does not change with $\delta$. This fits the simulation ([result](../sim/philaw/result_level.txt)): there $\sum_cJ_c$ is $1.37$, $1.21$, $1.13$ times as large if all odd points are forbidden as if none is, for $N=4,16,64$, about like $N^{-0.4}$. That these windows are the reason is not shown.

**9.11 The two bounds.** *From above.* Let $c\notin S$ and $P=P(S)$. If $P$ has no odd knot in $c$, then $G_c=0$. If it has knots in $c$ that are not good, use (9.1) and 9.3. Let $p$ be good with $\kappa_p>0$. By (9.3) and 9.6(b)
$$G_c\le\frac{2\sqrt\delta}{1-2x}\int_{\sigma_0}^U1\{m_u\le M+h\}D\,du+\sqrt{e\delta}\,\lambda_p+\varepsilon'\sqrt\delta .$$
This is for quiet paths. On the others use (9.1) also for a good knot: $G_c\le K\bigl(\sqrt\delta\,U|g_{p-1}|+\frac{2\delta}\rho g_{p-1}^2\bigr)+K_eE_p$. The first part has on paths that are not quiet a mean of at most $K\sqrt\delta\,\delta^2$ for each window, and $\sum_pE_p$ is of order $\delta\ell$. The trivial bound for $G_c$ would not do, since it grows with $\ell$, and $\ell$ comes after $\delta$. Now forget that $P$ has a good knot, and take the mean. Outside of $\mathcal N$ the integrand is $(M\vee m_u)-(M^e\vee m_u)$. So by 9.7(b)
$$\mathbb E\sum_{c\notin S}G_c\le2\sqrt\delta\cdot2\gamma_2\sum_{c\notin S}J_c+({\rm small}+2\sqrt e)\sqrt\delta\,\ell .\tag{9.6}$$
One factor $2$ is for the two signs. *From below.* Let $c\in S$. If $P(S)$ has a mild knot $p$ in $c$, then by (9.3) and 9.6(b) $G_c\ge2\sqrt\delta(1-x)\int_{\sigma_0}^U1\{\text{firm at }u\}D\,du-\sqrt{e\delta}\,\lambda_p-\varepsilon'\sqrt\delta$. If not, use $G_c\ge0$. The loss is the integral over the $u$ at which $c$ is firm without a mild knot. Split it at $D=T$. The part with $D\le T$ is at most $T$ times $E$ in 9.9. The part with $D>T$ is at most $xJ_c+yUN\delta$ by 9.7(b). So
$$\mathbb E\sum_{c\in S}G_c\ge2\sqrt\delta\cdot2\gamma_2\sum_{c\in S}J_c-({\rm small}+2\sqrt e)\sqrt\delta\,\ell .\tag{9.7}$$
(9.6), (9.7) and 9.10 are `window_sums`.

*In Lean* the three claims are separate theorems, each with the order of the constants $x,e$, $U$, $\rho$, $s=\sigma_0$, $Y$, $N$, $\delta$, $\ell$ fixed in advance (`InOrder` in SumsDefs). $h$, the relative error of the level, the truncation $T$ and the $y$ of 9.7(b) and 9.9 are chosen inside. The upper half of 9.10 (`kink_upper_of`) is done on each path and each window: the size of the set of $u$ that $c$ passes is at most $U$ if the path is not quiet, plus the part in $\mathcal N$, plus $\frac1{1-x}$ times the positive kinks of $P(S)$ in the open window, plus the firm part without a mild knot. The windows are disjoint, so the kinks add up to at most $\sum\kappa_p^+$. The mean of $\sum\kappa_p^+$ is $\frac12\beta\ell$, since $-g$ has the same law and the same chain (`kinks_pos_half`). The lower half (`kink_lower_of`) uses that a window has at most one good knot, since its bins are longer than $N\delta$. The bound (9.6) (`sum_above_of`) uses the upper half of 9.10 only for $\sum_cJ_c\le2\ell$, and needs no uniqueness of the good knot. The bound (9.7) (`sum_below_of`) uses it at $x=1$, and $e\le\frac{x^2}{64}$ for the tax $2\sqrt e\,\ell$. The sum of $\lambda_p$ over the knots is bounded on each path before the mean is taken, so no measurability is needed there. Then `window_sums`, `local_law` and `phi_law` (SumsMain) have no hypotheses. *End.* Take the mean over $S=S_\theta$. $J_c$ is independent of $\{c\in S\}$, so the factors $1-\theta$ and $\theta$ cancel in the main terms, and
$$\bigl|f'(\theta)-2\gamma_2\sqrt\delta\,\ell\,\mathbb E\beta(S_\theta)\bigr|\le\frac{{\rm small}+K\sqrt e}{\theta_0}\sqrt\delta\,\ell\qquad(\theta_0\le\theta\le1-\theta_0)$$
(`slope_law`). Integrate, and add 9.4 for the ends, where $0\le\beta\le3$. This proves Proposition 4 (`local_law`). $\square$

**9.12 The order of the constants.** Each line may depend on the lines above it and on nothing below. $\epsilon$ is the tolerance in Proposition 4.

| | Constant | Meaning | Condition | Used in |
|--:|---|---|---|---|
| 1 | $e_0$ | tax for the ends | $K\sqrt{e_0}\le\epsilon$ | 9.4 |
| 2 | $\theta_0$ | ends of $[0,1]$ | 9.4 for $e_0$, and $\theta_0\le\epsilon$ | 9.4, 9.11 |
| 3 | $e$ | penalty and tax | $e\le e_0$, $K\sqrt e\le\epsilon\theta_0$ | (9.3) |
| 4 | $x$ | relative errors | $Kx\le\epsilon\theta_0$ | 9.6(b), 9.7(b) |
| 5 | $T$ | truncation of $D$ | from $x$, by (4.4) | (9.7) |
| 6 | $U$ | largest kink | 9.3 and `bad_kinks` with $\zeta\le\epsilon\theta_0$ | 9.10, 9.11 |
| 7 | $\rho$ | long bins | the same, and 9.9 with $Ty\le\epsilon\theta_0$ | 9.3, 9.9, 9.10 |
| 8 | $\sigma$; $\sigma_0=x\sigma$ | smallest kinks | 9.3, $\frac\sigma\rho\le\epsilon\theta_0$ | 9.3, 9.10 |
| 9 | $Y$ | slopes, $\lambda$ | 9.3, `bad_kinks`, 9.9 | 9.3, 9.9 |
| 10 | $h$ | slack of the height | $h\ge\frac{KY\sqrt e}{x\sigma_0}$ | 9.6 |
| 11 | $K,w,K_1$ | wedge and count | defined, no $N$ | 9.6(c), 9.7(a) |
| 12 | $N$ | cells in a window | $N\ge N_0$ in 9.7(b) with $Uy\le\epsilon\theta_0$, and $\frac KN\le\epsilon\theta_0$ | 9.7, 9.10 |
| 13 | $\sigma'=\frac{\sigma_0}4;t;\gamma;l$ | ties | 9.8 | 9.9 only |
| 14 | $\delta$ | mesh | small | all |
| 15 | $\ell$ | length | large | 9.1, 9.3, 9.8 |

Inside Corollary 10, for given $e$ and a tolerance: $Y,\rho_1,\tau,\rho_2$; then inside Lemma 8(c) with $\rho=\rho_2$ the constants of Lemma 9 with their own $\Lambda$ and $Y$, $a,b,h_0,B,m,\sigma,d_0$, and $Y'$; then $d_1$; then $w,\rho_0$; then $\delta$. These constants are internal. They give only the function $\omega$ in $\mathcal M(\rho)\le\omega(\rho)+o(1)$, which depends on $e$ and on nothing else in the table.

The places where a circle could arise, and why there is none: (i) *$\theta_0$ and $e$.* The ends need $\theta_0$ small against $e$, and the tax needs $e$ small against $\theta_0$. The ends use $e_0$ and the inner part uses $e$. The price connects them. (ii) *$T$ before $\rho$.* The tail of $D$ in 9.7(b) is relative to $\mathbb P(M>m_u)$, and $\sum_cJ_c\le2\ell$. So the number $K_1$ of the windows in $\mathcal U$, which depends on $\rho$, does not occur. (iii) *$\sigma_0$ and $K_1$.* $K_1$ grows if $\sigma_0$ falls or $h$ grows. It is multiplied only by a negative power of $N$. The errors from $h$ and $\sigma_0$ are relative, by the factors $1\pm x$, and are not multiplied by $K_1$. (iv) *$U$ before $Y$.* The windows with a long or steep bin have number at most $K(\frac1Y+\frac1{\rho Y^2})$ and count $U$ each. So $U$ is not taken as a multiple of $Y$. The statement of 9.3 is monotone, so its $Y$ may be raised. (v) *The constants for ties* come after $N$, and nothing else depends on them.

**9.13 What is gone.** Against the earlier version the following is not needed: the event $\mathcal H_c$ with (H1), (H2), (H2'), (H3) and the count of these windows with its constant $A$; the straight inside, and ties for it; the numbers $s_c,\kappa_c$ of the outside and the old (9.2), (9.3); the first passage count 9.5(d) with (4.3'); the exceptional windows with $\Psi(0)<a_c$; the packing 9.6(b); the second set of constants $\zeta_1,Y_1,\rho^{(1)},\sigma^{(1)}$; (T3) and (T4) with $\log\frac1\delta$; chains for two different sets $S$ in Lemma 11. The three points the referee found for 9.5(e), 9.5(f) and 9.8 (the error on insides that are not calm, and a factor $A$) concern steps that no longer exist.

*Test.* For $\delta=2^{-8},\dots,2^{-11}$, $N=4$, $e=0.01$ and $\ell=2$ I computed for all windows the kink of the least line at the highest and at the lowest point, with the exact height in place of the linear approximation. Compared with $|\kappa_p|$ at the knots of $P(\emptyset)$ with bins at least $0.15$, the sum of the two in the same windows had the ratio $0.58$, $0.78$, $0.82$, $0.64$ (from $150$, $60$, $20$ and only $7$ paths). It should tend to $1$ up to a function of $\rho$. This does not contradict 9.10, and it does not confirm it either. The meshes are too coarse, as for Proposition 4 itself (section 11).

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
| 9 | **The local law.** Proposition 4, with ties (9.8) | all of 1 to 8 | 2700 |
| 10 | **`PhiLaw c` for some $c>0$.** Section 3 | 6, 9, `phi_cont`, `phi_refine`, `mesh_excess_upper`, `mesh_excess_lower`, `gridC_tendsto` | 300 |
| | Sum | | 14000, with 2500 for stage 5 |

*This table is the first plan.* All stages are proved, in about 32600 lines. In earlier plans of this project the files became up to one and a half times as long. So I expect 14000 to 21000 lines. The version before the review said 13000 to 20000. New are Lemma P, the general statement of Lemma 11 and the explicit events.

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

*Stages 6, 7 and 10.* **Proved in Lean**, check with `oracle/lean/PhiFiniteCheck.lean`. Stage 6 is `kinks_agree` (Proposition 5), stage 10 is `phi_law_of`: `PhiLaw c` for some $c>0$ from `LocalLaw` and `KinksAgree`. `LocalLaw`, Proposition 4, comes from stages 8 and 9. Stage 7 has Lemma 7 and (4.2), (4.4) with explicit errors. Stages 6 and 10 took about 2800 lines and stage 7 about 3600. The rows above said $1200+300$ and $1300$.

*Simplifications in stage 6.* Any two partitions with small mean excess can be compared, not only chains. The long bins are counted by their cost, so Lemma 2a is not used. The new knots of a pin need no further condition.

*Stages 8 and 9.* **Proved in Lean**, in about 14000 lines, with the statements unchanged. The last theorems are `local_law` and `phi_law` in `SumsMain`, and `phi_limit` and the four theorems on long menus in `LawFinal`. The statements are in [wip/phi-law-stage8.lean](wip/phi-law-stage8.lean) and [wip/phi-law-stage9.lean](wip/phi-law-stage9.lean). The proof on paper is section 9. The table has the plan and the numbers expected before the work.

| Part | Theorems | Here | Plan | Expected |
|---|---|---|--:|--:|
| 8A | `cost_price`, `cost_mono`, `cost_mono_e`, `cost_integrable`, `dgap_cost`; `winMean_deriv`, `winMean_mem`, `winMean_mono` | 9.1 | 300 | 550 |
| 8B | `knot_mass`, `move_mass`, `rest_sum`, `round_set` | Lemma 2, 9.2 | 650 | 1200 |
| 8C | `good_mono`, `good_count`, `bad_round`, `bad_kinks` | 9.3, (6.1) | 400 | 750 |
| 8D | `ends_small`, `ends_small_all` | 9.4 | 250 | 450 |
| 9A | `move_even`, `move_fine`, `window_shape`, `firm_apart` | 9.6 | 900 | 1700 |
| 9B | `lev_nonneg`, `lev_measurable`, `lev_bend`, `lev_win` | 9.5 | 250 | 450 |
| 9C | `quiet_prob`, `under_count`, `level_err` | 9.7 | 700 | 1400 |
| 9D | `ties_rare` | 9.8 | 500 | 900 |
| 9E | `firm_missing`, `levelKink_win`, `window_sums`, `slope_law`, `local_law` | 9.9 to 9.12 | 900 | 1700 |
| | Sum | | 4850 | 9100 |

"Plan" is what I count from the paper proof. "Expected" is about $1.85$ times this. The factor was $1.75$ in stages 1 to 5, about $1.9$ in stages 6 and 10, and $2.8$ in stage 7. So 9000 to 12000 lines for both stages are realistic. The rows 8 and 9 of the table above (4600 lines) belong to the earlier proof.

*What exists and is used.*

* 8B: `UpperRound`, `UpperMean`, `UpperLevels` and `UpperPoint` in `MeshExcess` as a pattern. The bounds there are for all knots together. Here each knot keeps its own term. `mean_price` and `one_side` are used as they are.
* 8C: `short_kinks_rare`, `flat_clusters_rare`, `short_len_rare`, `start_rare`, `finish_rare`, `kink_steep`, `kinkSum_le`.
* 9A: `knot_shape`, `opt_le`, `insert_opt`. Nothing on probabilities.
* 9B: only `opt` of the outside. The lines run over finitely many pairs, so the measurability is that of finite minima.
* 9C: all of stage 7, with `stay_side` and `stay_end` for the two outer paths.
* 9D: `pin_replace`, `excess_sum`, `pinned_excess`, `good_pinned`, `noLong_near`, `noPin_mean`, `second_sum`, `cellSlope_congr`, `chain_mean`, `best_mean_ge`, `long_bin`. `slopes_agree` itself does not give 9D (9.8 says why).
* 9E: `short_kinks_rare` again, and the parts 8C, 8D, 9A to 9D.

*Order.* First 9A and 9C. The new idea is there, and if one of them fails the others keep little value. 8B and 9D are long but of a known kind.

*Points where existing lemmas do not fit.*

* `dens_second` assumes `card * θ² ≤ 1`. Section 7 has $\int\psi'^2=\frac{16}\rho$ on two intervals with different signs. Use `dens_mean` and `dens_sq` twice, once for each interval.
* `pin_cut` is a statement on least costs. Lemma P has the same proof, and is now `pin_replace`.
* `flat_prob` has a probability that does not depend on $\Lambda$. This is what the order $\gamma,N_0,\Lambda$ needs.

*The route with ground states.* The paper proof in limit-constants.md needs in Lean: Brownian motion or limits of walks on the whole line, existence and uniqueness of the ground state, the local limit (Lemma 9 there), Lemmas 10 to 14, and section 4.4 of mesh-excess.md, which is not the proof in Lean. My guess, without a plan, is 10000 to 15000 lines. It does not avoid Lemma 12, and Denisov's theorem and Bessel processes are not in Mathlib as far as I know. I did not search Mathlib for this note. So I would not take it.

## 11. What is not checked

0. *Section 9* in its present form was read by one referee. Their three corrections are in 9.4, 9.6(b) and 9.11, and nobody has read these since. The tests of section 9 are weak: the one at its end and those in the report.
1. *The repairs after the first report* were read by the same referee and found right, except 9.5(a) of the version at that time. *The changes after this second reading* have been read by nobody else, except for what is now in Lean. The statements used in stages 1 to 4 are proved in Lean. For stage 5 (5.2) to (5.6), Lemma 8, Corollary 10 and the end of 9.3 are new. The referee has read them. The corrections after this report are in 9.3 (short bins at the ends) and in the constants of (5.4) and Lemma 8(a), (b). The changes of the second round are the condition (H2') with the new proof of 9.5(a), the explicit event in Lemma 2a, (2.2), and the opening, (7.0), (7.1), (7.3) and the conclusion of section 7. No human has read any of the note.
2. *Constants are named, not computed.* The order is in 9.12.
3. *Lemma P* is now proved in Lean (`pin_replace`).
4. *The most technical proofs* are 9.2 and 9.6 to 9.9. They are written out, but their standard parts (Gaussian moments of the oscillation, the wedge in 9.6(c), the comparison of the squares) are only named.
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
