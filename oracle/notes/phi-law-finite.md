# The limit of $\sqrt r(\varphi(r)-C)$ with finite Gaussian chains only

**Status.** Everything in sections 2 to 9 is **Lean**: `phi_limit` and `lawC_pos` in [LawFinal.lean](../lean/PhiFinite/LawFinal.lean), and $c_H=2\gamma\beta$ in `lawC_eq_zeta` ([ConstZeta.lean](../lean/PhiFinite/ConstZeta.lean)), with the axioms propext, Classical.choice and Quot.sound only (check: `oracle/lean/PhiFiniteCheck.lean`). This note gives the definitions, the idea of each step, and what was learned on the way. The numbers of sections, formulas and lemmas are those used in the comments of the Lean files. The full written proof is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/phi-law-finite.md). An AI agent refereed that version ([report 1](../reviews/phi-law-referee.md), [report 2](../reviews/phi-law-stage5-referee.md), [report 3](../reviews/phi-law-stages-6-7-10-referee.md)). No human has read it.

**Statement.** There is $c_H>0$ with $\sqrt r\,(\varphi(r)-C)\to c_H$ as $r\to\infty$ over the real numbers.

The proof uses no ground state, no Brownian motion on the line, no Bessel process and no value of $c_H$. It compares the meshes $r$ and $2r$. An unknown density $\beta$ of the kinks cancels, because two nearly optimal chains have nearly the same total variation of the slope.

## 1. The five ideas

1. *One halving at a time.* Let $D(r)=\sqrt r(\varphi(r)-\varphi(2r))$. It is enough that $D(r)$ converges. The fine and the coarse mesh differ only in the odd points, so the lost height at a knot is one normal step.
2. *The local constant is an alternating series.* The mean of (maximum of a walk) minus (maximum over even times) tends to $\gamma_2=\frac1{\sqrt{2\pi}}\sum_{k\ge1}\frac{(-1)^{k+1}}{\sqrt k}=0.2413$, also for a walk with a fixed end.
3. *Independence by windows.* Cut the line into windows of $N$ fine cells. Given the path outside one window and the increment over it, the inside is a Gaussian bridge. The least cost with a knot in the window is a concave function of the height of the knot, and the outside fixes this function. For each $u$ there is one level from which on the kink is larger than $u$. After its first passage of this level the bridge starts afresh. The integral over $u$ gives the kink times $\gamma_2$. So the kink and the missed height need not be independent, and the optimal chain need not be unique.
4. *The kinks are compared by total variation.* $\sum|\kappa_p|$ is the total variation of the slope. The mean slopes over cells of a fixed length $r_1$ are nearly the same for all nearly optimal chains.
5. *First moment counts.* Clusters, near ties and knots at the end of a window are counted by the probability that a walk stays on one side of a level. Flat isolated clusters cannot be counted this way. There the height of the path is varied at finitely many scales.

## 2. Model and constants

Let $\delta=\frac1{2r}$ be the fine mesh. $W$ is a walk on $\delta\mathbb Z\cap[0,\ell]$ with steps $\sqrt\delta g_k$. Points $k\delta$ with $k$ even form the coarse mesh. A chain has bins of length $L$ and slopes $s$. At a knot $p$ let $\kappa_p=s'-s$ be the kink and $\lambda_p=L+L'$. The cost is $F=\sum(\frac{L^3}{12}+\frac{(\Delta W)^2}L)$.

*Modified cost.* Fix $e\in(0,1]$. Let $\chi_k=1$ if $|g_{k-1}|>8$, or if $k$ is odd and $|g_{k-2}|>8$, else $0$. Put
$$F_*=F+e\delta\sum\frac1L+\sqrt{e\delta}\sum L(\chi_{\rm left}+\chi_{\rm right}).$$
The second term is the penalty, the third the tax.

(2.1) *If $k$ is odd, then $\chi_{k-1}\le\chi_k$.* So an odd knot can move one step to the left without a new tax.

*Windows.* Fix an even $N$. A window is $N$ fine cells and begins at an even point. In a set $S$ of windows the odd interior points are forbidden. $V(S)$ is the least $F_*$ and $P(S)$ the optimal chain, with ties decided by `prev`. All bounds are uniform in $S$. In Lean a forbidden point has the site cost $1+F_*([0,\ell])$.

**Lemma 1 (optimal knots, price).** At every interior knot of $P(S)$
$$LL'\ge\tfrac12\sqrt{e\delta},\qquad|\kappa|\le\tfrac32\lambda,\qquad\tfrac1L+\tfrac1{L'}\le\frac{2\lambda}{\sqrt{e\delta}} .$$
Also $0\le V(S)-\min F\le K\sqrt{e\delta}\,\ell+\frac{e\delta}\ell$. *Idea.* Remove the knot and compare.

(2.2) *$\mathbb EV(S)\le4\ell$ for $\ell\ge1$, $\delta\le\frac18$ and every $S$.* Use bins of equal length.

**Lemma 2 (large steps are rare).** $\mathbb E\sum_{p\in P(S)}\lambda_p(1+g_{p-1}^4)\le K_e\ell$ for $\delta\le\delta_e$, with $K_e=\frac Ke$. *Idea.* The proof of Proposition 7 in [mesh-upper.md](wip/mesh-upper.md): at a knot with a large step replace the steps near it by fresh ones. The tax makes the knot cheaper in one of the two paths. By Cauchy and Schwarz a set of knots with $\mathbb E\sum\lambda_p\le\mu\ell$ has $\mathbb E\sum\lambda_p(1+g_{p-1}^2)\le K_e\sqrt\mu\,\ell$.

**Lemma 2a (long bins are rare).** For $\Lambda\ge K$, $\delta\le\frac1K$ and each integer $n\ge0$ there is one event $\mathcal L_\Lambda(n)$ of probability at most $Ke^{-c\Lambda^3}$ such that outside it, for every path $W'$ with $\sup|W'-W|\le2$, the insertion of some coarse point into any bin of length $L\ge\Lambda$ that meets $[n,n+1]$ lowers $F$ by more than $1+L$. *Idea.* The height of a point near the middle of the bin is $O(\sqrt L)$, while the cubes fall by a multiple of $L^3$. In Lean the event is simpler: near $n$ the path moves by more than $c(m\Lambda)^2$ within the distance $m\Lambda$, for some $m\ge1$.

**The good knots.** A knot is *good* if both bins are at least $\rho$, $\sigma\le|\kappa_p|\le U$, and $|s|,|s'|,\lambda_p\le Y$. The *mass* of a set of knots is $\mathbb E\sum\lambda_p/\ell$.

## 3. Reduction

**Proposition 3.** There is $b_*\ge0$ with $D(r)\to b_*$. Since $\varphi(2^jr)\to C$ and $|D|\le K$ (`mesh_excess_upper`),
$$\sqrt r(\varphi(r)-C)=\sum_{j\ge0}2^{-j/2}D(2^jr)\longrightarrow\frac{b_*}{1-2^{-1/2}} ,$$
and the limit is positive by `mesh_excess_lower`. By continuity of $\varphi$ it is enough to compare $D(r)$ and $D(r')$ for a rational ratio. Then both meshes lie in one finer mesh, and the two chains are partitions for one path.

**Proposition 4 (local law, `local_law`).** Let $\beta(S)=\frac1\ell\mathbb E\sum_{p\in P(S)}|\kappa_p|$. For all $\epsilon>0$ there is $e_0$ such that for $e\le e_0$, small $\delta$ and large $\ell$
$$\Bigl|D(r)-2\sqrt{\tfrac12}\,\gamma_2\int_0^1\mathbb E\beta(S_\theta)\,d\theta\Bigr|\le\epsilon ,$$
where each window is in $S_\theta$ with probability $\theta$, independently.

**Proposition 5 (the kinks agree, `kinks_agree`).** For all $e,\epsilon$ there is $R$ such that $|\beta(S)-\beta(S')|\le\epsilon$ for the chains of any two $r,r'\ge R$ with a rational ratio, any $S,S'$, and $\ell\ge\ell_0(r,r')$.

Together they give the Cauchy criterion for $D$.

## 4. The local constant

**Lemma 6 (rotation).** For real $x_1,\dots,x_k$ with partial sums $S_j$, and $S^{(i)}_j$ those of the $i$th cyclic shift, $\sum_{i=1}^k(\min_{1\le j\le k}S^{(i)}_j)^+=S_k^+$. *Proof.* Let $S_k>0$, since otherwise both sides are $0$. Extend $S$ by $S_{j+k}=S_j+S_k$ and put $I_i=\min_{j\ge i}S_j$. Then $I_{i+1}-I_i=(\min_{j>i}S_j-S_i)^+$, and the sum over one period is $S_k$. $\square$

For exchangeable increments this gives $\mathbb EM_n=\sum_{k\le n}\frac1k\mathbb ES_k^+$ for the maximum $M_n$. With $M^e_n$ the maximum over even times and $D_n=M_n-M_n^e$:

* (4.1) $\mathbb ED_n=\sum_{k=1}^n\frac{(-1)^{k+1}}k\,\mathbb ES_k^+$ for even $n$.
* (4.2) $\bigl|\mathbb E[D_n\mid S_n=x]-\gamma_2\bigr|\le K(1+|x|/\sqrt n)/\sqrt n$, for both parities of the start and of $n$.
* (4.3) For a walk with drift $\mu$, $|\mu|\sqrt J\le1$, and start $y\ge0$: $\mathbb P(y+S_j\ge0\text{ for }1\le j\le J)\le K(1+y)/\sqrt J$.
* (4.3') The same with the end in a given unit interval at height $z\ge0$: at most $K(1+y)(1+z)J^{-3/2}$.
* (4.4) $\mathbb E[D_n1\{D_n>T\}\mid S_n=x]\le\omega(T)\to0$ for $|x|\le n$, and $\mathbb E[D_n^2\mid S_n=x]\le K(1+|x|/n)^2$.

**Lemma 7 (threshold).** Let $S$ be a walk with $n_1$ steps, conditioned on $S_{n_1}=x$, let $m\ge0$, and let $\tau$ be the first time with $S_\tau>m$. Then
$$\Bigl|\mathbb E[(M\vee m)-(M^e\vee m)]-\gamma_2\mathbb P(\tau\le n_1)\Bigr|\le\mathbb E\bigl[q(n_1-\tau,x-S_\tau);\tau\le n_1\bigr]+\mathbb E[S_\tau-m;\tau=n_1]\,1\{n_1\text{ odd}\},$$
with $q(n,y)=\min(K+\frac{K|y|}{n\vee1},\frac{K(1+|y|/\sqrt n)}{\sqrt n})$. Moreover $\mathbb P(M^e\le m+a,\tau\le n_1)\le(1+a)\,\mathbb E[q;\tau\le n_1]$. *Idea.* Use (4.2) after $\tau$. The last term cannot be left out: for $n_1=1$, $m=0$, $x>0$ there is no later even time.

## 5. Shapes of the path near a cluster

A *cluster* at threshold $\rho$ is a maximal run of interior knots with bins shorter than $\rho$ between them. Its net kink $\kappa_C$ is the slope after it minus the slope before it. It is *isolated* if it has a bin of length at least $\rho$ on each side.

* **(5.1) One side.** In a bin of length $L\ge\rho$, a coarse point at distance $u\le\frac\rho2$ from the near end, with $\rho u\ge32\sqrt{e\delta}$, has distance at least $\frac{\rho u}6$ from the chord, since its insertion must not help. So the path minus the chord has one sign there.
* **(5.2) The exchange (`exchange`).** Replace all points of the chain between two knots $a<z$ by one coarse point $t$, and compare. (5.2') writes the change of the squares exactly. This is the only use of optimality in (5.3) and (5.4).
* **(5.3) Peak at a cluster.** At a small cluster from $p$ to $q$ with $\kappa_C\ge\tau$, long outer bins and bounded slopes, $W(t)\le W(p)+K((q-p)+\sqrt\delta+|t-p|)$ for $|t-p|\le w$.
* **(5.4) Peak at the end of a run.** The same at a knot $p$ with $\kappa_p\ge\tau$ that ends a run of short bins of length at least $d_1$. The idea is to drop more knots of the run the larger $y=W(t)-W(p)$ is: all within $h=\max(2|u|,\frac{32}\tau y)$, with $u=t-p$. With $h=2|u|$ for all $y$ the forbidden gap of $y$ is only a few $\sqrt\delta$ wide near $p$, and single steps cross it.
* **(5.5) Twins.** Points $i<j$ are *twins* if $|W(j)-W(i)|\le K(j-i)$ and $W(t)\le W(i)+K(j-i)+K|t-i|$ for $|t-i|\le w$, for $W$ or for $-W$. The two ends in (5.3), and the last bin in (5.4), are twins at distance at least $c_e\sqrt\delta$, $c_e=\frac{\sqrt e}{2Y}$.
* **(5.6) The ends.** By (5.1) the same one-sidedness holds next to $0$ and $\ell$.

## 6. Counts

**(6.1)** The expected number of good knots in a fixed set $A$ of fine points is at most $K_{\rho,\sigma}\delta|A|$, by (5.3) with $p=q$ and (4.3) on both sides.

**Lemma 8.** (a) *The bins shorter than $\rho$ have total mean length at most $\varepsilon\ell$, for $\rho\le\rho(e,\varepsilon)$.* Idea: an interval covered by short bins has small increments of $W$, or steep bins, and both are rare. Of $N$ scales $\rho_k$ one carries a share of at most $\frac1{N-1}$ of the length.

(b) *(`twin_rare`) The probability of twins at a distance in $[c\sqrt\delta,d]$ in a unit interval is at most $\frac K{cw}\sqrt d$.* Idea: for the distance $D$ take cells of length of order $D^2$. Then three independent walks stay on one side, with probabilities from (4.3), (4.3'), (4.3).

(c) *The isolated clusters with at least two knots and size at most $d$ have mean number at most $\varepsilon\ell$.* This follows from Lemma 9 for small $|\kappa_C|$ and from (b) for the others.

**Lemma 9 (flat isolated clusters are rare, `flat_clusters_rare`).** *For all $e,\rho\in(0,1]$ and $\varepsilon>0$ there are $d_0,\sigma,\delta_0>0$ such that for $\delta\le\delta_0$, even $M$ with $\delta M\ge1$ and every $S$ the isolated clusters of $P(S)$ at threshold $\rho$ with size at most $d_0$ and $|\kappa_C|\le\sigma$ have mean number at most $\varepsilon\,\delta M$.* A first moment bound gives only $K_\rho$ here. This is where all simple counts stop.

**Corollary 10 (kinks with a short bin, `short_kinks_rare`).** *For all $e\in(0,1]$ and $\varepsilon>0$ there are $\rho_0,\delta_0>0$ such that for $\delta\le\delta_0$, even $M$ with $\delta M\ge1$ and every $S$*
$$\mathbb E\sum_{p\in P(S)}|\kappa_p|\,1\{p\text{ has a bin shorter than }\rho_0\}\le\varepsilon\,\delta M .$$
Write $\mathcal M(\rho_0)$ for the left side over $\ell$. *Cases.* (i) A slope or $\lambda_p$ above $Y$: at most $\frac{1400}{Y^2}F_*$ on every path. (ii) Both bins shorter than $\rho_1$: Lemma 8(a). (iii) One bin at least $\rho_1$ and $|\kappa_p|<\tau$: at most $\frac{2\tau}{\rho_1}\ell$. Else let $a$ be the beginning of the run of $p$ at threshold $\rho_2$. (iv) $p-a\le d_1$ and $a=0$: (5.6) and (4.3). (v) $p-a\le d_1$ and $a\ne0$: Lemma 8(c). (vi) $p-a>d_1$: (5.4), (5.5) and Lemma 8(b). The order of the choices is $Y,\rho_1,\tau,\rho_2,d_1,(K,w),\rho_0,\delta_0$.

## 7. Proof of Lemma 9

Let $J$ be an interval of length of order $\rho$ around the possible places of a cluster, and $T$ the two intervals next to it. Let $\psi=1$ on $J$, $0$ outside $J\cup T$, and linear on $T$. Put $W^\theta=W+\theta\psi$ and let $v(\theta)$ be the least $F_*$ for $W^\theta$. $\mathcal X$ is the rare event of a long bin, a large step or a large oscillation near $J$. Outside it let $\Gamma$ be the set of $\theta\in[0,1]$ for which the optimal chain for $W^\theta$ has a flat isolated cluster in $J$.

* **(7.0)** By a change of density it is enough that $\mathbb E|\Gamma|$ is small.
* **(7.1)** $v$ is within $K\sqrt{e\delta}\Lambda$ of a function $v^\circ$ with $v^\circ-K_\rho\theta^2$ concave.
* **(7.2)** If $\theta\in\Gamma$, then $v(\theta\pm h)\le v(\theta)+2\sigma h+\frac2\rho h^2$. Use the same chain.
* **(7.3)** If the path is under the chord on both sides and reaches the depth $h$ at distances of order $h^2$ (*regular*), then $v(\theta+h)\le v(\theta)-c\rho^2bh^2$. Replace the cluster by the two points of first passage.
* **(7.4)** So after $\theta$ there is a gap of length $c_1h$ in $[\theta,\theta+2h]$ that does not meet $\Gamma$.
* **(7.5)** Gaps at many scales make $|\Gamma|$ small.
* **(7.6)** Most clusters are regular at most scales, by (4.3) on both sides.
* **(7.7)** If the path is above the chord on one side and below it on the other, the cluster is a near point of increase. For a walk with drift, $\mathbb P(\bigcup_{k<n_*/4}A_k)\le K(1+a)^3/\log n_*$, where $A_k$ says that $S\le S_k+a$ for $n_*$ steps before $k$ and $S\ge S_k-a$ for $n_*$ steps after it. With slack $a>0$ one cannot take the first such $k$, because earlier failures say something about the future. The proof on paper uses a scan with stopping times, the proof in Lean (`Increase`) disjoint events.
* **(7.8)** $\mathbb P(0\le S_j\le S_i,\ j\le i)\ge\frac ci$ and $\mathbb P(S_j\ge0,\ j\le n)\ge\frac c{\sqrt n}$.

Order of the choices: $\Lambda,Y$; $a$; $b$; $h_0$ and the scales; their number $m$; $\sigma,d_0$; at last $\delta_0$.

*Simplifications in Lean (stage 4).* (1) All scales are regular at once, for small $b$, so no Markov inequality, no first passage and no strong Markov property is needed in (7.6). (2) (7.5) is an induction over intervals without nested grids. (3) (7.4) uses difference quotients in place of the derivative of $v^\circ$. (4) The bad event does not depend on $\theta$, since on $J$ the paths differ by a constant. The change of density is done once for each part of $T$, which gives a fourth root in (7.0). The statement is first proved for a fixed site cost $b$ (`flat_clusters_site`), then for $S$ by Fatou with $b=R1_S$, $R\to\infty$.

## 8. Proof of Proposition 5

**Step 1.** Let $m_k$ be the mean slope on the $k$th interval of length $r_1$ and $T=\sum_k|m_{k+1}-m_k|$. Then $0\le\sum_p|\kappa_p|-T\le\sum_p|\kappa_p|1\{p\text{ has a bin shorter than }3r_1\}$. By Corollary 10 the difference is small.

**Lemma P (`pin_replace`).** If $W$ is flat near a coarse point $c$ up to the distance of the next knots, one can force $c$ into any partition, with new bins at least $\frac\gamma2$ long and no change farther away, at the price $6\gamma$. The plain insertion of $c$ does not have this property: with a knot at $c+\delta$ the new bin may cost $1$.

**Step 2 (`slopes_agree`).** *For all $\vartheta,r_1,A$ there are $x,\delta_0,\ell_0$ such that any two partitions of a mesh $\delta\le\delta_0$ with mean cost at most $A\ell$ and mean excess at most $x\ell$ have $\mathbb E\sum_k|m_k(\pi)-m_k(\pi')|\le\vartheta\ell$ for $\ell\ge\ell_0$.* Cut into blocks with pins at their ends, which exist with high probability. Inside a block use `slope_compare`, where the second difference in the height is at most $Ct^2$ in the mean.

**Step 3.** By `chain_mean` $\mathbb EV(S)\le(C+\varepsilon)\ell$ for every $S$, so both chains have small excess.

## 9. Proof of Proposition 4

**9.1 Interpolation.** Let $f(\theta)=\mathbb EV(S_\theta)$ and $G_c(S)=V(S\cup c)-V(S\setminus c)\ge0$. Then $f'(\theta)=\sum_c\mathbb EG_c(S_\theta)$, and $\frac{f(1)-f(0)}\ell$ is $\varphi(r)-\varphi(2r)$ up to small terms. Since $G_c$ does not depend on whether $c\in S$,
$$f'(\theta)=\frac1{1-\theta}\,\mathbb E\sum_{c\notin S_\theta}G_c=\frac1\theta\,\mathbb E\sum_{c\in S_\theta}G_c .$$
The first form is used from above, the second from below.

**9.2 Rounding (`round_set`).** *For sets $S,A$ of odd points, on every path*
$$V(S\cup A)\le V(S)+\sum_{p\in P(S)\cap A}(K R_p+K_eE_p),\quad R_p=\sqrt\delta|\kappa_p||g_{p-1}|+\delta g_{p-1}^2\bigl(\tfrac1L+\tfrac1{L'}\bigr),\quad E_p=\delta\bigl(\lambda_p+\lambda_p^3+Ls^2+L's'^2\bigr).\tag{9.1}$$
Move the knots in $A$ one step to the left and use (2.1).

**9.3 Bad knots give little (`bad_round`, `bad_kinks`).** The knots that are not good give at most $\zeta\sqrt\delta\,\ell$ in (9.1), for large $Y$, then small $\rho,\sigma$, then small $\delta$. This uses Lemmas 2 and 8, Corollary 10, and Lemma 1 for very short bins. It is the only place apart from Corollary 10 where Lemma 9 is used. A short bin at $0$ or $\ell$ has no bin behind it, so large $\ell$ is needed there.

**9.4 The ends of $[0,1]$, and the tax (`ends_small_all`).** $f(\theta_0)-f(0)$ and $f(1)-f(1-\theta_0)$ are at most $\epsilon\sqrt\delta\,\ell$. Here $\theta_0$ must be small against $e$, while the tax in 9.11 needs $e$ small against $\theta_0$. This looks like a circle. The price in Lemma 1 breaks it: for $e\le e_0$
$$f_e(\theta)\le f_{e_0}(\theta)\le f_e(\theta)+6\sqrt{e_0\delta}\,\ell+\tfrac{e_0\delta}\ell .$$
So take $e_0=c\epsilon^2$, then $\theta_0$ for $e_0$, and then $e\le c(\epsilon\theta_0)^2$.

**9.5 Lines and levels.** Fix $c=[a,b]$ and $S$. Let $X_j$ be the path in the window in units of $\sqrt\delta$, and $M,M^e$ its maxima over all and over even $j$. The path is *quiet* if all steps near $c$ are at most $\delta^{-1/16}$. A knot is *mild* if both bins are at least $\rho$, $\lambda_p,|s|,|s'|\le Y$ and $\kappa_p>0$. For outer knots $i,j$ with kink $\kappa_{ij}>0$ at $a$ let $l_{ij}(x)=\alpha_{ij}-2\sqrt\delta\,\kappa_{ij}x$ be the cost with the neighbours $i,a,j$, moved to the height $x$. Let $a_c$ be the least cost without a knot in the open window, and $\Phi=\min(a_c,\min l_{ij})$. The *level* $m_u$ (`lev`) is the least $x\ge0$ at which some line with $\kappa_{ij}>u$ is at most $a_c$ and at most all lines with $\kappa_{ij}\le u$. It is a function of the outside. The window *passes* $u$ if $M>m_u$. It is *firm* at $u$ if $M^e>m_u+h$. The reason for the definition is
$$\Phi(M^e)-\Phi(M)=2\sqrt\delta\int_0^\infty\bigl[(M\vee m_u)-(M^e\vee m_u)\bigr]\,du .\tag{9.2}$$
For each fixed $u$ Lemma 7 applies with the fixed level $m_u$. So the kink need not be a function of the outside, and ties need not be excluded.

**9.6 One window on one path.**

(a) (`move_even`, `move_fine`) For a mild knot $p$ of $P(S)$ in $c$, with $D=M-M^e$, and $c\notin S$ for the first and $c\in S$ for the second bound,
$$G_c\le2\sqrt\delta\,\kappa_pD+\sqrt{e\delta}\,\lambda_p+\varepsilon'\sqrt\delta,\qquad G_c\ge2\sqrt\delta\,\kappa_pD-\sqrt{e\delta}\,\lambda_p-\varepsilon'\sqrt\delta .\tag{9.3}$$

(b) (`LevelKnot`) If $\sigma_0<u\le(1-x)\kappa_p$, then $m_u\le M+h$. If the window is firm at $u$, then $\kappa_p\ge(1-x)u$. Compare the line of $p$ with the others at the heights $X_p$ and $M+h$. If the kink at $a$ is not positive, move $p$ to $a$.

(c) (`LevelUnder`) If $m_u<M+h+2$ for some $u\in(\sigma_0,U)$, then for coarse $t$ near $c$
$$W(t)\le W(a)+\sqrt\delta M+K\bigl(\sqrt\delta+{\rm dist}(t,c)\bigr) ,\tag{9.4}$$
with $K$ and the range $w$ independent of $N$. Call this event $\mathcal U_c$.

(d) (`FirmChain`, `firm_apart`) In a firm window $P(S)$ has a knot, and there is an allowed chain $Q$ with $F_*(Q)\le V(S)+\gamma$, one knot in the window, bins at least $\frac\rho4$, and a kink at least $v-\sigma'$ for every $v$ at which $c$ is firm. Two firm windows have distance at least $\frac\rho4$.

**9.7 The mean over the inside.** (a) (`under_count`) $\mathbb E[F;\mathcal U_c]\le K_1\delta\,\mathbb E[F(1+M)(1+(M-X_N)^+)]$ for every $F\ge0$ of the steps in $c$, by independence and (4.3). (b) (`level_err`) For large $N$ the following are at most $yN\delta$: the error of Lemma 7 at the level $m_u$; the probability of $\mathcal N=\{m\le M+h,\ M^e\le m+h\}$ and the mean of $D$ on it; and $\mathbb E[D;M^e>m+h,D>T]-x\,\mathbb P(M>m)$.

**9.8 Ties (`ties_rare`).** Call the $k$th interval of length $r_1$ *tied* if some allowed chain $Q$ with $F_*(Q)\le V(S)+\gamma$ has $|m_k(Q)-m_k(P(S))|>\sigma'$. For small $\gamma$ the mean number of tied intervals is at most $y\ell$.

`slopes_agree` does not give this. It needs one partition $\pi'$ for all $k$, and the chains $Q$ of different $k$ need not fit together. To glue them one needs pins with flatness $\gamma$, one change for each block of length $l$. Then $\vartheta$ must be small against $\frac1l$, while $l$ depends on $\gamma$ and $\gamma$ on $x(\vartheta)$. This is a circle. The proof instead treats one block at a time and compares $Q$ with $P(S)$ and its own pins, so that $\gamma$ is compared with $t$ only.

**9.9 Firm windows have mild knots (`firm_missing`).** The mean of the total length of the $u\in(\sigma_0,U)$ at which some window is firm without a mild knot of $P(S)$ is at most $y\ell$. If no interval near $c$ is tied, the kink of $Q$ in 9.6(d) is at most the sum of $|\kappa_p|$ over the knots of $P(S)$ near $c$ plus $2\sigma'$ (9.5). Either these have a bin shorter than $\rho$, and Corollary 10 counts them, or the only one is mild.

**9.10 The kinks.** Let $J_c=\int_{\sigma_0}^U\mathbb P(c\text{ passes }u)\,du$ (`levelKink`). Then $|2\sum_cJ_c-\ell\beta(S)|$ is small against $\ell$ for every $S$, by 9.6(b), 9.7(b) and 9.9. The factor $2$ is for the two signs.

**9.11 The two bounds (`window_sums`, `slope_law`).**
$$\mathbb E\sum_{c\notin S}G_c\le4\gamma_2\sqrt\delta\sum_{c\notin S}J_c+({\rm small}+2\sqrt e)\sqrt\delta\,\ell ,\tag{9.6}$$
$$\mathbb E\sum_{c\in S}G_c\ge4\gamma_2\sqrt\delta\sum_{c\in S}J_c-({\rm small}+2\sqrt e)\sqrt\delta\,\ell .\tag{9.7}$$
Take the mean over $S=S_\theta$. The factors $1-\theta$ and $\theta$ cancel in the main terms. Integrate over $[\theta_0,1-\theta_0]$ and add 9.4.

**9.12 The order of the constants.** $e_0$; $\theta_0$; $e$; $x$; $T$; $U$; $\rho$; $\sigma$ and $\sigma_0=x\sigma$; $Y$; $h$; $K,w,K_1$; $N$; $\sigma',t,\gamma,l$ for the ties; $\delta$; $\ell$. Each may depend on those before it. In Lean: `InOrder` in SumsDefs. Note that $\delta$ comes after $\rho$ and $N$: the lines leave out a square of order $\frac{N\delta}\rho$, which is small against $\sqrt\delta$ only if $\delta$ is small against $\rho^2N^{-2}$.

## 10. The Lean files

About 32600 lines in [PhiFinite](../lean/PhiFinite.lean).

| Stage | Last theorem | Section here |
|--:|---|---|
| 1 | a walk stays on one side: `stay_side`, `stay_end` | Lemma 6, (4.3), (4.3') |
| 2 | points of increase are rare: `increase_rare` | (7.7) |
| 3 | optimal chains: `knot_shape`, `one_side`, `mean_price`, `long_bin` | Lemmas 1, 2a, (2.2), (5.1) |
| 4 | `flat_clusters_rare` (`Cluster*`) | Lemma 9, section 7 |
| 5 | `short_kinks_rare` (`Corollary`). Part A is (5.2) to (5.5), part B Lemma 8(b), part C Lemma 8(a) and (5.6), part D the sum | Corollary 10 |
| 6 | `kinks_agree` | section 8 |
| 7 | the loss at a maximum with explicit errors | (4.2), (4.4), Lemma 7 |
| 8 | `round_set`, `bad_round`, `ends_small_all` | Lemma 2, 9.1 to 9.4 |
| 9 | `window_sums`, `slope_law`, `local_law` (`SumsMain`) | 9.5 to 9.11 |
| 10 | `phi_law_of`, `phi_law`, `phi_limit` | section 3 |

## 11. Simulations

* *Local constant.* (4.2) held in all parities for $n=7,8,31,32$ within two standard errors. For $n=256$, $x=0$: simulation $0.2414\,(0.0005)$, formula $0.2416$.
* *Lemma P.* The rise of $F$ was at most $2.6\gamma$ in 6000 tests and $4.0\gamma$ in $144262$ tests of the referee.
* *Lemma 8(b).* For $K=0.3$, $w=\frac14$ and $\delta=2^{-8},2^{-10},2^{-12}$ the probabilities of twins at distance $D$ to $2D$ were between $0.9\sqrt D$ and $1.8\sqrt D$.
* *(7.7).* $\mathbb P(\bigcup A_k)\log n_*=0.26,0.24,0.24$ for $a=\frac12$, $n_*=64,256,1024$.
* *Lemma 9* ([sim/philaw](../sim/philaw/result.txt), $e=0$, $\rho=0.2$, $r=65536$, $|\kappa_C|\le\frac1{64}$). The number of clusters is $0.358,0.186,0.088,0.044,0.023$ for sizes up to $\frac14,\frac1{16},\frac1{64},\frac1{256},\frac1{1024}$, about like $\sqrt{d_0}$. For fixed $d_0$ it does not seem to tend to $0$ with $\sigma$ alone. The lemma does not claim this.
* *Corollary 10* converges slowly. At $r=65536$, $e=0$, $\mathcal M(\rho_0)$ is $0.120,0.098,0.080,0.066$ for $\rho_0=\frac14,\frac18,\frac1{16},\frac1{32}$, out of $\beta=0.171$, and it still rises with $r$. For $e=0.2$, $r=16384$ it is $0.085,0.047,0.012,0.004$.
* *Proposition 4* is not confirmed by the numbers. $D(r)$ is $0.71$ to $0.78$ of the formula with $\beta(r)$, with no visible trend to $1$ up to $r=32768$. The slow Corollary 10 may explain this. This is not shown.
* *9.10* ([result](../sim/philaw/result_level.txt)). $\sum_cJ_c$ is $1.37$, $1.21$, $1.13$ times as large if all odd points are forbidden as if none is, for $N=4,16,64$. This fits an error that falls only with $N$.

## 12. Routes that fail

* *Closeness of the curves.* It does not control the kinks: two close knots with opposite kinks change the curve very little and the sum of the kinks by a constant. The total variation at a fixed scale does not see such pairs, and Corollary 10 shows that they are rare.
* *A chain on a fixed coarse mesh $\frac1{r_0}$ for comparison.* It has an excess of order $r_0^{-1/2}$. A knot that splits a coarse bin into $\alpha$ and $\beta$ is then only known to have $\alpha\beta\le Kr_0^{-1/4}$, while the coarse bins may be as short as $\frac1{r_0}$. One needs two chains whose excess both tends to $0$.
* *Subadditivity.* I found none. $\sqrt r(\varphi(r)-C)$ is not known to be monotone along $r,4r,\dots$
* *First moment for all bad knots.* It fails for flat isolated clusters, where the count is $K_\rho$. It also fails for the end points of accumulations of knots, which are typical and flat. They are allowed, and in 9.3 the penalty makes their contribution small.
* *A forbidden length $B\sqrt\delta$ in place of the penalty.* Its price is $B\sqrt\delta$ times the number of flat isolated pairs, so it needs Lemma 9 again.
* *Only the lower half.* Without Lemma 9 the windows give a lower bound for $\liminf D(r)$ that counts good knots only, and no limit.
* *Ground states.* The proof in [limit-constants.md](limit-constants.md) needs Brownian motion on the whole line, existence and uniqueness of the ground state and its local limit, and it does not avoid Lemma 9.
