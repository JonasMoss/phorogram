# Referee report: contents-tame.md (count and bin contents for every tame density)

By an AI agent.

**Verdict: correct.** Theorems 1, 2 and 3 of [contents-tame.md](../notes/contents-tame.md) are proved, given the quoted notes. I found no step that fails. Two places need text that is not there: Lemma 11 (one use of the density that the note overlooks, and the identification of $\kappa$) and the last claim of Lemma 10. Both repairs are short and are written out below. One sentence of the plain reading is false as it stands.

| Statement | Verdict |
|---|---|
| Theorem 1, $I(f)<\infty$ (Borel) | Correct. It is [L, Theorem B] with section 2 |
| Theorem 1, $I(f)=\infty$, $p=\frac32$ (Borel) | Correct, with the repairs of Lemma 11 (findings 1 and 2) |
| Theorem 1, $1<p<\frac32$ (law $\pi^{(p)}$) | Correct. It does not need Lemma 11 |
| Theorem 1, $p=1$ (sparse law) | Correct. It does not need Lemma 11 or Lemma 5 |
| Theorem 2 | Correct |
| Theorem 3, all three cases | Correct. The case $p=\frac32$ needs Lemma 11. The convergence holds in $L^r$ for $r\le20$ too (finding 8) |
| Continuity of $p\mapsto\pi^{(p)}$ | Correct. At $p=\frac32$ it needs Lemma 11, at $p=1$ Lemma 10 |
| Table of examples | All constants correct |

[L], [T], [V], [D], [B], [U], [NL], [C] are as in the note. [M] is [mean-constant.md](../notes/mean-constant.md). $\mathsf N=\lambda^{2/3}$, $\varepsilon=\mathsf N^{-1/2}$.

## 1. Findings, by severity

### 1. Lemma 11, count: [D, section 8] uses the density in a third way. Medium, repaired

*Place.* "Its proof uses the density only through the two uniform limits just named."

*Problem.* This is not literally true. The lower bound for the count in [D, section 8] rests on [M, section 2]. There two robust crossings in one bin give a gain of at least $c_2\beta^3n^{-3}$. The constant $c_2$ depends on a lower bound $c$ for $|f'|$ and on an upper bound $C_0$ for the height, both in raw units. The bins above $C_0$ are the term $E_2$. Along a sequence of places in a tail $f\to0$ and $f'\to0$. So these constants are not uniform.

*Repair.* Here the minimizers are exact. Then any positive gain is enough, and neither $c$ nor $C_0$ is needed. Let two $\beta$-robust crossings, at observations $s<s'$, lie in one bin. $X=N-B$ is positive at $s$ and negative just before $s'$. Between observations it falls continuously, and at observations it jumps up. So it reaches zero between them. (It may do so as a left limit at an observation. That does no harm.) $f$ is strictly decreasing on the window. Take the first such place after $s$ and a cut slightly to its left. No observation lies between the two, if the cut is close enough. The fitted count is below the empirical count at the cut, which is the good sign for a falling $f$. By the split identity the gain is
$$
2|z|\,|\Delta|-\frac{z^2w}{ab},\qquad\Delta\ne0\text{ the difference of the two means of }f .
$$
$|\Delta|$, $a$ and $b$ stay bounded below as $z\to0$, for the given sample. So the gain is positive for small $z$. This is impossible for a minimizer. So each bin has at most one robust crossing, whatever its height. The term $E_2$ disappears, and $D_*(P;J)\ge S_J-E_1-2$.

So what is used is: the two uniform limits, **and** that $f$ is strictly decreasing on the window. The last one holds in critical ends and in $S(\lambda)$.

### 2. Lemma 11, count: the mean of the local time and the order of the limits. Medium, the argument is only named

*Place.* "The mean of $\mu$ is $\kappa$ times the length, by stationarity and [L, Q5]."

*Problem.* $\mu$ is a limit in $a$ (tube width) of a limit in the window. The order matters, because the $L^1$ bound $C_Aa^{1/14}$ of [D] depends on the window $A$. The note does not say why $\mathbb E\mu^{A}(J)\to\kappa|J|$.

*Repair.* Use that the limit is universal. Let $g_R=\mathbb E\mu^{A_R}(J)$, where $A_R$ is the window of $2R+1$ blocks of $L_A$ units each.

1. By Lemmas 2 and 3 and Hölder's inequality $|\mathbb ED_*^{\pm,\mathcal W_R}(J)-\mathbb ED_*^{\pm,\mathcal W}(J)|\le Ce^{-c\sqrt R}\sqrt{\mathsf N}$ for every window $\mathcal W\supset\mathcal W_R$. The constants are absolute.
2. The window limit for fixed $R$, with the moments of Lemma 3, gives $\mathsf N^{-1/2}\mathbb ED_*^{\pm,\mathcal W_R}(J)\to g_R$. By 1 $g_R$ is a Cauchy sequence. Let $g$ be its limit.
3. $g_R$ is a functional of Brownian motion only. So it is the same for the density $\frac12+x$. For this density sum $\mathbb ED_*(J)=(g+o(1))\sqrt{\mathsf N(J)}$ over the blocks. The sum is $(g+o(1))L_A^{-1}I(f)n^{2/3}$. By [L, Theorem A] it is also $(\kappa+o(1))I(f)n^{2/3}$. So $g=\kappa L_A$. $\square$

One may also argue directly: the probability that $u^A$ and $u^*$ differ on $J$ is at most $Ce^{-c\sqrt A}$, and $C_A$ is at most a power of $A$. Then take $a=A^{-K}$ with a large $K$.

The order of limits is right with this. First $\lambda_j\to\infty$ at fixed $R$, then $R\to\infty$. The bound in 1 is uniform in $j$.

### 3. The complete list of uses of the density in the window limit. Medium, for the record

This is the check that the note asks for. I read [D, section 8] and [M, sections 2 to 5] and list every use of the linear density. $\varphi$ is $nf-nf(x)$ in local units.

| Place | Use of the linear density | In Lemma 11 |
|---|---|---|
| Cost (1) of [D] | bias of a bin is $\frac{h^3}{12}$ | $\int(\varphi-\bar\varphi)^2=(1+o(1))\frac{h^3}{12}$, uniformly on the window, since $\varphi'\to-1$ uniformly |
| Time $nF$ | the rate is constant there | exact for every density. Lengths, energies and $\int\rho_a$ change by factors $1+o(1)$, since the rate in local units tends to 1 |
| Tube lemma, Corollary 4 of [M], leaf sums | none, they concern the Poisson process and curves of bounded energy | unchanged |
| Bound on the energy | bins of unit length | noise and bias of a unit bin have bounded moments |
| $u''$ on gaps | $-1$ | $+1$, as $f$ falls. Replace $(W,u)$ by $(-W,-u)$ in the limit. Brownian motion is symmetric |
| $K$ is a null set | none | unchanged |
| Optimality of the limit | cost of a fixed finite partition converges | true by the first row |
| Uniqueness | none, it is a statement on Brownian motion | unchanged |
| $D_*\le S+2$ | none | unchanged |
| $D_*\ge S-E_1-E_2-2$ | $\lvert f'\rvert\ge c$, height at most $C_0$ | finding 1. $E_1$ is bounded by Corollary 4 and needs no density |
| Moments (Lemma E of [D]) | linear $f$ | not used. Lemma 3 of the note replaces it, for every $q$ |
| From windows to the line | none, Brownian motion | unchanged, and only needed for finding 2 |

The limit holds for every choice of minimizers, because the limit curve is unique. So it holds for the greatest and for the least count. Uniform integrability follows from Lemma 3 with $q=2$. For fixed $R$ the blocks of the window have lengths $(1+o(1))L_A$ in the units at $x_j$.

**So Lemma 11 (count) is proved.** If one does not accept it, this survives: the whole case $1<p<\frac32$, the whole case $p=1$, continuity on $[1,\frac32)$, and for $p=\frac32$ with $I(f)=\infty$ the upper bound $m^+\le Cn^{2/3}\sum_i\int_1^{a_n^{(i)}}L_i^{-2/3}du$ (Lemma 3) and $m^-/n^{2/3}\to\infty$ ([L, section 10]). The limit constant and the Borel law are lost in this one case.

### 4. The plain reading is wrong for some poles. Minor, but the sentence is false

*Place.* Section 1: "The contents of the bins follow the Borel law for every density with a moment of $\log|X|$ of order above $\frac12$", and "It depends on one number, the order of the last finite moment of $\log|X|$."

*Problem.* Let $f(x)\sim c/(|x-1|\log^{1.1}(1/|x-1|))$ near $1$, with bounded support. Then all moments of $\log|X|$ are finite if $f$ is bounded near $0$. But $p(f)=1.1$, and the law is $\pi^{(1.1)}$. The word "tame" is missing too.

*Repair.* Write "every tame density, not a step density, with $\mathbb E\,\ell(X)^q<\infty$ for some $q>\frac12$", and $\ell(X)$ for $\log|X|$ in the next sentence. Theorem 2 has it right.

### 5. Lemma 10, last claim: cells of $y$-length one against cells of $u$-length one. Minor

*Place.* "So $\psi_k^\pm(\lambda)/\lambda\to\frac{\sqrt e}2q_k$."

*Problem.* $\psi_k^\pm(\lambda)$ is defined by a cell of $u$-length one, which has $y$-length $\lambda\to0$. The Lemma treats cells of $y$-length one. The greatest count is not additive over cells. $\sum_iD_k^+(J_i)\ge D_k^+(\bigcup J_i)$ gives only the wrong direction.

*Repair.* Cut the cell $J$ of $y$-length one into $u$-cells $J_i$. (Let $\frac1\lambda$ be an integer. Otherwise add one shorter cell.) On the good event of Lemma 10 all minimizers have the same counts between $\tau_1$ and $\tau_2$. So $D_k^+(J_i)=D_k^-(J_i)$ for all $i$, and the sum is $D_k(J)$. Off this event $\sum_iD_k^+(J_i)\le N(J)$. So $\frac1\lambda\psi_k^\pm(\lambda)=\mathbb ED_k(J)+o(1)$. The change of windows is Lemma 2.
For good $\lambda$ there is nothing to repair, since $D_k^+=D_k^-$ almost surely by Lemmas 5 and 6. The theorems use only good $\lambda$. (For $\lambda\to\infty$ a unit $u$-cell contains many blocks. There the sums over blocks bound $D^+$ from above and $D^-$ from below, and both have the same limit.)

### 6. Lemma 5, Step 3: the range of $e$. Minor

*Place.* "Step 1 and the construction also work for $\lambda$ in a real neighbourhood of 0, if $e$ stays in a compact subset of $(0,\infty)$."

*Problem.* For $\lambda=0$ the chain has left end $1-\frac S{\sqrt e}$. For $e\le S^2$ it leaves $(0,1)$ and meets the pole of $\frac\lambda x$.

*Repair.* "a compact subset of $(S^2,\infty)$". Only $e$ near $\frac{S^2}{(1-l)^2}>S^2$ is used later. Add that for small $\lambda>0$ the local solution is the chain of step 2, because the left end in step 1 is unique.

### 7. Lemma 9: the order of the small numbers. Minor

*Place.* "$\eta$ is as small as we like."

*Problem.* The bin that starts within $\eta$ of $s$ ends within $\eta'$ of $t^*$, and $\eta'$ is the $\eta$ of the next bin. Each step needs $\eta$ small against $\eta'$: $\eta<\frac{\eta'}8$ and $2\eta<\frac{\delta_1}2$. So the numbers cannot be chosen from left to right.

*Repair.* There are finitely many greedy bins. Choose $\eta'$ for the last one first and go backwards. At the start $\eta=0$ is allowed. Then take $\epsilon_0(\omega)$ as the least of the finitely many bounds.

### 8. Small points

* *Section 7, step 8.* The exceptional event has probability at most $Cn^{-7.5}$ for fixed $n$, and $m/A_n\le Cn^{1/3}$. So the ratios converge in $L^r$ for every $r\le20$, not only in $L^1$. For all $r<\infty$ one needs an arbitrary power in place of $n^{-9}$ in [V, Lemma 5] and [U, Lemma 4]. Their proofs seem to give it with larger constants. I did not write this out.
* *Lemma 4.* "both models" and $Cn^{-8}$: with the factor $C\sqrt n$ for fixed $n$ the crude count gives $n^{-7.5}$. This is harmless.
* *Lemma 5, Step 5.* Say that the inner knots of a chain lie in different closed gaps, and that two knots never coincide. All $c_i\ge1$, and a bin of length zero has infinite cost. This is why each knot may move alone, and why the moved chain keeps its counts.
* *Lemma 6.* State that at most finitely many bins occur (at most $N(\mathcal W)$ occupied ones, and the empty ones at the right end can be merged). This is needed for the limit along a subsequence.
* *Section 9.* [U, Lemma 4] is no longer "being refereed". The [report](unbounded-densities-referee.md) finds it correct.
* *Section 9, row "Window limit".* Add the third hypothesis of finding 1.

## 2. What I verified

### 2.1 Lemma 11, contents

I went through [B, sections 3 to 7] with one window in place of $[0,n]$ and $\mathsf L=\log\mathsf N$.

* *Units.* $\frac{dB}{dy}=\frac H{nf}$, so $\int(u')^2dy=\int\frac{(H-nf)^2}{nf}dx$. Divided by $nf(x)$ the cost is this, up to a factor 2. It has bounded moments. Right.
* *Tube.* One root of length $C_R\mathsf N$. At depth $j$ at most $1+2\mathcal E$ cells are selected from $2^j$. Hölder's inequality gives $C_R2^{j/4}\cdot r\sqrt{\mathsf N}\,2^{-j/2}$. The sum over $j$ converges. The random number of cells is allowed, since only $\mathbb E(1+2\mathcal E)^{3/4}(\sum Q_J^4)^{1/4}$ occurs.
* *Logarithms.* It is essential that all union bounds run over the window only, because $\mathsf N$ can grow more slowly than any power of $\log n$. The number of pairs of a block and a level is polynomial in $\mathsf N$, as $|u|\le C_R\mathsf N$ off an event of probability $\mathsf N^{-10}$. So $\mathsf L$ suffices everywhere. Right.
* *Exceptional event.* $\mathbb E[N(\mathcal W)\mathbf 1]\le C_R\mathsf N\cdot\mathsf N^{-5}$. Right.
* *Forced contact.* [B, Lemma 1] with a cut to the left of the contact, since $f$ falls. The window $V$ around the contact is open and has no observation. Right.
* *Bound.* Bad blocks: $\mathcal E\,b/\delta^2$ blocks with $Cb$ ranks each, so $\mathcal E\,\mathsf L^{32}$. Active blocks: $\mathbb E\mathcal J\le C_R(1+\sqrt{\mathsf N}\,\mathsf L^{-7/2})$. So the other terms are $\sqrt{\mathsf N}\,\mathsf L^{-5/2}$ and $\sqrt{\mathsf N}\,\mathsf L^{-5/4}$. All are $o(\sqrt{\mathsf N})$. Right.
* *Ends of $J$.* A bin is counted by its first observation, a rank by its leftmost knot. As ranks increase, the two rules differ by at most one bin at each end of $J$. The cut blocks add $Cb$. Right.

### 2.2 Lemma 5

* *Step 1.* I rederived $E_l$, $E_r$ and $\partial_aE_r=\frac{2H}{b-a}(H+g(a)+g(b)-2\bar g)$. The limits at $a\uparrow b$ and $a\downarrow0$ are right.
* *Steps 2 and 3.* The domain $(0,\infty)\times\mathbb R$ is connected. $\partial_l(l\,W_{\mathbf c})=e_{\mathbf c}$ is right. The stationary chain is within $O(\lambda^2)$ of the minimum of the first sum, because that sum has a positive definite Hessian at $\lambda=0$. So the error is $O(\lambda^3)$.
* *Numbers.* With 30 digits, $l=0.3$ and $\mathbf c\in\{(1,2),(2,1),(1,1,1),(3)\}$: $\lambda^{-2}\bigl[W_{\mathbf c}-\frac1h(S-\lambda\log\frac1l)^2\bigr]$ at $\lambda=10^{-4}$ equals $-K_{\mathbf c}$ to six digits ($-2.265507$, $-2.189029$, $-2.285754$, $-2.070786$). The order of the counts matters, as claimed. $\partial_l(lW_{\mathbf c})-e_{\mathbf c}$ was below $10^{-14}$.
* *Singularities.* At $\tau=-s_i$ both terms that contain $\tau+s_i$ have positive weights, so $\log^2$ does not cancel. The sum $S$ is the same, so equal sets $\{s_i\}$ give equal counts.
* *Step 4.* The zero set of an analytic function that is not zero identically is a null set in the plane. Fubini and the countable number of pairs are used correctly. $e\mapsto g_{\mathbf c}(\lambda,e)$ is locally Lipschitz, so null sets go to null sets.
* *Step 5.* At a point where $V_{\mathbf c}$ is differentiable, the moved chain bounds $V_{\mathbf c}$ from above and touches it. So the two derivatives agree. The signs of $F_k$ for left and right counts are right. Almost everywhere on $\{V_{\mathbf c}=V_{\mathbf c'}\}$ the gradients agree. A knot with $F_k\ne0$ is common to both chains with the same count. **So the parts between cuts have the same sums**, and Step 3 applies to them. On a part both restrictions are minimizers, so their costs agree. The gradient argument for the part gives equal last energies. There are finitely many parts and count vectors, and the observations of a part have a joint density. So $Z$ is a null set. For the full statement take the countably many choices of two observations in a window.

### 2.3 Lemma 6

The intensities converge uniformly on a window of fixed $u$-length. So the processes converge in total variation. $f$ decreases strictly, so heights do not increase to the right, and empty bins occur only after the last bin of positive height. The limit of minimizers is a minimizer, since occupied bins have lengths bounded below. The common value does not depend on the subsequence, by Lemma 5. The bound $N(J)$ is integrable, uniformly. $\psi_k^\pm$ is continuous at almost every $\lambda$, so it is Lebesgue measurable.
*Use in step 5 of section 7.* No uniformity over cells is needed. The cell mean is a step function of $v$. It converges for almost every $v$ and is bounded by $C_M$. The windows with $r_n$ blocks contain every window of fixed radius $R$ for large $n$, and Lemma 2 compares them.

### 2.4 Lemmas 7 to 10

* *Lemma 7.* The first $k$ with $N(\frac k2)=k$ is the size, because the walk goes down by at most one. The case $j=1$ gives size 1 and is counted in $q_1$. I rederived the hitting probability, the binomial mean, the generating function and both means.
* *Lemma 8.* The greedy bin at $x_1$ ends before $x_1+\frac B2$. The next start is more than $\frac12$ before $\tau$, as $G\ge2B+8$. Right, also for a bin with $c=0$ at $x_1$.
* *Lemma 9.* I rederived all bounds. *Case 1:* before the greedy end $c-2(t-s)$ is positive. On each earlier gap its infimum is at the right end and is not zero for almost every $\omega$. On the last gap it is at least $2\eta'$. With empty bins before $l$ the $y$-length of $[l,t)$ is only smaller. *Case 2:* both choices of $l$ are covered, also $l>t^*$. Then the gain of $Q$ has the larger order $\frac1{x(t')}$, $t'=t^*+\frac{\eta'}4$. $\epsilon_0(\omega)$ does not depend on $x(\cdot)$.
* *Lemma 10.* In the coordinate $y$ the B-blocks have length $G_0$, and their event and guards are conditions on counts and $y$-lengths only. $\lambda\le\kappa_0$ is all that is needed about $x$. The direction is that of growing $x$ at a pole too. By Lemma 8 the greedy sequence far from the left end is a stationary function of the process, so its densities are those of the renewal process.

### 2.5 Lemmas 1 to 4

* *Windows.* The proofs of [T, Lemmas 1, 2 and 4] use only bins that start or end near the block and stay in the window. The knots $l_0$ and $k$ in [T, Lemma 4, Step 2] exist, because the left end of the window is a knot. The guards ask for fewer intervals. In $S(\lambda)$ [T, (2.4)] is false, but it is used only for the end pieces.
* *Poles.* [U, Lemma 4] is what is needed: every bin with $l<0$ that reaches the row contains $[0,x_+]$. It is refereed.
* *Lemma 4.* The conflict graph of the windows has degree at most $C\log^3n$. Rosenthal's inequality gives $C_q\sqrt n$ per class, since $\sum y_j\le n$. So $n^{0.6}$ has a failure probability smaller than any power, for large $q$. The window events for all cells cost $Cn\,e^{-c\log^{3/2}n}$.
* *$p=1$.* Cells of $y$-length one and B-blocks of $y$-length $G_0$ meet boundedly many of each other, however $\lambda$ varies.

### 2.6 Section 2

I checked both directions of (T) if and only if $I(f)<\infty$, for infinite ends and for points $z$, with $\theta_*=0$ and $\theta_*=\infty$ included. $\theta=1+\frac{L'}L$ at infinity and $1-\frac{L'}L$ at $z$. $p_*<\infty$ implies that the end is critical. $p(f)$ is the smallest index. An end that is not critical has $p_*=\infty$.
*At the threshold.* For $L=u^{3/2}\log^su$ the integral $I(f)$ is finite near the end iff $s>\frac32$, and the moment of order $\frac12$ iff $s>1$. So neither of the two decides the other for $1<s\le\frac32$. The note claims nothing there, and the law is Borel in both cases.

### 2.7 Section 7

(K1) to (K4) are Karamata's theorem, with the right constants. I rederived $C_p$, the factor $\frac1p$, and $\delta(\epsilon,M)\sim C(M^{2/3-1/p}+\epsilon^{1-1/p})$. The uniformity in steps 4 and 6 by contradiction is right: a violating sequence has $n\to\infty$, so $r_n\to\infty$. In step 6 $\lambda$ on the windows is at most $2\epsilon$ and tends to 0 along the sequence. The rest of the line has at most $Cn^{2/3}$ bins by [L, Lemma 7], whose proof is local. The leading total is of larger order in all three cases. Ends with larger index are smaller by a power of $n$. Borel and Cantelli over $n$, $k$ and rational $\eta$, and then the argument for probability vectors, give the theorem uniformly in $P$. Continuity in $p$ is right.

*Examples.* $\frac23\kappa(cn)^{2/3}\log n$: $L=\frac{u^{3/2}}c$, $a_n=(cn)^{2/3}$, $\int_1^{a_n}\frac{du}u=\frac23\log n+O(1)$. $\frac{\sqrt e}2\,\frac{cn}{\log n}$: $\int_{a_n}^\infty\frac{c\,du}{u\log^2u}=\frac c{\log a_n}$ and $\log a_n\sim\log n$. The row with $\log_{j-1}n$ is right as well.

## 3. Independent numbers

My own programs, not kept in the project.

**Sparse law.** $2\cdot10^6$ greedy bins from exponential gaps. Mean length $1.21290$, predicted $1.21306$.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Simulated | 0.90980 | 0.04610 | 0.01851 | 0.00951 | 0.00550 | 0.00338 | 0.00218 |
| $q_k$ | 0.90980 | 0.04598 | 0.01859 | 0.00952 | 0.00547 | 0.00338 | 0.00218 |

All differences are below one standard error. $\sum q_k=1$ and the mean $2e^{-1/2}$ hold to 15 digits (sum over $k<140$).

**Stationary model.** The recursion from large to small $x$ on observations with both counts and free knots. All costs are kept as a sign and a logarithm, so nothing underflows. Free knots: 4 or 5 grid points per gap. Then, up to 10 times, the places where the fitted line meets the count and the local optima of the knots are added. For $\lambda=1$, 0 to 12 refinements and grids of 4 and 8 points changed the count by less than 1 percent. This is a heuristic optimizer too.

| $\lambda$ | Bins | $\psi/\lambda$ (SE) | note | $k=1$ | note | 2 | note |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.2 | 7010 | 0.784 (0.006) | 0.779 | 0.873 | 0.872 | 0.070 | 0.072 |
| 0.8, two runs | 12469 | 0.683 (0.004) | 0.682 | 0.781 | 0.774 | 0.134 | 0.138 |
| 3, two runs | 6767 | 0.522 (0.005) | 0.524 | 0.575 | 0.583 | 0.221 | 0.219 |
| 12, five runs | 5626 | 0.346 (0.005) | 0.343 | 0.431 | 0.428 | 0.200 | 0.194 |

**Lemma 9 directly.** Share of greedy bins (same first observation and same size) that occur in the computed minimizer: $0.996$ for $\lambda=0.01$ and $0.9987$ for $\lambda=0.0005$, but $0.88$ for $\lambda=0.2$ and $0.36$ for $\lambda=3$.
**$p=1$ with $\lambda$ not constant.** $L=u\log^2u$, $n=1000$, bins with $\lambda<0.02$, 3949 bins: $0.835$ per unit of $y$ (SE 0.009, predicted $0.824$), shares $0.912$, $0.048$, $0.017$ for $k=1,2,3$, and $0.998$ of the greedy bins are found. This supports that only (5.1) matters.

**$C_p$.** From the note's table of $\psi$ I recomputed $C_p$ for $p=1.05,1.1,1.2,1.25,1.3,1.4$: $18.7$, $10.7$, $7.4$, $7.2$, $7.5$, $10.9$, and shares of singletons $0.847$, $0.787$, $0.678$, $0.627$, $0.577$, $0.478$. They agree with section 8 up to $0.002$. A whole sample with $L=u^{1.25}$, $n=100$ (14 samples, without the last 31 expected observations) had 191 bins against 183 predicted, and a share of singletons of $0.704$ against $0.703$. The excess has the sign that the note describes.

## 4. What I could not check

* The proofs of the quoted notes. I read the quoted sections of [L], [T], [V], [D], [B], [U] and [M] for their hypotheses, and took their results as given. I did not go into [H1] or into the Lean files.
* The facts on o-minimal structures (Pfaffian closure, monotonicity theorem). They are quoted in [NL].
* Lemma 11 by numbers. At $\lambda=400$ the note's own simulation is still far from the limit ($0.68$ against $\kappa\approx0.52$), and I did not go beyond $\lambda=12$. So the case $p=\frac32$ rests on the proof alone. The numerical value of $\kappa$ does too on earlier simulations.
* The simulated pole rows of section 8.
* The remarks in section 10 on densities that are not tame. They are labelled as expectations.
