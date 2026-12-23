# Referee report: variance-all.md

Scope: the whole note. [V], [H1], [D], [H] as there. Written by a fresh reader, not an author of these notes.

**Outcome.** I found no fatal error and no counterexample. **Theorems 1, 2 and 3 and Lemma 9 are correct.** Several passages need repairs. All repairs are below, and none changes a statement.
The most serious point is that **the forced-knot lemma for slopes in $[1,2A]$ has no written proof anywhere**. Theorem 1 rests on it. It is true. A full proof with explicit constants is in [section 3](#3-the-forced-knot-lemma-for-slopes-in-1lambda).

The class can be enlarged with the same proof. $H^1$ is not needed, absolute continuity on each piece is enough ([section 6](#6-a-larger-class-and-a-simpler-statement)). This gives the headline:

> Let $f$ be a bounded density on $[0,1]$. Let $[0,1]$ be a finite union of intervals on which $f$ is convex or concave, and let $f$ be constant on no interval. Then $\operatorname{Var}m^\pm\sim vn$, with the normal limit.

## 1. Verdicts

| Item | Verdict |
|---|---|
| **Theorem 1** | **Correct**, given section 3 below and R2, R3 |
| **Theorem 2** | **Correct.** The row argument is legitimate but only asserted (section 4). Item 3 has a cleaner proof (R5) |
| **Theorem 3** | **Correct**, after two small repairs (R6) |
| Units, $\varphi$, $\lambda=1\pm\varphi/\sqrt N$, $V(J)$ | Correct |
| [V, Lemma 3] for slopes in $[1,2A]$ | True. Unproved in the notes. Proof in section 3 |
| Order of the constants | Correct, no circle (section 2) |
| Lemma 1 | Correct |
| Lemma 2 | Correct |
| Lemma 3 | Correct, given section 3 |
| Lemma 4, left guard and case (i) | Correct, with one definition to fix (R1) |
| Lemma 4, case (ii) | Correct |
| Lemma 4, independent trials, resampled version, different $U$ | Correct |
| Section 5: cheap cells, top, bottom | Correct |
| Section 5: the set $T'$ | Correct with a repair (R2) |
| Section 5: greedy cells, runs of steps | Correct |
| Section 5: windows, gaps | Correct. One word is wrong for half of the $U$ (R4) |
| Lemma 5 | Correct |
| Section 6, passage to fixed $n$ | Correct with a repair (R3). "Only $C_f$ steps" is false as written |
| Lemma 9 | Correct |
| Section 9, heuristics and simulation | Labelled as heuristic. Read, not repeated |

## 2. Lemma by lemma

**Lemma 1. Correct.** The inserted points save $cn^2w_n\cdot k_1^2w_n^2=c_fn\log^3n$. All four new parts have length at least $w_n/4$, so their noise is $O_f(n\log n)$. Other splits do not raise the bias. It uses only $F<\infty$ and $k\ge k_1>0$ near $\beta$, so $k$ may be unbounded there.

**Lemma 2. Correct.** I rederived every constant.

* $\frac{A\theta}{1-\theta}=\frac{1/5}{1-1/(5A)}\le\frac14$. The mean over $[p_2,r]$ is $\frac{S-\theta\mu}{1-\theta}$ with $0\le\mu\le\frac S4$. So it lies between $(1+\frac{3\theta}4)S$ and $\frac54S$.
* If $|g(p_1)|<\frac{\theta S}4$, then $g(p_2)\ge(1+\frac{3\theta}4)S-(1+\frac\theta4)S=\frac{\theta S}2$. Nothing about $f$ on the left is used.
* $|M_1|\le|g|+M_2\le C|g|$ holds for both signs of $g$. So $V(l,p)\le CH_1|g|$, also if $f$ is huge or zero on the left.
* The constants $C$ depend on $A$ only, not on $R$: $\varphi(x')\le2A(2R+4)$ and $S\ge\frac R8$, so the ratio is bounded for $R\ge1$.
* *Order.* $\kappa=\kappa(A)$. $M,C_1$ from section 3, functions of $A$. $B_1$ from $\kappa$ and the bounds for the rate. $R$ from $\frac{c_A}4R^2\ge2(M+2+\frac{3R}8)+2B_1$. $\rho,\gamma$ depend on $A$ only. $p_0$ and $n_0$ come last. $B_1$ does not need $R$, because the right guard uses only $\varphi\ge1$ at $e_r$. There is no circle.

**Lemma 3. Correct.** With $x'=\tau\pm\frac R2$ the distances to the ends of the bin are at least $\frac R2-2\ge\frac R4$ for $R\ge8$. The shape needs $[\tau-R,\tau+R]\subset I$, which holds. In a problem on a subinterval a bin with $r>\beta$ would still contain $[\beta-w_n,\beta]$, so Lemma 1 applies there too.

**Lemma 4. Correct, with one definition to fix.**

* *Exponential bound.* $\mathbb Ee^{\mu W_v-\mu^2v}\le1$ if $\mu\varepsilon\le1$. So $\Pr(\exists v:|W_v|\ge b+\mu v)\le2e^{-\mu b}$. Correct for either direction of time.
* **R1.** *Left guard.* Let $s$ be the distance from $y_j$ to the **left end** $y_{j-q}$, not to $I_{j-q}$. An interval $J$ that leaves the hull has $|J|\ge s$ with this $s$. If all $f_i\ge\frac12f_j$, then $s\ge cq$. If not, then $f_{j-q}<\frac12f_j$ by monotonicity, so $s\ge\sqrt{N_j}/(2A)$. This is what the text intends.
* *Case (i).* $\kappa\Psi\ge\frac{\kappa s^2}4+\frac\kappa4V$. Correct.
* *Case (ii), first alternative.* The blocks $I_i$, $j<i<j+q$, lie in $[e_r,e_r+s]$ and have length $(2R+4)\ell_i/\ell_j$. So the ratios have sum below $q^{1/2}$ for $q\ge4$. Among the last $q/2$ of them one is at most $2q^{-1/2}$. Then $\tilde k\ge cq^{3/4}$ from $y_i$ on. Correct.
* *Case (ii), second alternative.* $f_i<\frac12f_j$ means that $\varphi$ rises by $\frac12\sqrt{N_j}$. If this takes a distance below $N_j^{1/4}$, then somewhere $A\tilde k\ge\frac12N_j^{1/4}$, and $\tilde k$ is monotone. If it takes longer, then $s\ge cN_j^{1/4}$, and (i) gives $e^{-cN_j^{1/2}}$. Correct.
* *From $z$ on.* $S_j'$ holds, so $|W(e_r,z)|\le\frac12B_1+\kappa\int_{e_r}^z\varphi$. The increment from $z$ is at least $L=\frac12B_1+\kappa\Psi'(\sigma)$. Its time is at most $\sigma+\Psi'/\sqrt{N_j}$. Since $\sqrt{L/\Theta}=L/\sqrt{L\Theta}$ and $L\ge\frac12B_1$, this is at most $L/\mu$ with $\mu=c\min(\Theta,N_j)^{1/2}$. Then $\mu N_j^{-1/2}\le1$. Correct.
* *Sum.* $q^{3/8}\ge u^{3/16}$, so $e^{-cu^{1/8}}$ has room, also for the factor $\sqrt u$ of the union bound. $N_j^{1/8}\ge\log^{5/2}n$ gives $n^{-30}$.
* *Independence.* Hulls of blocks $3q$ apart are disjoint. A piece is a block or a gap between consecutive blocks. So it lies in at most one hull. Correct.

**Section 5, bottom. Correct.** $\operatorname{osc}(f)^2\le A^2F/(n\lambda_0)$. An interval of length $c\lambda_0$ is fine because $n(c\lambda_0)^2(Ac\lambda_0k)^2\le A^2c^4\lambda_0f$. Nothing is lost if $k\to0$ very fast. Then $\lambda_0$ tends to zero slowly, but $\sqrt{nF\lambda_0}=o(\sqrt n)$ is all that is needed.

**R2. The set $T'$: right end of a component.** The text shows $N^{3/2}\le2\Lambda_n^{3/2}$ only at ends where $f=f_j$. The end $z_0$ of $[\alpha,z_0]$ is not treated. *Repair:* $z_0$ is never the end of a component. Since $k$ is nondecreasing, $f(z_0-u)\ge f(z_0)-Ak(z_0)u$ for $0\le u\le\frac{f(z_0)}{Ak(z_0)}\le z_0-\alpha$. So
$$
\frac4n=P[\alpha,z_0]\ge\frac{f(z_0)^2}{2Ak(z_0)},\qquad\text{hence}\qquad N(z_0)^{3/2}=\frac{nf(z_0)^2}{k(z_0)}\le8A<\Lambda_n^{3/2}.
$$
So $z_0$ lies in $\{y\in A_j:f(y)<f_j\}$ for its $j$, and the component goes on until $f=f_j$. Also say: if levels are skipped because $k$ jumps, the next nonempty level still has a larger $f_j$.

The rest of the claim is correct. $k\ge\frac4{An}$ right of $z_0$. The number of fine intervals for given $i,j$ is at most $1+C(n4^i2^{-j})^{1/3}\le C\sqrt{\Lambda_n}$, and each has $nP\le C(n4^i2^{-j})^{2/3}\le C\Lambda_n$.

**Greedy cells and runs of steps. Correct.** $k$ at least doubles at each step that is not cut off by $c'$. So $\ell$ falls by the factor $(1.1/4)^{1/3}<0.66$ and $N$ by $(1.21/2)^{2/3}<0.72$. A run starts after a tame block, at $y_0$, at the end of a component of $T'$, or at the end of a window. In these four cases $N$ at the start is at most $2N_j$, $nF\lambda_0=o(n)$, $2\Lambda_n$, $CN_a$. No other start is possible. There are at most $C\log n$ components of $T'$, so their runs add at most $\log^Cn$.

**R4. "With $j$ the block before it".** This is right only where $k$ is nondecreasing. In a reflected $U$ the cells are chosen from right to left, and a run of steps belongs to the block **after** the gap. A gap that crosses a point between two sets $U$ can have a run on each side. *Repair:* $M_\Gamma\le C(\sqrt{N_j}+\sqrt{N_{j'}})+\dots$ with $j,j'$ the two neighbours of $\Gamma$. Each block is then charged by at most two gaps, and Lemma 5 does not change.

**Lemma 5. Correct.** The Hölder exponents are $6$ and $3$. The Schur bound does not see the sizes $\kappa_j$. The exceptional pieces enter as $\sum_\Gamma(\cdot)^2\le(\sum_\Gamma\cdot)^2=o(n)$. A block strictly between $i$ and $j$ that decouples the full problem also decouples the window problem.

**R3. End of the proof, cut at $x_0$.** "There are only $C_f$ steps" is false. Every window ends greedy intervals, and each of these can end with a step that is cut off. There are about $\log^{30}n/L$ windows near $x_0$. *Repair:* on one side of $x_0$, within $n^{-1/3}\log^{30}n$, all cells have length at most $C_fn^{-1/3}$, so there are at least $c_f\log^{30}n$ of them. A cell that is not a tame block is

* a step at which $k$ doubles: at most $C_f$ of these, since $k$ is bounded above and below near $x_0$,
* a cut-off step or an end zone next to a window: at most $C$ per window, and each complete window contains at least $cL\ge1$ tame blocks.

So at least $c\log^{30}n-C_f\ge\log^{25}n$ cells are tame blocks. By Lemma 4 one of them decouples off an event of probability $Ce^{-c\log^{25/8}n}+Cn^{-20}$. The rest is as in [H1, section 6]. The two problems on $[0,x_0]$ and $[x_0,1]$ are of class $\mathcal K$ with $U\ni x_0$ cut into two. The forced knot at $x_0$ replaces Lemma 1 at the new top. Each uses data of probability at most $1-c(x_0)$, so conditioning on $N=n$ costs a constant. The part $\sum_a\hat m_a$ concerns windows alone and is unchanged. **The passage to fixed $n$ is correct.**

**Lemma 9. Correct.** $\sum_c\frac{c(a+b-2c)}{ab}=\#\mathcal A+\#\mathcal B-2\operatorname{tr}\Pi_{\mathcal A}\Pi_{\mathcal B}$, and $(a^{-1/2}-b^{-1/2})^2=\frac{(a-b)^2}{ab(\sqrt a+\sqrt b)^2}$.

## 3. The forced-knot lemma for slopes in $[1,\Lambda]$

**Setting.** $\Lambda\ge1$. $\varphi$ is absolutely continuous on $[-R,R]$ with $1\le\varphi'\le\Lambda$ a.e. The bias of a bin $B$ of length $h$ is $b(B)=\int_B(\varphi-\bar\varphi_B)^2$. A knot is a pair $(t,W(t-))$ or $(t,W(t))$. A bin costs $\frac{(\Delta W)^2}h+b(B)$. Put $s=\frac14$ and
$$
M=5\Lambda^2,\qquad C_1=61\Lambda^2,\qquad \rho,\gamma>0\ \text{ with }\ \sigma:=\rho+\gamma\le\frac1{11000\,\Lambda^2}.
$$

**Shape.** $W,t$ are measured from $(\tau,W(\tau-))$, and $W(\tau)=\varepsilon>0$. For both $W(t\pm)$:

* (a) $W\ge\min(C_1|t|,M)$ for $0<|t|\le1$,
* (b) $W\ge-s(1+\rho)-\gamma$ for $1\le|t|\le1+\rho$,
* (c) $|W+s|t||\le\gamma$ for $1+\rho\le|t|\le R$.

(The upper bounds $W\le M+1$ in [V] are not needed for this lemma. They serve only the bound $B_0$.)

**Lemma.** Every cheapest chain of knots from a knot in $[-R,-2]$ to one in $[2,R]$ contains $T=(0,0)$, that is $\tau$ with its left count.

**Facts on the bias.** From $b(B)=\frac1{2h}\iint_{B^2}(\varphi(x)-\varphi(y))^2$ and the split identity:

* (B1) If $B$ is split into parts of lengths $h_1,h_2$, then $b(B)\ge b(B_1)+b(B_2)+\frac{h_1h_2(h_1+h_2)}4$. Here only $\varphi'\ge1$ is used.
* (B2) If $B'\subset B$, then $b(B')\le b(B)\le b(B')+|B\setminus B'|\,\Lambda^2|B|^2$. (Keep the height $\bar\varphi_{B'}$ on $B$.)

**Fact on the noise.** For real $x$ and $D>0$
$$
\frac{x^2}D=2sx-s^2D+\frac{(x-sD)^2}D .\tag{N}
$$

**Proof.** Suppose that a cheapest chain avoids $T$. Let $-a_0$ be its last knot $\le-1-\rho$ and $b_0$ its first knot $\ge1+\rho$. *Inside* knots have $|t|<1$. *Ring* knots have $1\le|t|<1+\rho$. Degenerate intervals have $b=0$. Put $\beta_r=b[0,1+\rho]+b[1+\rho,b_0]$, and $\beta_l$ in the same way on the left.

*Comparator.* Replace the chain between $-a_0$ and $b_0$ by the knots $-(1+\rho),T,1+\rho$. Drop $1+\rho$ if $D:=b_0-1-\rho<\gamma$, and the same on the left. I claim that its right half costs at most
$$
s^2b_0+\beta_r+7\Lambda^2\gamma .\tag{1}
$$
If $D\ge\gamma$, the noise is at most $\frac{(s(1+\rho)+\gamma)^2}{1+\rho}+\frac{(sD+2\gamma)^2}D\le s^2b_0+2s\gamma+\gamma^2+4s\gamma+4\gamma\le s^2b_0+7\gamma$. If $D<\gamma$, it is at most $\frac{(sb_0+\gamma)^2}{b_0}\le s^2b_0+2\gamma$, and by (B2) $b[0,b_0]\le b[0,1+\rho]+2\Lambda^2\gamma$.

*Case 1: no inside knot.* One bin is $[-a,b]$ with $a,b\ge1$. Its right end is a ring knot or $b_0$.

* Noise. If $b<b_0$, the drop of $W$ from $b$ to $b_0$ is $x\ge s(b_0-b)-(s\rho+2\gamma)$ by (b) and (c). By Cauchy–Schwarz and (N) the noise there is at least $2sx-s^2(b_0-b)\ge s^2(b_0-b)-2s(s\rho+2\gamma)$.
* Bias. The last bin before $b_0$ contains $[1+\rho,b_0]$ if $b<b_0$, and $b[0,b]\ge b[0,1+\rho]-2\Lambda^2\rho$ by (B2). If $b=b_0$, use (B1) at $1+\rho$. So in both cases the bias right of $0$, after a cut of $[-a,b]$ at $0$, is at least $\beta_r-2\Lambda^2\rho$.

The same holds on the left. The cut at $0$ frees $\frac{ab(a+b)}4\ge\frac{a+b}4$ by (B1). With (1), chain minus comparator is at least
$$
\frac{a+b}4-s^2(a+b)-20\Lambda^2\sigma\ \ge\ \frac38-20\Lambda^2\sigma>0 .
$$
This is a contradiction.

*Case 2: there are inside knots.* By (a) and $\varepsilon>0$ all have positive heights, since $T$ is not among them. Let $P=(p,y)$ be a highest one and $a_*$ the largest $|t|$ of an inside knot. Let $c$ be the next knot after the last inside knot $t_r$, and $t_r^+=\max(t_r,0)\le a_*$. Count on the right side the noise from $P$ to $b_0$ and the bias of the bins after $t_r$. On the left count the noise up to $P$ and the bias of the bins before the first inside knot. Nothing is counted twice.

Noise on the right. The length from $P$ to $b_0$ is at most $b_0+a_*$, and $W$ falls by at least $y+sb_0-\gamma$. By Cauchy–Schwarz and (N) it is at least $s^2b_0+2sy-2s\gamma-s^2a_*$.

Bias on the right. If $c$ is a ring knot, $b[t_r^+,c]\ge b[0,1+\rho]-2\Lambda^2(a_*+\rho)$ by (B2), and the last bin contains $[1+\rho,b_0]$. If $c=b_0$, use first (B1) at $1+\rho$. So it is at least $\beta_r-2\Lambda^2(a_*+\rho)$.

With (1) each side of the chain exceeds the comparator by at least
$$
\frac y2-\bigl(\tfrac1{16}+2\Lambda^2\bigr)a_*+X-10\Lambda^2\sigma,\qquad X\ge0. \tag{2}
$$
Here $X=X_r$ is any one term dropped above, and $X_l$ is its counterpart. The chain is cheapest, so the sum over both sides is at most $0$.

*Step 0: $a_*\le y/C_1$.* From (2) with $a_*\le1$ and $X=0$: $y\le\frac18+4\Lambda^2+20\Lambda^2\sigma<5\Lambda^2=M$. An inside knot at $t$ has height at least $\min(C_1|t|,M)$ and at most $y<M$. So $C_1|t|\le y$.

*Step 1: the neighbours are low.* Now $(\frac1{16}+2\Lambda^2)a_*\le\frac{33}{16\cdot61}y\le\frac y4$. So each side of (2) is at least $\frac y4+X-10\Lambda^2\sigma$. The sum over both sides is at most $0$. Hence
$$
y\le40\Lambda^2\sigma<\tfrac1{250},\qquad X_r,X_l\le20\Lambda^2\sigma<\tfrac1{500}. \tag{3}
$$
Claim: $1\le c\le2$ and $-1\le W(c)\le-\frac s2$.

* Let $c=b_0$. By (B1) at $1+\rho$ one may take $X_r=\frac14(1+\rho-t_r^+)(b_0-1-\rho)(b_0-t_r^+)\ge\frac18(b_0-1-\rho)$. So $b_0\le1+\rho+\frac8{500}<2$. By (c) $W(c)=-sb_0\pm\gamma$, which is in $[-1,-\frac s2]$.
* Let $c$ be a ring knot and $W(c)=-sc+z$. By (b) $W(c)\ge-1$. Suppose $z\ge\frac s2$. Apply (N) to the two stretches from $P$ to $c$, with length replaced by the larger $D_1=c+a_*\le2$, and from $c$ to $b_0$. The linear terms add up to the bound for the noise used above. The square of the first stretch remains. So one may take
$$
X_r=\frac{(y-W(c)-sD_1)^2}{D_1}=\frac{(y-z-sa_*)^2}{D_1}\ge\frac12\Bigl(\frac s2-y\Bigr)^2>\frac1{200},
$$
  against (3). So $z<\frac s2$ and $W(c)<-sc+\frac s2\le-\frac s2$.

(The distance $b_0-c$ may be arbitrarily small. It occurs nowhere.)

So the neighbours of the inside knots are $(b',-h')$ and $(-a',-h)$ with $1\le a',b'\le2$ and $\frac s2\le h,h'\le1$.

*Step 2: replace all inside knots by $T$.* On the right the noise from $P$ to $b'$ was at least $\frac{(y+h')^2}{b'+a_*}$ and becomes $\frac{h'^2}{b'}$. It falls by at least
$$
\frac{2yh'}{b'+a_*}-\frac{h'^2a_*}{b'(b'+a_*)}\ \ge\ \frac{sy}3-a_*=\frac y{12}-a_* .
$$
By (B2) the bias rises by at most $4\Lambda^2a_*$, and not at all if $t_r\le0$. The same holds on the left. Other bins between inside knots only disappear. The total saving is at least
$$
2\Bigl(\frac y{12}-(1+4\Lambda^2)a_*\Bigr)\ge2y\Bigl(\frac1{12}-\frac{5\Lambda^2}{61\Lambda^2}\Bigr)>0 .
$$
This includes the single inside knot $(0,\varepsilon)$, where $a_*=0$ and $y=\varepsilon$. So the chain was not cheapest. $\blacksquare$

**Remarks.**

1. No constant depends on $R$. So the order in section 2 of the note is legitimate, and $M$ in $B_0=M+2+\frac{3R}8$ is fixed before $R$.
2. The remark in [V] is right about what changes. It is not a proof. The quantities to check are the independence of $R$, the errors proportional to $a_*$, and the ring knot. Identity (N) makes the ring knot shorter than in [V], and the bound $z\le M+2$ is no longer needed.
3. *Probability.* [D, Lemma B] works for any fixed $C_1,M,\rho,\gamma,R$ and rates in $[\frac12,2]$. The tube (a) to (c) is not empty with $W\le M+1$ for $|t|\le1+\rho$. In a tame block the rate is $1+O(\Lambda_n^{-1/2})$. So $p_0=p_0(A)>0$.
4. *Numerical check.* Exact shortest paths over about 310 candidate knots with (a) sharp, $R=8$, inside knots down to $|t|=10^{-9}$, $\varepsilon=10^{-6}$. The slope switches at random between $1$ and $\Lambda$, or is $\Lambda$ inside and $1$ outside, or the reverse. 15000 to 18000 pairs of end knots per parameter set. This tests the statement and proves nothing.

| $\Lambda$ | $C_1$ | $M$ | $(\rho,\gamma)$ | $T$ not forced |
|---:|---:|---:|---|---:|
| 4 | 976 | 80 | $\rho=\gamma=2.5\cdot10^{-6}$, and $(10^{-3},10^{-4})$ | 0 |
| 10 | 6100 | 500 | $\rho=\gamma=4\cdot10^{-7}$, and $(10^{-3},10^{-4})$ | 0 |
| 4 | 2 | 80 | $(10^{-3},10^{-4})$ | 60% |
| 10 | 2 | 500 | $(10^{-3},10^{-4})$ | 72% |

## 4. Theorem 2: rows of blocks through several windows

**The use of [H1, Lemma 4] is legitimate.** [H1, section 7] says that it uses Lemma 4 only for blocks of one window. The note uses more and gives one clause as a reason. The clause is right: the proof of [H1, Lemma 3] needs only (2) at the two points. The following direct argument is simpler and needs neither Lemma 3 nor the term $n^{-60}$.

**Lemma R.** Let $f$ be a density on $\mathbb R$, and $G,L$, the windows and the block events $S_x$ as in [H1, sections 3, 4]. Order all blocks of all windows from left to right. In the Poisson model, for $n\ge n_0(G,L)$, the probability that $S_x$ fails for $u$ consecutive blocks is at most $Ce^{-c\sqrt u}$. The same holds for "$S_x$ for the data and for the data with one other piece resampled". The pieces are these blocks and the gaps between consecutive ones, including the two unbounded gaps. $C,c$ are absolute.

*Proof.* Let $\delta_n=\sup d_n\ell$ over the windows, so $\delta_n=O_G(n^{-1/3}\log n)\to0$.

1. *Units.* Let two blocks lie in windows $I_a,I_b$ with a distance at most $\delta_n$. Then $|x_a-x_b|\to0$ uniformly, and $x_a,x_b\in G$. On $G$ the numbers $f$ and $f'$ are uniformly continuous and bounded away from $0$. So $\ell_b/\ell_a=1+o(1)$ uniformly. Nothing is asked of $f$ between the windows.
2. *Rate.* By (7) $f\le2f(x_a)$ almost everywhere within $\delta_n$ of $I_a$, also in the gaps.
3. *Truncation.* Let $q=\lceil\sqrt u\,\rceil$, and let $H_j$ be the hull of the blocks $j-q,\dots,j+q$. Let $S_j'$ be $S_j$ with the guards required only for intervals inside $H_j$. A guard condition that is not in $S_j'$ concerns an interval that leaves $H_j$ and has length at most $d_n$ units. So it passes over $q$ blocks, all within $d_n$ units of block $j$. By 1 its length is at least $cq$ units. By 2 and the exponential inequality such a violation has probability at most $Ce^{-cq}$. If the $q$-th neighbour is farther away than $d_n$ units, nothing is truncated.
4. *Trials.* $S_j'$ depends on the data in $H_j$ only, and has probability at least $p>0$. Take $c\sqrt u$ blocks that are $2q+1$ apart, with their hulls inside the row. The hulls are disjoint. A piece is one block or one gap between consecutive blocks. So it lies in at most one hull. Omit that $j$, or ask for the guards for both data sets. All trials fail with probability at most $(1-p)^{c\sqrt u}+C\sqrt u\,e^{-cq}$. $\square$

With this, [H1, Lemma 6] gives $\operatorname{Var}T_K\le C\sum_aN_a+C$. Three facts are used for general $f$, and all hold. (a) A block with $S_x$ forces a knot off $\Xi$, whatever $f$ is elsewhere [H1, Lemma 2 and section 7]. (b) $\|m_j\|_3\le C\sqrt{N_a}$ is a local bound, by [H1, (6)]. (c) If a gap is resampled, only counts in window blocks are compared, so the size of the gap does not matter. On the exceptional event all counts are at most $CN$.

**Fixed $n$ in item 1.** The note says that the passage "uses only counts in window blocks near $x_0$". The *counts* are in window blocks. The *decoupling* must not rely on windows near $x_0$: cells near $x_0$ can fail the condition with $\vartheta_n$, and $h_n$ may be smaller than $\ell_0\log^6n$. *Repair:* $x_0$ is a density point of $G$. So on each side one can choose at least $c\log^6n$ disjoint good blocks centred at points of $G$ within $\ell_0\log^6n$ of $x_0$, in windows or not. Lemma R holds for this row with the same proof. One of the blocks decouples the full and the cut problem off an event of probability $Cn^{-9}$. Then proceed as in [H1, section 6].

**Item 2. Correct.** $V_a\mathbf 1_{\rm kept}$ is local and has second moment at most $C_LN_a^2$. The sum over $O_{G,L}(n^{1/3})$ windows with dependence range $O(\log n)$ has variance $O(n^{5/3}\log n)=o(n^2)$. The conditional Lyapunov bound is right. The convolution on $[-\infty,\infty]$ is harmless, since mass at $\pm\infty$ stays there.

**R5. Item 3. Correct, but the order of limits should be made explicit.** The proof fixes $\epsilon$, lets $n\to\infty$, and then says "$\epsilon\to0$ along $K_n$". The needed $n_0(\epsilon)$ depends on the speed of the assumed limit theorem for $m$. This is allowed only because $K_n$ may depend on $f$. The following proof works for one sequence $K_n$ chosen in advance, and it gives items 2 and 3 at once.

*Repair.* Choose $L_n\to\infty$ and $G_n\uparrow$ so slowly that
$$
\frac{\operatorname{Var}m(K_n)}n\to vp,\quad \liminf\mathbb E\sigma_n^2\ge vp,\quad\operatorname{Var}\sigma_n^2\to0,\quad n^{-3/2}\,\mathbb E\sum_{\rm kept}|X_a-\mathbb E(X_a|\mathcal G')|^3\to0 .
$$
For fixed $L,G$ these hold up to errors that vanish as $L\to\infty$, $G\uparrow$, so such a choice exists. Since $n\,\mathbb E\sigma_n^2=\mathbb E\operatorname{Var}(\tilde m(K_n)|\mathcal G')\le\operatorname{Var}\tilde m(K_n)$, in fact $\mathbb E\sigma_n^2\to vp$. So $\sigma_n^2\to vp$ in probability. Hence for each $t$
$$
\mathbb E\,e^{it(m-b_n)/\sqrt n}=e^{-t^2vp/2}\,\mathbb E\,e^{itY_n}+o(1).
$$

* *Item 2:* every limit law is $N(0,vp)*\nu$ with $\nu$ a limit law of $Y_n$ on $[-\infty,\infty]$. (On the extended line use the conditional distribution functions, which converge uniformly.)
* *Item 3:* the limit is $N(0,vp)$ if and only if $\mathbb Ee^{itY_n}\to1$ for all $t$, that is $Y_n\to0$ in probability. By (1) of the note $\operatorname{Var}R_n\le\operatorname{Var}\tilde m(K_n)-n\,\mathbb E\sigma_n^2=o(n)$. So this is the same as $(m(K_n^c)-b_n')/\sqrt n\to0$ in probability with $b_n'=b_n-\mathbb ER_n$.
* *Variances:* $\operatorname{Var}\mathbb E[\tilde m|\mathcal G']=\operatorname{Var}\tilde m-n\mathbb E\sigma_n^2$, which is $o(n)$ if and only if $\operatorname{Var}m\sim vpn$. Again use (1).

## 5. Theorem 3 and the examples of class $\mathcal K$

**Theorem 3. Correct.** $\|\cdot\|_*$ is a seminorm, and $\|X\|_*^2=\frac12\mathbb E(X-X')^2$ with $X'$ after resampling $M$. Efron–Stein with $M$ as one piece gives $\operatorname{Var}m(g_k)\le\|m(g_k)\|_*^2+C\nu_k$. The planted copy has exactly the law and the costs of $g_k$ at sample size $\nu_k$. $f\in H^1$ because $\sum2^ke_k<\infty$ and the connecting pieces have energy $O(2^k16^{-k})$.

**R6. Two small repairs.**

* *"All points of the outer thirds are good for $g_k$ (at distance $C\ell$ from the ends)".* This is false within $d_n\ell$ of $\frac13$ and $\frac23$. There (2) sees the arbitrary middle part. *Repair:* use good blocks only in $[0,\frac14]$ and $[\frac34,1]$, and read $[\frac14,\frac34]$ for $[\frac13,\frac23]$ in step 1. There are still at least $c\log^{10}\nu_k$ good blocks in $[\frac19,\frac14]$. The other steps use only $[0,\frac19]$ and $[\frac89,1]$. Use the same $d_n$, with $n=n_k$, for both problems.
* *"Note $\nu_k\ge16^k$".* The condition $\nu e\ge\log^{30}\nu$ is empty near $\nu=1$. *Repair:* $\operatorname{Var}m\le\mathbb EN^2=\nu+\nu^2$. So $\nu_k\ge4^k-1$, hence $\log\nu_k\ge1$ for $k\ge2$, and then $\nu_k\ge16^k$ follows.

The table entry for Theorem 3 should name the range $ne\ge\log^{30}n$. "All almost flat densities" says more than is proved.

**Class $\mathcal K$, examples.**

| Example | In $\mathcal K$? | What happens in the proof |
|---|---|---|
| $f'=\pm e^{-1/\lvert x-x_0\rvert}$ near an interior point $x_0$, with or without a change of sign | Yes, cut at $x_0$, $k=\lvert f'\rvert$ near $x_0$, $A=1$ | $x_0$ is the bottom of both $U$. $\lambda_0\asymp1/\log n$, so the bottom has a count of size $\sqrt{n/\log n}=o(\sqrt n)$. The first cells have $N\asymp n/\log n$. They are paid by $nP$ of the small remaining set |
| $f(0)=0$, $f$ convex at $0$ ($x$, $x^2$, $e^{-1/x}$) | Yes | $f$ increasing with $f(\alpha)=0$. This is the only case with $T'\ne\emptyset$ |
| $f=c(1-x)^a$ near $1$, $\frac12<a<1$ | Yes | $f$ decreasing, $\beta=1$, $k\to\infty$. $f(y)\ge k(y)(\beta-y)$ gives $N^{3/2}\ge c_fn^{1/3}\log^2n$ |
| Same with $0<a\le\frac12$ | No, not in $H^1$ | Covered by section 6 below |
| $f'$ unbounded at an interior point, $\lvert x-x_0\rvert^{-b}$, $b<\frac12$ | Yes | Top of both $U$. $w_n$ is long compared with the units there. Its cost is $o(n)$ by [H1, (3)] |
| $f'$ a monotone step function with infinitely many steps, accumulating at $0$, at $\infty$ or at a finite slope | Yes, $k=\lvert f'\rvert$, $A=1$ | Only steps where $k$ doubles matter. A step of $f'$ by any factor is allowed |
| $c\le\lvert f'\rvert\le C$, finitely many turning points, $f'$ measurable | Yes, $k=c$, $A=C/c$ | No good points needed for the forced knots. (7) holds a.e. for fixed $f$, so windows exist |
| Zeros of $f$ inside $(0,1)$ | Yes | Zeros are ends of sets $U$ |

So the list after Theorem 1 is right. One sentence is too broad: "*Not covered:* monotone $f$ with infinitely many alternations of steps and plateaus". If all slopes are between $c$ and $C$ this **is** covered. Not covered are alternations with unbounded ratios of slopes.

*Numerical check of the accounting.* Greedy cells for one $U$, with $R=2$ and $\Lambda_n$ replaced by $30$. Normalizing constants of $f$ are left out. The constants of the proof are not visible at such $n$. Shown is $n^{-1/2}\sum\sqrt{N(y)}$ over all steps.

| Density near the special point | $n=10^6$ | $10^9$ | $10^{12}$ | $10^{14}$ |
|---|---:|---:|---:|---:|
| $f'=e^{-1/x}$, $f(0)>0$ | 1.44 | 1.31 | 1.22 | 1.11 |
| $f=2x$ | 0.11 | 0.039 | 0.013 | 0.006 |
| $f'=2^{\lfloor\log_2x\rfloor}$, $f(0)>0$ | 0.34 | 0.15 | 0.068 | 0.038 |
| $f=\frac32-(1-x)^{0.6}$ | 0.10 | 0.028 | 0.007 | 0.003 |

The first row falls only like a power of $1/\log n$. The proof predicts the order $(\log n)^{-1/2}$. The longest run of steps there has 4 to 8 members. So the *error bound of the proof* is that slow in this case, and a paper should say so. The table says nothing about the true speed of convergence (see the second reading).

## 6. A larger class and a simpler statement

**A definition without $k$.** *(Corrected in the second reading: the first version did not say that $f$ is monotone on $U$.)* Keep the first condition of class $\mathcal K$: **$f$ is monotone on each $U$**. The second condition, "$k\le|f'|\le Ak$ with $k$ monotone", is equivalent to: $|f'|$ is *almost monotone* on $U$, that is
$$
|f'(x)|\le A\,|f'(y)|\quad\text{for almost all }x<y\text{ in }U\qquad(\text{or for almost all }x>y),\qquad f'\ne0\text{ a.e.}
$$
Take $k(y)=A^{-1}\operatorname{ess\,sup}_{x\le y}|f'(x)|$ for the converse. I recommend this form. The second condition alone is too wide: $f'=\pm c$ with infinitely many changes of sign satisfies it with $A=1$, and that case is open.

**$H^1$ is not needed.** The proof works word for word for a bounded density on $[0,1]$ that is **monotone and absolutely continuous on each closed piece $U$** and satisfies this condition. Jumps between the pieces are allowed. $H^1$ is used in three places:

1. *Top.* With $V=\int_{\rm top}|f'|\to0$, [H, (1)] gives $\mu_n\le C[P+F^{2/3}n^{1/3}w_n^{4/3}V^{2/3}]$, and $n^{1/3}w_n^{4/3}=n^{-1/9}\log^{4/3}n\to0$. (This is the bound of the remark in [H1, section 8].)
2. *Few observations.* In place of $k^2(\beta-y)\le E$ use $k(y)(\beta-y)\le\int_y^\beta|f'|\le F$. So $k\le F/w_n$ on $[\alpha,\beta-w_n]$. For $f$ increasing with $f(\alpha)>0$ this gives $N^{3/2}\ge c_fnw_n$, which exceeds $\Lambda_n^{3/2}$. There are still $O(\log n)$ levels $A_j$.
3. *Windows.* [H1, (7)] needs only a derivative almost everywhere. [H1, Theorem 1] and Lemma 5 there hold for every density.

Lemmas 1 to 4 use only $F<\infty$ and the monotone $k$. The left guard asks nothing of $f$ on the left, so a jump at $\alpha$ does no harm. Bins across $\beta$ are excluded by Lemma 1, so a jump at $\beta$ does no harm either.

This covers $f\sim x^a$ at an end for every $a>0$, for example all bounded Beta densities except the uniform one.

**Headline.** A bounded function that is convex or concave on an interval is absolutely continuous up to the ends, after a change at the end points. It has at most one turning point if it is constant on no interval. Cut there. Then $|f'|$ is monotone. It vanishes on a set of positive measure only if $f$ is constant on an interval. So the statement in the box at the top follows, with $A=1$. It can be checked at sight. I would put it first, and class $\mathcal K$ second.

*Not checked:* densities with tails or poles. The proof of Lemma 2 for unbounded bins, which have height $0$, would need a few lines, and the count where $N<\Lambda_n$ a condition on the tail.

## 7. Failed attacks

| Attack | Outcome |
|---|---|
| Lemma 2, a left part whose mean equals $S$ at $p_1$ and also at $p_2$ | Impossible. Adding $[x',p_2]$ cannot raise $M_1$ above $(1+\frac\theta4)S$, while $M_2$ rises by $\frac{3\theta}4S$ |
| Lemma 2, $f=0$ or $f$ enormous on a long left part | $V\le H_1(1+N^{-1/2}(\lvert M_1\rvert+\varphi(x')))$ and $\lvert M_1\rvert\le C\lvert g\rvert$ |
| Lemma 2, hidden $R$ in $C$, so that $\kappa$ depends on $R$ | No, see section 2 |
| Lemma 4, units that shrink so fast that $q$ blocks fill less than one unit | Then $\tilde k$ is at least a power of $q$, and the right guard grows like $\Theta\sigma^2$ |
| Lemma 4, $f$ decreasing to nearly $0$ within the hull | $\lambda\to0$ only lowers the noise. $\varphi\ge\frac12\sqrt{N_j}$ is then used |
| Section 5, a run of steps with $N$ increasing because $f$ increases | $f$ grows by at most $1.1$ per step, $k$ by at least $2$ |
| Section 5, many short sets between components of $T'$ without a tame block | They join one gap. The sum of the norms is $\log^Cn$ |
| First cells near $y_0$ with $N\asymp n/\log n$ | Allowed. Lemma 5 needs only $\sum N_j\le CnP$, and the set is outside the windows |
| Fixed $n$: $x_0$ inside a run or in a window | Repaired in R3. A cut window costs one count of size $n^{1/3}$ |
| Theorem 3: $m(f)$ outside $J_k$ hides the variance | $\|\cdot\|_*$ conditions on everything outside $M$ |

**Rederived:** sections 2 to 8 of the note, except quoted results. **On trust:** [H1, Lemma 5 and the lower bound in section 7], [D, Lemma B and Theorem 4], the envelope [V, Lemma 1], [V, (5)], and the inequalities of Bernstein, Donsker, Mecke and Efron–Stein. These were refereed before.

## 8. What the author must change

1. Put the full proof of section 3 into the note, with $M=5\Lambda^2$, $C_1=61\Lambda^2$, $\Lambda=2A$. Remove "which I checked".
2. R2: treat the point $z_0$ in $T'$.
3. R3: replace "there are only $C_f$ steps".
4. Add Lemma R, and the choice of good blocks near $x_0$ in item 1 of Theorem 2.
5. R5: choose $K_n$ first and use $\sigma_n^2\to vp$.
6. R6, R1, R4, the sentence on plateaus, and the range of $e$ in the table for Theorem 3.
7. Recommended: the statement of section 6 as headline, with absolute continuity on each piece, where $f$ is monotone, in place of $H^1$.

# Second reading

Reread: the revised note (commit 0a9c2e8). Read in full: section 1, the set-up in section 2, sections 6 to 9 and 13. Sections 3 to 5 were compared with the first version and with my proof. Section 12 was read as a plan. Section and equation numbers below are those of the revised note.

**Outcome. All repairs are correct, and R1 to R6 are closed. Theorems 1, 1′, 2 and 3 are correct as now stated. I agree with the author on both points of difference.** No change of a statement or a proof is needed. Three remarks on wording are at the end. The absolute continuity extension and Lemma R were my own proposals. For these this is a recheck by their author, after a check by the author of the note.

## The two points of difference

**1. Monotone $f$ on each piece. The author is right, and my section 6 was too wide.** It replaced the class by "absolutely continuous on each $U$, $|f'|$ almost monotone". Then $f'=\pm c$ with infinitely many changes of sign would be in the class with $A=1$. The proof does not cover it: $\varphi$ is then not monotone on a block, so $\varphi'\in[1,2A]$ fails and Lemmas 2 and F do not apply. The example in [H1, section 9] is of this kind, and it is open. I have corrected section 6 above.
Theorem 1 is not affected. A convex or concave piece on which $f$ is constant on no interval has at most one turning point. After the cut there $f$ is monotone.

**2. Speed for $f'=ce^{-1/x}$. The author is right.** What is proved is an upper bound for the error, and this bound is slow. It contains $P([0,1]\setminus\bigcup I_a)\ge P[0,\lambda_0]\sim\frac{2f(0)}{\log n}$. The proof gives no lower bound for $|\operatorname{Var}m/n-v|$. My table shows a term of the bound, not an error of the theorem. The sentence after the table was open to the wrong reading, and I have changed it.
The heuristic in the note is plausible to me: $\ell(x)=x$ gives $\frac2x\sim\log n$, and $\ell$ changes by a constant factor when $x$ changes by $O(x^2)$, so the change from flat to sloping is sharp. It is correctly marked as heuristic, and a proof would need $v\ne2-\frac\pi2$ or third moments, as the note says.

## Verdict per item

| Item | Verdict |
|---|---|
| Theorem 1 from Theorem 1′ | **Correct** |
| Theorem 1′, class $\mathcal K$, equivalent form with $k$ | **Correct** |
| (2.1) and "Used of $f$" | Correct |
| Replacement 1, top of $U$, pole of $f'$ | **Correct**, and $V\le F$ is indeed enough |
| Replacement 2, few observations | **Correct** in all three cases |
| Replacement 3, windows | **Correct** |
| Jumps of $f$ | **Correct** |
| Section 6, $z_0$ (R2), reflected $U$ (R4) | Correct |
| Section 7, blocks near $x_0$ (R3) | Correct |
| Sections 2 to 5: order of constants, Lemma F, $s$ in the left guard (R1) | Correct |
| Section 8, Lemma R and item 1 | **Correct** |
| Section 8, $K_n$ fixed first, (8.1) to (8.3), items 2 and 3 | **Correct** |
| Section 9, Theorem 3 (R6) | **Correct** |
| Section 1, "The convergence can be very slow" | Correct, proved and heuristic parts are separated. Remark (a) |
| Section 12, tails and poles | A plan, marked as such. The computations are right |

## What I checked

**Theorem 1 from 1′.** For convex $f$ on an interval $f'$ is nondecreasing, so $\{f'=0\}$ is an interval up to a null set, and $f$ is constant on it. $\int|f'|\le2\operatorname{osc}f$ gives absolute continuity up to the ends. The part on which $f$ falls and the part on which it rises each have monotone $|f'|$.

**Equivalent form.** $k(y)\le|f'(y')|$ for almost all $y'>y$ gives $k<\infty$ in $U^\circ$. $f'\ne0$ a.e. gives $k>0$. The right-continuous version differs from $k$ in a countable set only.

**Top.** With $q\le Fw_n$, $\frac1n\bigl(\sqrt{nq}+n^{2/3}(w_nqV)^{1/3}\bigr)^2\le2Fw_n+2n^{1/3}(Fw_n^2V)^{2/3}$, and $n^{1/3}w_n^{4/3}=n^{-1/9}\log^{4/3}n$. So a pole of $f'$ of any integrable kind costs $o(\sqrt n)$. Left of $\beta-w_n$ the greedy cells end because $k\le F/w_n$. Steps still shrink geometrically, and the number of pieces is still at most $Cn$. An interior pole is the top of two sets $U$. The two tops lie in one gap and their norms add.

**Few observations.** $f$ increasing, $f(\alpha)>0$: $N^{3/2}\ge nf(\alpha)^2w_n/F=c_fn^{2/3}\log n$. $f$ decreasing: $f(y)\ge k(y)(\beta-y)$ holds also if $f(\beta)>0$, that is with a jump at $\beta$, and gives $N^{3/2}\ge c_fnw_n^2$. $f(\alpha)=0$: $\frac4{An}\le k\le F/w_n$, so there are $O(\log n)$ levels. All three exceed $\Lambda_n^{3/2}$, or are treated by $T'$.

**Jumps.** Right of a block a bin sees $f$ only up to $r\le\beta$, by Lemma 1, whose noise bound uses $F$ only. Left of it $f$ enters $V$ and $M_1$ only, and $V\le CH_1|g|$ holds for every bounded $f$. The case $f(\alpha+)=0<f(\alpha-)$ is included. Cells and envelopes live inside one $U$, and windows lie in $G\subset\bigcup U^\circ$.

**Windows.** $f$ is differentiable with $f'\ne0$ a.e. and positive inside each $U$. So $P(\mathcal D)=1$, and [H1, section 4 and Lemma 5] apply. In [H1, section 6] the part $\sum_a\hat m_a$ uses the windows only, and the part $T$ is Lemma 5 of the note. So nothing there needs $H^1$.

**Theorem 2.**

* *Lemma R.* The left-out guards are counted for each of the two data sets, which have the same law. The hulls of the remaining trials do not meet the resampled piece. So the bound holds for the pair.
* *Choice of $K_n$.* All conditions concern $f,L,G,n$ only and hold for fixed $L,G$ up to errors that vanish later. So a diagonal choice exists, for both models at once, and no $b_n$ occurs in it.
* *(8.1).* $\limsup\mathbb E\sigma_n^2\le vp$ is the decomposition of $\operatorname{Var}\tilde m(K_n)$, the lower bound is [H1, section 7], and $\operatorname{Var}\sigma_n^2\to0$.
* *(8.2).* $\operatorname{Var}\tilde m(K_n)=\operatorname{Var}m(K_n)+o(n)$, since $\Pr(\Xi)=O(n^{-9})$. So $\operatorname{Var}R_n=vpn-vpn+o(n)$.
* *Items 2, 3.* The conditional law is close to $N(Y_n,vp)$ in Kolmogorov distance, also if $|Y_n|\to\infty$. So limits on $[-\infty,\infty]$ are $N(0,vp)*\nu$. The equivalences follow in both directions with the same $K_n$.

**Theorem 3.** $\nu_k\ge4^k-1\ge15$ for $k\ge2$, so $\log\nu_k\ge1$, hence $\nu_ke_k\ge1$ and $\nu_k\ge16^k$. The points of $[0,\frac14]$ have distance at least $\frac1{12}$ from $\frac13$, which is larger than $d_n\ell\le C\log^{-9}\nu_k$. Between a piece in $[0,\frac19]$ and the counts in $[\frac14,\frac34]$ there are at least $c\log^{10}\nu_k$ good blocks. The table and the text now name the range of $n$.

**Section 12.** (12.1) holds for normal, exponential and power tails. For $1/(x\log^ax)$ one has $\frac{f^2}{|f'|}\sim\log^{-a}x$ and $P(X>x)\sim\frac{\log^{1-a}x}{a-1}$. So $P\{N<\Lambda_n\}=(\log^Cn/n)^{(a-1)/a}$, which is $o(n^{-1/2})$ exactly for $a>2$. The plan is not a proof, and the note says so.

## Remaining remarks, wording only

(a) *Section 1, heuristic with $2-\frac\pi2$ "[V, Theorem 1]".* In [V] this constant belongs to $m^+$ on an exactly flat piece. For $m^-$ the flat piece contributes $0$ there, because ties can be broken towards few bins. Here $f'\ne0$, so every split at a crossing gains strictly and there are no ties. So the heuristic with $2-\frac\pi2$ is meant for both $m^+$ and $m^-$. One sentence should say this, since the headline is for $m^\pm$.

(b) *Section 1, "it is not better than $C/\log n$".* Write $c/\log n$ with $c>0$, as this is a bound from below for the bound. The proof in fact gives the order $(\log n)^{-1/2}$ for $\operatorname{Var}m/n$, since $\operatorname{Var}T\le C\epsilon n$ enters through the covariance with $\sum_a\hat m_a$ as $\sqrt\epsilon\,n$.

(c) *Status paragraph and "Weakest points" (b), (c).* "They have not been reread by the referee" and "nobody else has read it" can now be updated.
