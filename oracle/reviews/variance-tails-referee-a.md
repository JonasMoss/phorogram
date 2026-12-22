# Referee report A on `variance-tails.md`

Scope: sections 1 to 5 and 7. Section 6 (the step from Proposition 7 to Theorem 1) belongs to the other referee.
Notation as in the note. [V], [D], [G], [I] as there.

**Outcome.** No fatal error and no gap. Lemmas 1 to 6 and Proposition 7 are correct, with constants that depend on $a,b$ only (and $n\ge n_0(f)$, through $K$).
All issues are minor: one incomplete table entry, the rest are missing half-sentences. I found no counterexample, on paper or numerically.

## 1. Verdicts

| Item | Verdict |
|---|---|
| Statement of Theorem 1 | Meaningful as stated. True given Proposition 7 and section 6 (section 6 not checked here) |
| Table | Correct. The last row understates where (C) fails (issue 1) |
| Relation to (T) | Correct quotation of [I], Proposition 6(i), used within its hypotheses (issue 2) |
| (2.1) to (2.8) | Correct |
| Lemma 1 | **Correct**, including the order of constants, (ii), and the exact comparison (iii) |
| Lemma 2 | **Correct**, for bins far to the left, $r=\infty$, and bins across a pole (issues 3, 4) |
| Lemma 3 | **Correct**, including the right guard for $r>2x$ |
| Lemma 4 | **Correct**, both steps |
| Lemma 5 | Correct |
| Lemma 6 | Correct. Resampling one outside piece costs nothing in the truncated events (issue 5) |
| Proposition 7 | **Correct**, also for regions with $O(1)$ expected observations |
| Section 7 | (7.1) correct. The rest is labelled heuristic. One wrong range, one overstatement (issues 1, 6) |
| Quotations of [V], [D], [G], [I] | Correct and used within their hypotheses |

## 2. Issues

**1. Minor. Table, last row, and section 7, third bullet.** For the smooth staircase of [G], Proposition 4, (C) fails for all $a\le3$, not only for $a\le2$.
*Proof.* The slope on the plateau $A_j$ is at most $C2^{-4j}/|A_j|$, with $|A_j|=2^jj^{-a}$ and $f\asymp2^{-j}$. Let a sloping $S$ meet $A_j$. $f$ varies on $S$ by at most a factor 2, so $S$ meets at most three plateaus and $|S|\le C2^{j}$. Also $\inf_S|f'|\le C2^{-4j}/|A_j|$. So $q\le e^{-cj}$ and $\log(2/q)\ge cj$.
Hence (C) would give $\sum_j\sqrt{j\cdot j^{-a}}<\infty$, that is $a>3$. $\square$
*Repair:* write "not for $a\le3$", and in section 7 "for $\frac32<a\le3$". So the examples under (T) that are not covered are more than stated. Also, [G] states Proposition 4 for $1<a<\frac32$ only. Say "the same construction with any $a>1$".

**2. Minor. Section 1, relation to (T).** A regular finite end needs $P(X<z)=0$. So "regular at the mode if $f$ is unbounded there" silently means that an unbounded mode is an end of the support. Say it, since two-sided poles are excluded in section 7. Also [I] has $|x-x_0|$ where (R) has $|x|$. Far out this only changes the constant.

**3. Minor. Lemma 2, $r=\infty$.** "Only the left error counts, and $D=m_l$" still needs $D\ge\frac{aR}{16}U$, to absorb the terms of size $U$. This holds: $f\ge0$ and $\varphi$ falls by at least $\frac{aR}4$ from $q$ to $q+\frac R2\ell$, so $nf(q)\ge\frac{aR}4U$, and $m_l\ge nf(q)$. (For the cut at $\tau-\frac R2\ell$ use the same drop.) One line.

**4. Minor. Lemma 2, pole.** Replacing $l<0$ by $0$ lowers the cost **strictly** only if $0<N<2y$. $N>0$ follows from the left guard, $N(0,x)\ge(1-s_0)y(0,x)>0$. For $l=-\infty$ the old cost is $0$ and the new one is negative. The bound $N<2y$ also uses $\sqrt{N_x}\,C_R=C_R\lambda^{1/3}\ll\lambda\le y(0,x)$ for the part inside the block. Add both.

**5. Minor. Lemma 6, two data sets.** The trial blocks are more than $\sqrt k$ blocks from the ends of the run, and the resampled piece is outside the run. So the truncated guards see only data that both sets share. They are **the same events** for both. The two data sets matter only for the violations beyond the truncation, which cost a factor 2 in $Cke^{-c\sqrt k}$. The count "four guards for each of two data sets" is a harmless over-count. The sentence "for both data sets together" hides the simpler reason.

**6. Minor. Section 7, first paragraph.** The text reads as if the drop between plateaus were the only thing missing for general decreasing $f$. This is not shown. Lemma 1 uses $|\varphi'|\asymp1$ (in Case 1 to get $\Delta\ge\frac a2$ wherever $\tau$ lies, in (iii) to bound $\varphi$), and sections 2 to 4 use (2.1) for the block counts and the B-blocks. Say "the problem I see is". That long bins are harmless for monotone $f$ is right in the dense case: with the left guard $\sqrt{N_x}(B_1+s_0y/N_x)$ at *all* distances the error is $s_0(D+U)$, without (2.3).

**7. Minor. Wording.**

* Section 2: for a pole $f\notin L^2$ is possible. Then the loss is $\int H^2-2\int Hf$, as in [G], section 1. Say this where $n^2\int f^2$ is dropped. The bias of a bin is then used only inside A-blocks, which is fine.
* Section 2, blocks at a pole: the incomplete block that is left out belongs to the piece "everything outside the outer part" in Proposition 7. Say so.
* Lemma 4, Step 2: the knot $l_0$ exists because no bin contains $K$. At a pole it may be negative or $-\infty$.
* Lemma 2: the bound on $|H_l-m_l|$ when $l$ is in the hat uses $Z\le M+1$ there, which is why (b) contains it.

## 3. What I rederived

**Split test.** Cutting changes the cost by $\frac{h_1h_2}{h}\bigl[(H_l-H_r)^2-2(H_l-H_r)(m_l-m_r)\bigr]$. This is (2.6), and equals (1) of [G]. For $r=\infty$ the new cost is $h(H_l^2-2H_lm_l)$ against $0$.

**Lemma 1.**

* (3.2): $\int d'\operatorname{sgn}t\,dt=-2e+O(\gamma)$, which gives $+4se$.
* Case 1, $e\le0$: the gain is $\frac{\alpha\beta}{\alpha+\beta}(\Delta^2-4s^2)$ up to $\gamma$, with $\Delta\ge\frac a2$ and $s=\frac a{10}$.
* (i): $b[-w,0]+b[0,w]\le\frac{2b^2}3w^3$, below the $3b^2$ used. Both alternatives stay below $M$, and **$M$ uses $a,b$ only**.
* (ii): the only place where $C_1$ must beat a constant depending on $R$. $C_R$ is fixed before $C_1$, and $\rho,\gamma$ come after. No circle.
* (iii): the new chain has the same end points $-\alpha,\beta$, and $\int(\text{polygon})'d_1'=(\frac h\alpha+\frac{h'}\beta)e$ exactly. The bias rises by at most $C_Rt_*$, also when all inside knots lie on one side of $0$. No $\sigma$ enters. This matters, since $y$ can be as small as $\varepsilon$, far below $\sigma$.

**Lemma 2.** All positions of $l$ (inside the block, in the hat, $\frac x2\le l<x$, $l<\frac x2$, across the pole) and of $r$ (hat, block, beyond, $\infty$), for both cuts. The errors are at most $U(2s+3s_0+C\frac{M+B_1}R)+\max(\frac14,s_0)D$ with $U\le\frac{16}{aR}D$. So $R$ depends on $a,b,B_1$, and $B_1$ does not depend on $R$.

**Lemma 3, right guard, $r>2x$.** $\sqrt{N_x}/\ell=\lambda^{2/3}/x$. Deviation $\ge c\lambda^{2/3}\frac rx$, variance $\le2\lambda(\frac rx)^{1-a}$, so the exponent is at least $c\min\bigl(\lambda^{1/3}(\frac rx)^{1+a},\lambda^{2/3}\frac rx\bigr)\ge c\lambda^{1/3}\frac rx$.
The block count up to $r$ is at most $C\bigl(\log\frac rx+\lambda^{1/3}(\frac rx)^{(1-a)/3}\bigr)$, which is smaller since $\lambda\ge\kappa_0\ge1$. So **the transition from dense to sparse cells is covered**: B-blocks have $\ln x$-length at least $\ln2$ and enter (2.8) as the term 1.
For $r\le2x$ a B-block forces $\lambda(x)\le2^{b}\kappa_0$, so its length is at least $c\ell$. On the left the clock is $y$ itself, and $\lambda\ge\frac12\lambda(x)$ on $[\frac x2,x]$. $\ln x$-lengths never enter there.
Guards that reach into $K$, into the left-out block or into the end piece are covered by the same estimates.

**Lemma 4.**

* Step 1 covers every $l$ with $N[l,\tau]+2K_0<2y(l,\tau)$. $H_l\ge\frac1{\tau-l}\ge\frac1\tau$ needs $l\ge0$, which holds at $\infty$, and at a pole after the first paragraph.
* Step 2, difference recomputed: the dropped terms $-\frac{1+2c_2}{r-l}$ and $-2c_2y_2(\frac1{r-\tau}-\frac1{r-l})$ are negative. *$r$ close to $\tau$:* then $c_2=0$, $\frac{y_2}{r-l}\le nf(\tau)$ and $\frac{y'}{r-l}\le nf(l)\frac{\tau-l}{r-l}$, so nothing blows up. *$l\ll\tau$:* $y'<K_0+1$ and $r-l\ge\frac\tau2$. The sum is at most $(7K_0+5\frac14)/\tau$, against $(8K_0+2B+7)/\tau$.
* First bin: the four cases $k\le q$ or $k>q$, $c_1=0$ or $c_1>0$, and $l_0<0$.
* The order $B,K_0\to A,G\to G_0$ is consistent, and $\ln(x_2/g')\ge\ln A$ follows from $\lambda\le K_0$ on the block.

**Ties, $m^+$ and $m^-$.** All comparisons are strict, so *every* limiting minimizer has the knot. In an A-block $\tau$ belongs to the right side, in a B-block to the left side, and the bin that contains $\tau$ is occupied. So merging of empty bins never removes a forced knot, and the problem factorizes. The tie rule respects this for both $m^\pm$.

**Last observations.** At infinity the row ends with a piece with $y<G_0$, at a pole it starts with $y(0,x_*)=1$, where $\lambda(x_*)\le1<\kappa_0$. The numbers of observations in these pieces have bounded third moments. All guards run up to the end of the line. An occupied unbounded bin has height 0 and is treated in every case.

**Proposition 7.** $\|\mathbf 1_{j\in A_i}m_j\|_2\le\Pr(j\in A_i)^{1/6}\|m_j\|_3$. The exceptional event costs $O(n\cdot n^2\cdot n^{-4.5})$. $y_j\ge1$ for every block (short ones have $y\ge\kappa_0\ln2$), so there are at most $n$. Neighbouring $y_j$ need not be comparable. For the envelope, $U^2\ell=nf(x)$ gives the stated bound for $J$, and $nP(J)>4$ for $\kappa_0$ large.

**The table.** (R) holds for every listed tail and pole: $\theta=1+\frac a{\log x}$, $\theta=1+\frac1{\log x}+\frac2{\log x\log\log x}$, and $\theta=1-\frac a{\log(1/x)}$ at the pole. Exact thresholds for (C) and (T) at the pole follow as for the tail.
For $1/(x\log x(\log\log x)^2)$ the sparse part starts at $\log x\asymp n/\log^2n$ and holds about $n/\log n$ observations, the dense part has about $n/\log^2n$ bins. This agrees with heavy-tail-counts.md.

**(7.1).** Correct, by differentiating (2.5) in $x$ at fixed counts.

## 4. Numerical attack

Own programs (C++, not kept). Exact dynamic programming in $\ln x$, both counts at each observation, 12 to 24 free positions in each long gap. It is exact over these candidates only.
$y$ is the expected number of observations in the region.

**Variance of the count far out**, for nested regions. A failure of Proposition 7 would show as growth of $\operatorname{Var}/y$ with $y$.

| Tail (Poisson model) | Samples | $y$ | Mean | $\operatorname{Var}/y$ (SE) |
|---|---:|---|---|---|
| $\lambda\equiv0.3$ (exactly $f\propto1/x$) | 2000 | 5.6, 22.5, 90 | 4.3, 17, 68 | 0.46, 0.40, 0.40 (0.015) |
| $\lambda\equiv1.5$ | 800 | 5.6, 22.5, 180 | 3.6, 14, 111 | 0.38, 0.33, 0.31 (0.02) |
| $\lambda=20(1+t/5)^{-1.2}$, $t=\ln x\le600$ (type $1/(x\log^{1.2}x)$) | 1000 | 2.5, 11, 28, 308 | 2.0, 9.0, 22, 176 | 0.57, 0.48, 0.47, 0.34 (0.025) |
| The same as a pole | 800 | 2.5, 11, 28, 308 | 2.0, 9.0, 22, 171 | 0.47, 0.49, 0.48, 0.34 (0.025) |
| Sawtooth, $\theta\in\{0.1,5\}$, $\lambda$ between 0.1 and 100 | 400 | 123, 189, 410, 819 | 17, 32, 58, 116 | 0.10, 0.11, 0.10, 0.11 (0.008) |

The sawtooth has cells whose content differs by a factor of about 20 in one row, many times over. The variance stays proportional to $y$.

**Decoupling.** Two samples that agree on one side of a point only. Distance to the first exact common knot on the common side, in cells of $\min(\lambda,\lambda^{1/3})\,d\ln x$:

| | Common side | Median | 90% | 99% | Largest |
|---|---|---:|---:|---:|---:|
| $\lambda=0.3$, 1000 samples | right | 2.5 | 6.0 | 11 | 15 |
| | left | 1.0 | 2.7 | 5.1 | 10 |
| $\lambda=8$, 500 samples | right | 3.3 | 7.7 | 12 | 16 |
| | left | 1.3 | 3.5 | 6.0 | 6.7 |

Common knots appeared in every sample, and the tails look exponential.

**Lemma 4.** $a=\frac12$, $b=4$, random $\theta$, observations outside the block placed at the limit of (4.1), clustered at the ends of the block, or absent. 300 cases each for $K_0\in\{\frac12,1,3\}$, $B\in\{0,4\}$, tail and pole. With $G=8K_0+2B+8$, and already with $G=8$: always forced. With $G=2$: up to 101 of 300 not forced. So the program can see failures.

**Lemma 1.** Random and extremal paths with the shape property, slope of $\varphi$ switching between $\frac a2$ and $2b$, $R=12$, 300 cases each. Forced in all cases for $C_1\ge1000$, for $a\in\{0.5,0.2\}$, $b\in\{1,3\}$. For $a=0.2$, $b=3$ it failed in 54 cases with $C_1=100$ and in 170 with $C_1=10$. So $C_1$ must depend on $a,b$, as the proof says.

## 5. Taken on trust

* [V, Lemma 5] (no bin contains $K$, probability $1-Cn^{-9}$) and the envelope [V, Lemma 1] with (1.1) of limit-theorem.md. I checked the hypotheses, not the proofs.
* [D, Lemma B]. I reread its proof and agree that it needs only constants $C_1,M$, rates in $[\frac12,2]$ and small $\varepsilon$. The ring and the cap $\min(C_1|t|,M)$ change only the tube.
* [I], Propositions 5 and 6, [G], Proposition 4, and the orders in heavy-tail-counts.md.
* That $m^\pm$ are the extreme counts of limiting minimizers ([V, section 2]).
* Section 6 of the note, so also the constant $v$ and fixed $n$.

## Second pass

Reread: only the passages below, in the repaired version of `variance-tails.md`. Section 6 was not read. The new estimates were rederived by hand. No new computation was needed.

| Passage | Verdict |
|---|---|
| Lemma 2, pole, $0<N<2y$ and $l=-\infty$ | **Correct** |
| Lemma 2, $r=\infty$ | **Correct** |
| Lemma 4, Step 2, $l_0=-\infty$ | **Correct** |
| Section 1, staircase fails (C) for all $a\le3$ | **Correct** |
| Lemma 6, two data sets | **Correct** |
| Section 1, "Relation to (T)" | **Correct** |
| Section 7, reworded | **Correct** as to (7.1) and the uncovered examples. The scope is now stated fairly |

No gap is left in sections 1 to 5 and 7. Issues 1 to 7 are settled.

**Lemma 2, pole.** With $\lambda=\lambda(x)\le y(0,x)$ and $s_0=\frac a{20}\le\frac1{40}$,
$$
W(0,r)\le s_0y(0,x)+C_R\lambda^{1/3}+\tfrac14\bigl(\lambda+y(x_e,r)\bigr)\le\bigl(\tfrac1{40}+\tfrac14+\tfrac14\bigr)y(0,x)+\tfrac14y(x_e,r)<y(0,r).
$$

* The middle term needs $\lambda^{2/3}\ge4C_R$, so $\kappa_0\ge(4C_R)^{3/2}$. This respects the order of constants, since $C_R$ depends on $a,b,B_1,R$ only and $\kappa_0$ is chosen after $L_A=2R+4$.
* If $r<x_e$ (possible for the cut at $\tau-\frac R2\ell$, where $r$ may lie in the hat) the last term is absent, and the middle one holds by (b), (c) and $Z\le M+1$.
* The guard is stated for $l>0$. It passes to $l\downarrow0$, because $y(0,x)\le n$ is finite and there is no observation at $0$. The case $l=0$ exactly belongs to the main part of the proof, with the same limit in the guard and in (2.3). Half a sentence could say so. Optional.
* The numerator $N^2-2Ny$ is negative and does not change when $l<0$ is replaced by $0$, and the freed piece $[l,0)$ is empty and costs 0. So the cost falls strictly, and for $l=-\infty$ from $0$ to a negative value. A bin without $K$ has $r\le\max K$, so the guards apply.

**Lemma 2, $r=\infty$.** Slope at least $\frac a2$ over $\frac R2$ units gives a fall of $\frac{aR}4$. The point $q+\frac R2\ell$ is $\tau+R\ell$ or $\tau$, both in the block. So $D=m_l\ge nf(q)\ge\frac{aR}4U$ for both cuts, and the left error is below $D$ as before.

**Lemma 4, Step 2.** For $k>q$: $c_1\le\frac32y(0,x_1)+B$ and $2y(0,k)\ge2y(0,x_1)+G$, with $\frac G2=4K_0+B+4>B$. So $0<c_1<2y(0,k)$, and $e([0,k))<0$. This contradicts optimality for finite $l_0<0$ and for $l_0=-\infty$. If $c_1=0$ the bin is empty and the cut is free. If $k\le q$ it is not touched. At an infinite end $l_0\ge\min K>0$.

**Staircase.** With slope $\le C2^{-4j}/|A_j|$, $|A_j|=2^jj^{-a}$, $f\ge c2^{-j}$ and $|S|\le C2^j$ one gets $q\le C2^{-6j}j^{2a}$, so $\log(2/q)\ge cj$ for large $j$. Each $S$ is counted for at most three $j$, and there are no flat pieces since $f'<0$.
So (C) gives $\sum_jj^{(1-a)/2}<\infty$, that is $a>3$. The note claims nothing about (C) for $a>3$, rightly.

**Lemma 6.** Trial blocks are more than $\sqrt k$ from the ends of the run, so their truncated events use data of the run only, which are shared. Four guards at $\frac1{16}$ give $\frac14$, and the inner event is independent of them. So the success probability is at least $\frac34\min(p_A,e^{-G_0})$. The violations beyond the truncation are counted once for each data set. Each data set has the Poisson law, so Lemmas 3 and 5 apply to both.

**Relation to (T), section 7.** The hypotheses are now those of [I], Proposition 6(i), with two-sided poles excluded openly. Section 7 names the places where (R) is used and no longer claims that the drop is the only obstacle. The staircase with $\frac32<a\le3$ satisfies (T) by [I], Proposition 5, fails (C) by the above, and has no regular end ($\theta\to0$ along the plateaus).
The numbers quoted from this report in section 8 are quoted correctly.
