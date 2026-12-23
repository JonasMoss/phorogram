# Referee report on tolerance-general.md

The note is [tolerance-general.md](../notes/tolerance-general.md). I read it in full, with [tolerance.md](../notes/tolerance.md), sections 1 to 5 of [bin-budget.md](../notes/bin-budget.md), section D of [next-plan.md](../notes/next-plan.md), Lemma 1 of [count-growth.tex](../note/count-growth.tex) and the cited Lean statements. I did not run Lean. Notation is that of the note: $T=n^{1/3}$, $w=T2^{-N}$, $\lambda=T^2w$, $X=Tw^{-1/2}$, $s=\tau n^{2/3}$.

## 1. Verdict

* **(L) is correct.** I found no false step. Two places need a repair in the text (Lemma 3, Lemma 5). Both are short.
* **(U) is correct**, with the same repair of Lemma 3. For $f'\in L^2$ it depends on Lemma 1(b) with an exponent above $\frac16$. That proof is right, but it is not in Lean.
* **The claim on the condition in (U) is correct.** (U) fails for some $f\in H^1$ with $Q=\infty$.
* **Most serious point.** The Lean plan cites theorems that do not apply as they stand. `curve_cells_all` and `visited_in` assume `PosDens`, so $f\ge\text{lam}>0$ everywhere. (L) is for every $f$. They also bound a mean only, while (U) as stated needs a constant that does not depend on the failure probability.
* **Simpler route.** (L) has a shorter proof (section 7). It uses a deterministic net for the fitted curves and windows that start at stopping times. Lemmas 2, 3 and 4 are then not needed for (L), and only the formalized exponent $\beta<\frac16$ is used.

## 2. List

| Item | Verdict |
|---|---|
| Section 1, theorem and use of monotonicity | correct |
| Section 1, condition in (U) | correct, the diagonal choice should be written out (section 6) |
| Section 2, setting, (2.1), Poisson comparison | correct |
| Lemma 1(a) | correct |
| Lemma 1(b) | correct on paper. In Lean one hypothesis must be stronger (section 3) |
| Lemma 2 | correct |
| Lemma 3(a) | correct with a repair (R1) |
| Lemma 3(b), mean and fixed $\mu$ | correct with the same repair |
| Lemma 4 | correct |
| Section 4, choice of $S$, good cells | correct |
| Lemma 5 | correct with a repair (R2) |
| Section 4, steps 1 to 5 | correct |
| Section 4, step 6 | correct |
| Section 4, step 7 | correct |
| Section 4, step 8 and order of constants | correct, one remark (R3) |
| Section 5, (5.1), (5.2), loss, sum over $m$, knots in $\mathcal R$ | correct |
| Section 5, remark on bounded $f'$ | correct for a constant that depends on the probability, see R4 |
| Section 6, table | correct |
| Section 7, list "In Lean already" | needs changes (section 5) |

## 3. The lemmas

**Section 2.** $(du/dt)^2dt=n(H-f)^2f^{-1}dx$, so (2.1) holds. The jumps of $z$ are $1/T$ and its rate is $T^2$. The comparison with the Poisson process needs an event that depends on the points in $\Delta$ only. This matters in R1.

**Lemma 1(b).** I computed the chain again.

* *Variance.* $V_j\le\min\{\nu,R\nu^{\beta_0}a_j\}$ is right. The integrand vanishes outside $D$ and outside the tube of radius $Ca_j$. If $Ca_j>1$ the second bound is weaker than the first.
* *Entropy.* The logarithm of the number of lists is at most $R(1+j)^3a_j^{-2/3}$, as in the draft.
* *Main term.* $\min\{\nu,\nu^{\beta_0}a\}^{1/2}a^{-1/3}$ equals $\nu^{1/2}a^{-1/3}$ for $a\ge\nu^{1-\beta_0}$ and $\nu^{\beta_0/2}a^{1/6}$ below. The maximum is at $a=\nu^{1-\beta_0}$ and equals $\nu^{1/6+\beta_0/3}$. For $\beta_0\to\frac16$ this is $\nu^{2/9}$. A numerical sum gives the exponent $0.2222$.
* *Logarithms.* At the maximum $1+j\asymp\log(2/\nu)$. This is absorbed since $\beta<\frac29$ is strict.
* *Floor.* The levels for $V$ run from $\nu a_j$ to $\nu$. These are $j+1$ levels, whatever $\nu$ is. So the union bound is uniform in $\nu$. The floor costs $\nu^{1/2}a_j^{1/6}$, which sums to $C\nu^{1/2}$.
* *Linear term.* $\sum_j\varepsilon a_j^{-2/3}(1+j)^C\le C\varepsilon^{1/3}\log^C(2/\varepsilon)$. With $\varepsilon\le\nu^{1-\beta}$ the exponent is $\frac{1-\beta}3>\frac7{27}>\frac29$.
* *Base level and $M(1_D)$.* Both are at most $R(\nu^{1/2}+\varepsilon)$. This is enough since $1-\beta>\beta$.
* *Reversed path.* It needs (b) for $\beta_0$ on the reversed path too. This is available. It should be said.

*Remark.* The step $\beta\mapsto\frac16+\frac\beta3$ can be repeated. Its fixed point is $\frac14$. The linear term allows the same range, since $\frac{1-\beta}3>\beta$ means $\beta<\frac14$. So (b) holds for every $\beta<\frac14$. The note needs only one step.

*For Lean.* `rare_bernstein` and `boundary_rare` assume $\varepsilon^2\le\mu$. This gives $\varepsilon w^{-2/3}\le\mu^{\theta/2}w^{1/3-\theta}$ and only exponents up to $\frac16$. For the new exponent the hypothesis must be $\varepsilon\le\mu^{1-\beta}$, and the case $\varepsilon>\mu^{1-\beta}$ must be split off first. In letters: use $V\le\nu^\theta(R\nu^{\beta_0}w)^{1-\theta}$ and $\varepsilon\le\nu^{(1-\beta)\theta}(Lw)^{1-\theta}$ with $\theta<\frac13$. The first exponent is $\frac12(\theta+\beta_0(1-\theta))$, which tends to $\frac16+\frac{\beta_0}3$ as $\theta\to\frac13$.

**Lemma 2.** A set $\mathcal A$ of cells of level $i$ is determined by its set of ancestors. A binary tree has at most $4^k$ subtrees with $k$ nodes that contain the root. So the sum over $k$ is at most $\sum_k(8e^{-4})^kn^{-2}$, and it converges. The bound is for all sets at once. So the sets may depend on the sample.

**Lemma 3, repair R1.** The proof defines $V_i$ as the largest number of visited cells over all $B$ with $nL(B)\le A_1T$. This class depends on the whole sample. So $V_i$ is not a function of the points in $\Delta$, and the comparison with the Poisson process is not allowed as written.

*Repair.* For a continuous function $u$ on $T\Delta$ with energy at most $\kappa^{-1}A_1T$ call a cell *visited by $u$* if it contains a point with $|z-z(o)-u|\le2\sqrt{w_i}$. Here $o$ is the left end of $\Delta$. Let $V_i$ be the maximum over all these $u$. This depends on the points in $\Delta$ only. For a partition $B$ take $u=(U_B-Z(o))/T$. By (2.1) it is in the class. The proof uses nothing else about $B$. In (b) define $V$ in the same way. This is also the right form for Lean.

*The rest of (a).* The leaf count, the rescaling, (3.1), Hölder's inequality and Chebyshev's inequality are right. The factor $b^{1/4}$ makes the sum over $b$ converge. The failure probabilities $Cb/T$ sum to $C/T$. A cell that contains a visited cell is visited, since $w_j\ge w_i$. The induction closes: $\sum_{j<i}X_{w_j}\le3X_{w_i}$, and $C/\rho$ is small. The constant is the same for all levels.

*The rest of (b).* Three points deserve a check, and all three hold.

* Jensen's inequality needs $4\beta<1$, which holds for $\beta=0.21$. The mean share over all windows of length $b$ is at most $\mu$.
* For $a>1$ in (3.1) one needs $\nu b/w\le(\rho+3)\nu^\beta\sqrt{b/w}$. This holds since $\sqrt{b/w}<\rho+3$ and $\nu\le\nu^\beta$.
* With $r=\lceil2\log_2(1/\mu)\rceil+1$ and $\rho=C'r$, the number of cells of $W$ that are not quiet is at most $\frac{C}{C'}(|W|+\mu X_w)+C\log n$. So $C'$ is an absolute choice and does not depend on $\mu$.

*Fixed $\mu$.* The variance of $\sum Q_D^4\nu^{4\beta}$ is at most $CT/b$. So Chebyshev's inequality gives the probability $Cb\mu^{-8\beta}/T$. The constant in front of $\mu^{1/5}X_w$ does not depend on $\mu$. Also $\log n=o(\mu^{1/5}X_w)$ for fixed $\mu$. Correct.

**Lemma 4.** Correct. In step 6 it is applied to at most $\theta X+1$ visited cells. The first and the last cell of $\Delta$ need not be visited. The note adds their $C\log n$ ancestors separately, as it must.

**Lemma 5, repair R2.** The text says that the cells at the ends of the intervals contain $o(T^2)$ observations if they are fine enough. The cells in `grid_sum` have length $w^8/T$ with a fixed $w$. One of them has $w^8T^2$ expected observations. This is a small multiple of $T^2$ and not $o(T^2)$.

*Repair.* No end cells are needed. `grid_sum` is stated for any $t_0,t_1$ and bounds $Z((t_0,t_1])$ itself. Let $K_\varrho$ be the disjoint union of $[l_i,r_i]$, $i\le I$. Apply the proof of `level_sum` with $t_0=F(l_i)$ and $t_1=F(r_i)$ for each $i$, with $\delta/I$ in place of $\delta$. Let $b_1$ be the least of the $I$ bounds and $R$ the sum of the $I$ remainders. `loss_energy` needs $f\ge\kappa$ on $[l_i,r_i]$ only. `level_cell` needs $f(X_i)>0$, which holds almost surely. So the proof carries over to general $f$, one interval at a time. No theorem for unions is needed.

*The rest.* `ups_piece` gives at least $2c_ST^2-\vartheta T^2$ observations at level zero, since $\int_{K_\varrho}\ge\frac12\int_S$ and $c_S=\frac14C_1\int_S$. The sets with $g_B\in(m-1,m]$ are disjoint for different integers $m$. There are at least $2\sqrt wT-2\ge\sqrt wT$ levels. The bound $b_1$ depends on $\delta$, but $w\to0$. So $\delta$ may be sent to zero after $n$, with the same $c_S$. This is where $w\to0$ is used, and the use is correct. The error $\delta T^2$ is an error for each level, so its share is the same at every $w$.

## 4. Proof of (L)

**Choice of $S$ and good cells.** $f'=0$ almost everywhere on $\{f=0\}$, so $S$ exists. The cells of level $N$ around $x$ are not centred at $x$, but they are comparable to centred intervals. So Lebesgue's theorem applies to $f'$ and $f'^2$. Cells that meet $K_\varrho$ in a small part only are the finitely many cells at the ends. The bad cells inside $K_\varrho$ consist, up to a set of small measure, of points with $|f'|<\alpha$, and these have measure at most $\varrho$. So the share is at most $C\varrho$ for large $N$.

**Step 1.** Correct. $Ee^{2N_J}=e^{(e^2-1)\lambda}\le e^{8\lambda}$. The term $4C_2X$ is absorbed for $\lambda\ge\lambda_0$, and $c_4=c_S/32$ follows. The uneven cells are handled correctly here, although $\lambda$ may stay bounded.

**Step 2.** Correct. $\mathcal T$ consists of cells that meet $K_\varrho$. So a cell of $\mathcal T$ that is not bad is good. (4.1) follows with $1+R+1$.

**Step 3.** Correct. $\lambda_0$ depends on $R$. The central limit theorem is used for all $\lambda\ge\lambda_0$, also when $\lambda$ stays bounded. The probability is a function of $\lambda$ alone and has a positive limit. So this is allowed.

**Step 4.** Correct. I checked the exact formula and its constants.

* The three downward passages are in $(y_1,y_2)$, $(y_3,y_4)$, $(y_5,y_6)$. The gap takes the values $0$, $-\sigma\nu$, $0$ there.
* $\bar f_{(x,q)}-\bar f_{(p,x)}=\int\psi f'$ with $\int\psi=\frac{q-p}2$.
* The error is at most $\sqrt{\varepsilon_1}|a|\ell\le|a|\ell_1/4\le|a|\frac{q-p}4$.
* The final constant is $\frac3{128}n\alpha^2\ell_1^3$, which is above the claimed $\frac1{64}n\alpha^2\ell_1^3$. So $c_5=\alpha^2/(2^{15}K_1^3)$.
* In 20000 random and adversarial cells the exact gain was always at least 11 times the claimed one.

**Step 5.** Correct. All zeros can be added first. This does not change the histogram. Then each split at $x$ changes one bin $(p,q)$.

**Step 6.** Correct.

* $U^0+nF$ and $U_{\mathcal A,v}+nF$ are affine in $x$ on $[r,l']$. Their difference is affine and at most $\frac12\sqrt wT$ at the ends.
* The variation of the integer sequence is at most $\sqrt{A_1}X$ plus one per entry. The note has this inside $CX$.
* $|U^0|\le2n$, so $Cn$ first values are enough.
* The number of sequences is $\exp\{C\theta\log(C/\theta)X+C\log n\}$. So $\epsilon(\theta)$ is of order $\theta\log(1/\theta)$.

**Step 7.** Correct. $U_{\mathcal A,v}$ is a fixed function once $(\mathcal A,v)$ is fixed. $Z^0(l_J)$ depends on the observations in $\Delta$ to the left of $J$. So $D_J$ is known before $J$ is read, and $E_J$ is independent of it. The use of $Z^0$ and $U^0$ in place of $Z$ and $U$ is essential here, since otherwise the event would depend on the points to the left of $\Delta$. $E2^{-1_{E_J}}\le1-\frac{p_0}2\le e^{-p_0/2}$, and $\frac12(1-\log2)=0.1534>\frac17$.

**Step 8.** Correct. The numbers fit: $R+2$, $+1$, $R+3$, $+1$, $R+4$. The sum over the pairs has the exponent $-\frac{p_0c_4}{14}X+\frac{p_0c_4}{28}X+C\log n$. The contradiction has a factor 2 to spare, and $s>0$.

**Order of constants, remark R3.** The order is not circular. $\lambda_0$ depends on $R$, $C_2$, $c_S$. $M_1$ depends on $\lambda_0$ and $C_6$, through $\lambda\ge(C_6M_1)^{2/5}$. This settles the range near $\tau=Mn^{-7/3}$. The text says that $\varrho$ may depend on $\eta$. With the last part of Lemma 3(b) this is not needed: $C\varrho^{1/5}\le c_4/8$ fixes $\varrho$ from $c_4$ alone. If Lean has Lemma 3(b) only in mean, then $\varrho$ has to depend on $\eta$, by Markov's inequality. This is harmless, since no later constant depends on $\varrho$. So for (L) a bound in mean is enough at this place.

*General $\tau_n$.* The text should say: replace $\tau_n$ by $\max\{\tau_n,M_1n^{-7/3}\}$. This covers sequences that change between the two ranges.

## 5. Lean statements

| Name | What it says | Use in the note |
|---|---|---|
| `rare_envelope` | any set $S$, $\beta<\frac16$, needs $\varepsilon^2\le\mu\le1$ | fine. For $\varepsilon^2>\mu$ the bound is trivial |
| `near_time_le`, `wide_tube_le` | as described, for $D$ with `Weight (ind D)` | fine |
| `curve_cells_all` | zeros of the gap, one constant for all depths with $n2^{-i}\ge1$, **`PosDens`, mean only** | not usable for (L) with general $f$ |
| `visited_in` | the same for a fixed set, exponent $\frac18$, **`PosDens`, mean only** | the same |
| `good_cells_in`, `rare_leaves_at` | `Dens` only | fine for general $f$ |
| `rare_leaves_at` | events of probability $\ge1-2e^{-21s}$, any leaf set | gives Lemma 2 for indicators, not for $N_J1\{N_J>8\lambda\}$ or $N_J/4$ |
| `nodes_split_le` | subsets of the cells with a point of $P$ | fine for knots. Must be stated again for a band |
| `ups_piece` | one interval with $l<r$ and $f>0$ on $[l,r]$, all $B$ with excess $eT$ | fine |
| `unit_shift` | energy one, all $\lvert b\rvert\le\beta$ at once | fine |
| `grid_sum` | `Dens`, any $[t_0,t_1]$, remainder of mean $C(1+L)wT^2$ | fine, and better than the note says (R2) |
| `level_cell` | `Dens`, $f(X_i)>0$ | fine |
| `level_sum` | **the linear density only**, on all of $[0,1]$ | the proof carries over, the theorem does not. Another `level_sum` is in `MeshExcess` |
| `thin_out` | any increasing cell ends $x_k$ | fine, also for cells of different size. It gives $2V+1$ bins |
| `needed_whp`, `needL_slow`, `exists_budgetQ_top` | as cited | fine |

*Repair for `PosDens`.* It is used only to pull a random energy bound $D$ back to the linear density. For (L) take $D=CT$, a constant. Then no pullback is needed, and `Dens` is enough. The curve is $u$ on $\Delta$, extended by constants to $[0,1]$. Alternatively apply the theorem to the uniform density and use that $F(X_k)$ is uniform.

**R4, mean and probability.** A bound in mean gives $V\le C_\eta X$ with probability $1-\eta$. So $w$ and the constant in (U) depend on $\eta$. This proves that $K_\tau(\tau/n)^{1/5}$ is bounded in probability. It does not prove (U) as stated. The plan for bounded $f'$ admits this. For (U) as stated one also needs Lemma 3(a) with probability tending to one, by Chebyshev's inequality for $\sum Q^4$. The author should decide which statement goes into Lean.

## 6. Proof of (U) and the condition

**Cells of different size.** Correct. A parent of level $i_0+m-1$ has $w_{J'}=2w2^{-m}$. If it is not fine then $G_{J'}>w4^m/(4T)$. The parents of one level are disjoint. So there are at most $4\Gamma4^{-m}T/w$ parents and $8\Gamma4^{-m}T/w$ cells. All sets are fixed before the sample. $\mu_m$ should be read as $\min\{1,8\Gamma2^{-3m}\}$.

**Loss.** Correct. Bins between two cells are not touched. The cost per cell is at most $w^3/\kappa^2$.

**Sum over $m$.** Correct. The exponent of $2^m$ is $\frac12-\frac35=-\frac1{10}$. The logarithms add up to $C\log^2n=o(X)$. The order is right: fixed $m_0$, then $n\to\infty$, then $m_0\to\infty$. The constant for each $m\le m_0$ does not depend on $m$ or $m_0$.

**Knots in $\mathcal R$.** Correct. A cell with $k$ knots contains $k-1$ whole bins, and no two adjacent ones are empty. So it has at least $\frac{k-2}2$ observations. The Poisson mean of $N_J$ is below 2, and $e^{2(e^{1/4}-1)}=1.765\le2$. With $r=2m_1+1$ the upper levels give $C2^{-m_1/2}X$. If $m_1$ neither stays bounded nor tends to infinity, argue along subsequences. The text should say so. The same cut at $m_0$ as before also does it.

**End.** Correct. $C_\Gamma$ does not depend on $c_7$, so the order $C_\Gamma$, $c_7$, $M_0$ is not circular.

**The condition in (U).** Correct. Write the diagonal choice out. By `needL_slow`, $\varphi(\delta)=\delta^{1/5}\,\mathrm{needL}(\delta)\to\infty$ as $\delta\to0$. For $\delta_k=1/k$ choose increasing $n_k\ge k^{15}$ such that for $n\ge n_k$ the event $K_{\delta_kn^{-2/3}}(\delta_kn^{-5/3})^{1/5}\ge\frac12\varphi(\delta_k)$ has probability at least $1-\frac1k$, by `needed_whp`. Put $\delta_n=\delta_k$ for $n_k\le n<n_{k+1}$. Then $\tau_n=\delta_nn^{-2/3}$ satisfies $\tau_nn^{2/3}\to0$ and $\tau_nn^{7/3}\to\infty$, and the ratio tends to infinity in probability. This shows that $Q<\infty$ is necessary for (U). It does not show that $\inf f>0$ is necessary, and the note does not claim it.

## 7. A shorter proof of (L)

The idea: replace the tree of visited cells by a deterministic net, and replace the grid cells by windows that start where the gap is already small. Then uneven cells, cells with a large variation of $z$, and the band version of Lemma 3 do not appear.

**Net lemma (deterministic).** Let $D=\kappa^{-1}A_1$ and $0<\theta\le\frac12$. For $n\ge n(\theta)$ there is a fixed family $\mathcal F$ of functions on $\Delta$ with
$$\log|\mathcal F|\le C\theta\log^2(1/\theta)\,X+C\log n$$
such that for every $B$ with $nL(B)\le A_1T$ and $|B|\le\theta X$ some $V\in\mathcal F$ has $|U^0-V|\le\frac32\sqrt wT$ on $\Delta$. Here $C$ depends on $D$ only.

*Proof.* Start with the dyadic windows of one natural length $b_0\in[\sqrt w/\theta,2\sqrt w/\theta)$. Bisect a window of length $b$ if it contains a knot of $B$ and its energy is above $w/b$.

* The windows of length $b$ that are bisected are disjoint. So there are at most $\min\{\theta X+1,\,DTb/w\}$ of them. For $b=b_02^{-j}$ the second number is at most $2D\theta^{-1}2^{-j}X$. The sum over $j$ is at most $C\theta\log(1/\theta)X+C\log n$. No window with $b<w/(DT)$ is bisected, so there are at most $C\log n$ levels.
* There are at most $\theta X$ first windows. So all final windows together are at most $m\le C\theta\log(1/\theta)X$, for large $n$, since $\log n=o(X)$. The bisections are described by at most $Cm$ bits.
* A final window without a knot: $U^0+nF$ is affine in $x$. Let $V+nF$ be affine with the end values of $U^0$ rounded to multiples of $\sqrt wT$. The error is at most $\frac12\sqrt wT$.
* A final window with a knot has energy at most $w/b$. So $U^0$ varies by at most $\sqrt wT$ in it. Let $V$ be constant, the rounded value at the left end. The error is at most $\frac32\sqrt wT$.
* The rounded values form an integer sequence with at most $m+1$ entries and total variation at most $\sqrt{A_1}X+m$. The first entry has at most $Cn$ values. So there are at most $Cn\exp\{Cm\log(CX/m)\}$ sequences. $\square$

No event is needed, and no bound for visited cells. In a small simulation with four ways to place the knots, the number of final windows was between $1.02$ and $1.16$ times $\theta\log_2(4/\theta)X$, for $w=2^{-10},2^{-14},2^{-18}$ and $\theta$ from $0.25$ to $0.01$.

**Fine mesh.** Divide $\Delta$ into dyadic fine cells of length at most $n^{-3}$ in $y$. With probability tending to one none of them contains two observations. Let $l_j$ be the left end of the fine cell $j$. For $V\in\mathcal F$ let $D_j$ be the event that $|Z^0(l_j)-V(x)|\le3\sqrt wT$ for some point $x$ of the fine cell $j$. It depends on the observations before $l_j$ only. A window is a union of $M$ successive fine cells with natural length $w$. The index $j$ is *good* if the window that starts at $l_j$ lies in $\Delta$ and is good in the sense of the note. The other $j$ whose fine cell meets $K_\varrho$ are *bad*. As before their share is at most $C\varrho$ for large $n$.

**Stopping windows.** For $V\in\mathcal F$ let $\tau_1$ be the first good $j$ with $D_j$, and $\tau_{i+1}$ the first good $j\ge\tau_i+M$ with $D_j$. Let $\nu$ be the number of windows, $N_i$ the number of observations in the window $i$, and $E_i$ the event of step 3 in it, with $7.5\sqrt\lambda$ in place of $(R+6)\sqrt wT$. For the Poisson process and $\lambda\ge\lambda_0$, $P(E_i\mid\text{past})\ge p_0$. Now $\lambda_0$ and $p_0$ are absolute. For every $\zeta,m>0$
$$P\Big(\sum N_i\ge\zeta,\ \nu\le\tfrac\zeta{4\lambda}\Big)\le e^{-\zeta/2},\qquad P\Big(\nu\ge m,\ \#\{i:E_i\}\le\tfrac{p_0}2\nu\Big)\le e^{-p_0m/7}.$$
*Proof.* Let $\xi\ge0$ be a function of the counts in one window with $E\xi\le1$. Put $\Pi_j=1$ if no window fits after $l_j$. Put $\Pi_j=\xi_j\Pi_{j+M}$ if $j$ is good and $D_j$ holds, and $\Pi_j=\Pi_{j+1}$ otherwise. By induction from the right, $E(\Pi_j\mid\text{the past of }l_j)\le1$. Use $\xi=e^{N-(e-1)\lambda}$ and $\xi=e^{p_0/2}2^{-1_E}$. $\square$

**Rare time.** Let $D'\subset\Delta$ be a fixed set of share at most $\mu$. The natural time in $D'$ with $|z-z(o)-u|\le5\sqrt w$ is, for all $u$ with energy at most $DT$ at once, at most a variable with mean $C\mu^{1/7}\sqrt wT$.

*Proof.* These are the leaves of Lemma 3. A leaf of length $b$ with energy at most one contributes at most $b\,Q_{D'}\nu^{1/7}5\sqrt{w/b}$, and at most $\nu b$ if $5\sqrt{w/b}>1$. Hölder's and Jensen's inequalities give $CT\mu^{1/7}\sqrt w\,b^{1/4}$ for the leaves of length $b$. The leaves of length $w$ with energy above one contribute at most $\min\{CTw,\mu T\}$, which is at most $C\mu^{1/7}\sqrt wT$. $\square$ This uses `rare_envelope` as it is. There are no quiet cells and no trees.

**Proof of (L).** Let $L(B)\le L_*+\tau_n$ and $|B|\le\theta X$, and let $V\in\mathcal F$ belong to $B$.

1. By Lemma 5 at least $\frac{c_S}2\lambda X$ observations in $K_\varrho$ have $|g_B|\le\sqrt wT$. Such an observation in the fine cell $j$ has $|Z^0(l_j)-V|\le(1+\frac32)\sqrt wT+1\le3\sqrt wT$ at its own position. So $D_j$ holds.
2. *Bad indices.* Let $Y_j$ be the number of observations in the fine cell $j$ and $q$ its mean. For a fixed $V$, $\sum_{\text{bad}}1_{D_j}Y_j\le2q\,\#\{j\text{ bad}:D_j\}+\zeta$ outside probability $e^{-\zeta}$, since $Ee^{Y_j}=e^{(e-1)q}$ and $D_j$ is known before $Y_j$. Take $\zeta=\frac{c_S}{16}\lambda X$ and sum over $\mathcal F$. If $D_j$ holds then $|g_B|\le5\sqrt wT$ on the whole fine cell. So $q\,\#\{j\text{ bad}:D_j\}$ is at most $T^2$ times the rare time. Its mean is at most $C\varrho^{1/7}\lambda X$. By Markov's inequality at most $\frac{c_S}4\lambda X$ observations of point 1 have a bad index, outside probability $\eta$, if $\varrho\le\varrho(\eta)$.
3. So at least $\frac{c_S}4\lambda X$ observations are in fine cells with a good index and $D_j$. The stopping windows cover all of these. Take $\zeta=\frac{c_S}4\lambda X$. Then $\nu\ge c_4'X$ with $c_4'=\frac{c_S}{16}$, for all $V\in\mathcal F$ at once, if $\theta$ is small.
4. Take $m=c_4'X$. At least $\frac{p_0c_4'}2X$ windows have $E_i$, for all $V\in\mathcal F$ at once, if $\theta$ is small.
5. The windows are disjoint. At most $\theta X+1$ of them contain a knot of $B$. In at most $DT=o(X)$ of them $u$ varies by more than $\sqrt w$. So $\frac{p_0c_4'}4X$ windows are left. There $|g_B(l)|\le(3+\frac32+1)\sqrt wT$, and by the pattern $|g_B|\ge\sqrt wT$ with the right sign at the six points.
6. Steps 4 and 5 of the note apply to these windows. They give $\frac{p_0c_4'c_5}4w^{5/2}\le s$. This is a contradiction if $C_6=8/(p_0c_4'c_5)$. $\square$

The constants are chosen in the order $c_S,\alpha,\kappa,p_0\to c_5\to C_6\to\theta\to M_1$, and then $\eta\to\varrho$.

**What it saves.** Lemma 2 for general $\varphi_J$, Lemma 3 for the band, Lemma 4, the uneven cells, the constant $R$ and the exponent above $\frac16$ are not used in (L). The new parts are the net lemma, one induction and the rare time.

| Part | Lines (guess) |
|---|--:|
| Lemma 5, one interval at a time | 100 |
| Net lemma | 250 |
| Stopping windows | 200 |
| Rare time | 150 |
| Good indices | 150 |
| Gain and addition of gains | 250 |
| Final proof | 200 |
| Sum | 1300 |

The plan of the note has 1500 lines for (L). The saving in lines is moderate. The saving in risk is larger, since the entropy bound becomes deterministic and every probability is for one fixed curve.

*For Lean.* `dens_envelope` can carry the union bound. Apply it to $e^{-cX}$ times the sum over $V\in\mathcal F$ of the products $\Pi$, so that the mean is at most one. Then $Z$ has mean $O(\log n)$. On the event to be excluded $Z\ge cX$, and Markov's inequality gives $O(\log n/T)$.

**A smaller change.** If the author keeps the proof of the note, the net lemma can still replace Lemma 4 and the count of the sets $\mathcal A$ in step 6.

## 8. Shorter routes to (U)

I found no way to avoid an exponent above $\frac16$ for all $f'\in L^2$ with this method. The exponent of $2^m$ in (5.2) is $\frac12-3\beta$. Another threshold for fine cells does not help. With the threshold $w^32^{\gamma m}$ one needs $\beta(3+\gamma)>\frac12+\max(\gamma,0)$, and this is easiest at $\gamma=0$.

But there is a useful step between bounded $f'$ and $f'\in L^2$. A parent that is not fine has mean of $f'^2$ at least $c8^m$. If $f'\in L^p$ with $p\ge2$, then by Jensen's inequality $\mu_m\le C2^{-3pm/2}$. So the sum over $m$ converges if $\beta>\frac1{3p}$.

* With `visited_in` as it is, $\beta=\frac18$. This covers every $p>\frac83$.
* With `rare_envelope` as it is, $\beta<\frac16$. This covers every $p>2$.
* Only $p=2$ needs the new Lemma 1(b).

So the order for Lean should be: (L), then (U) for $f'\in L^p$ with $p>\frac83$, bounded in probability, then $p=2$.

## 9. What the author must change

1. Lemma 3: define visited cells for all curves on $T\Delta$ of bounded energy (R1).
2. Lemma 5: remove the sentence on end cells. Apply `grid_sum` on each interval of $K_\varrho$ (R2).
3. Section 7: say that `curve_cells_all` and `visited_in` assume `PosDens` and are bounds in mean, and that `level_sum` is for the linear density. Give the repair.
4. Decide if (U) in Lean has a constant that depends on the failure probability (R4).
5. Lemma 1(b): for Lean replace $\varepsilon^2\le\mu$ by $\varepsilon\le\mu^{1-\beta}$. Mention the reversed path.
6. Small points: replace $\tau_n$ by the maximum in the proof of (L), the dependence of $\varrho$ on $\eta$ (R3), subsequences for $m_1$, and the diagonal choice in section 1.
7. Recommended: use section 7 for (L).

**Not checked.** I did not build Lean and did not read the Lean proofs line by line, only the statements and the places where hypotheses enter. No second reader has seen the proof in section 7. The numerical tests cover the gain in step 4, the exponent in Lemma 1(b), the constants in step 7 and the size of the net. They do not test the theorem itself.
