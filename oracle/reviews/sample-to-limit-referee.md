# Referee report on "From the sample to the limit problem" and "Ratio one without hypothesis on the paper's grid"

**Status.** Written by an AI agent. No human has checked it. Part I concerns [sample-to-limit.md](../notes/wip/sample-to-limit.md) (STL) as committed in 9172708. Part II concerns [paper-grid.md](../notes/wip/paper-grid.md) (PG) as committed in 5f9ba86.
I read both notes in full, with MC sections 1 to 5, GL sections 1 to 6, GP sections 1 to 4.1 and RO sections 1 to 4. I did not recheck the proofs in those sources.

**The two notes share no fatal gap that I could find.**

* **STL.** Lemma 1, Lemma 2, Lemma 4, Theorem 1 (given (H)) and Theorem 2 are correct after small repairs. Corollary 3 is misstated for ties, and the repair is one line.
* **PG.** The theorem with exponent $\frac{17}5$, that is $G\le n^{22/51-\epsilon}$ for $b\asymp n^{-1/5}$, is correct given STL with its repairs. It covers $G\asymp n^{5/12}$ for the densities it allows.
* **False, outside the theorems:** the first half of Lemma X in STL, section 7 (finding 1). So the way to $G\ll n^{3/4}$ described there does not work.
* **An improvement:** (H′)(ii) is not needed for $b\asymp n^{-1/5}$ (finding 2).

# Part I. STL

## 1. Findings that matter

**1. Section 7, Lemma X, first bound. False.** *Severity: the lemma is wrong. No theorem uses it.*
The claim is $\sum_i|s_{i+1}-s_i|=O_P(\lambda^{-1/5})$ in a window. In fact the sum is of order one.

*Proof, from Lemma 1 of the note.* Scale to slope one and variance one. On the event $\mathcal A$ there are knots $p$ and $q$ in the two buffers, and $t^*$ is a knot. The heights are $|Y(p)|,|Y(q)|\le\gamma_0$ and $Y(t^*)\ge y_0$. The distances are at most $4L_0+1$. So some bin in $[p,t^*]$ has chord slope at least $(y_0-\gamma_0)/(4L_0+1)$, and some bin in $[t^*,q]$ has chord slope at most minus this. Hence $\sum|s_{i+1}-s_i|\ge2(y_0-\gamma_0)/(4L_0+1)$ on $\mathcal A$. This event has probability at least $p_0>0$, uniformly in $\lambda$. $\square$

*Why the heuristic fails.* It assumes that all bins have length $w$. But bins of natural length of order one cover a fixed share of the time. Each changes the slope by order one.

*Numbers.* Exact dynamic program for the Gaussian lattice, slope one, price $0$, mean per natural unit (8000, 4000, 1600, 600, 240 natural units, no standard errors computed):

| $\lambda$ | $\sum\lvert\Delta s\rvert$ | $\lambda^{1/5}\sum\lvert\Delta s\rvert$ | $\lambda^{-3/5}\sum\min(l,1)^{-1}$ |
|---:|---:|---:|---:|
| 30 | 0.28 | 0.56 | 0.94 |
| 100 | 0.26 | 0.66 | 0.99 |
| 300 | 0.24 | 0.76 | 1.03 |
| 1000 | 0.23 | 0.92 | 1.04 |
| 3000 | 0.22 | 1.10 | 1.04 |

*Consequence.* The bound $CR$ in step 1 is sharp in order. With the true orders $\lambda\varepsilon$ contains $\lambda\log n/T$. So the argument as built stops at $G\le n^{2/3-\epsilon}$ at best, not at $n^{3/4}$. The words "small exactly for $G\ll n^{3/4}$" must go, and the row on $n^{7/11}\le G\ll n^{3/4}$ in the status table must change.

*A possible repair, not proved.* Only cost *differences* between competing chains matter, not the total change of cost. The contribution of a long bin is common to two chains that both use it. A correct Lemma X would bound the change of a difference of costs, up to a part common to all near-optimal chains.

**1b. Lemma X, second bound, negative prices.** *Severity: minor, heuristic.* At price $-hp$ a site at distance $l_2$ from a knot is worth adding if its distance from the chord is below about $(hpl_2)^{1/2}$. This has probability of order $(hp)^{1/2}$ for every small $l_2$. So one knot adds $\sum_k(hp)^{1/2}\lambda/k\approx h^{1/2}\lambda^{2/5}\log\lambda$ to $\sum l^{-1}$. I expect $\lambda^{3/5}\log\lambda$, not $\lambda^{3/5}$. The program gives $\lambda^{-3/5}\sum\min(l,1)^{-1}=1.95,\,2.35,\,2.58,\,2.69,\,3.26$ at $\beta=-0.4$ for the five values of $\lambda$. At price $0$ it is nearly constant. A logarithm would only cost a logarithm in the range.

**2. (H′)(ii) can be dropped in the main case.** *Severity: none, this is an improvement.* The proof of Theorem 1 under (H′) uses (ii) only to replace $s$ by $\sigma$ at price $0$. Step 6 does this without a hypothesis, by rescaling the path, if $\lambda^{1/2}\sup_{[\zeta,1-\zeta]}|g'-f'|\to0$.
So *(H′)(i) alone gives $m_g/m_f\to1$ under (2.1), $\lambda\omega\to0$ and this condition.* The order is: price $\pm h$ to price $0$ at slope $s$ by (i), which is uniform in small $\theta$. Then slope $s$ to slope $\sigma$ by step 6.
For $b\asymp n^{-1/5}$ the slope error is at most $Cn^{-1/5}(\log n)^{1/2}$, and (2.1) allows $\lambda\le n^{10/33-\epsilon}$, so $\lambda^{1/2}\le n^{0.152}$. The condition holds on the whole range $T\ll G\le n^{7/11-\epsilon}$. The ratio then rests on (i) only.

**3. Corollary 3 and the "Consequence" of Lemma 1: ties.** *Severity: gap with repair.* The note says that all fits for one $q$ agree between two common knots. In the sample there can be ties, and then the *sets of minimizers* agree, not the fits. So the bound on $|m_q-\sum_jN_j(q)|$ is not proved for an arbitrary minimizer, neither with the largest counts $N_j$ nor with the smallest.
*Repair.* Let $N_j^+,N_j^-$ be the largest and smallest counts. The proof gives, for all minimizers at once,
$$\sum_jN_j^--\text{err}\le m_q\le\sum_jN_j^++\text{err}.$$
This is enough. Bound (6.2) and step 5 hold for every minimizer of A, so for $N_j^+$ and $N_j^-$. The minimizer of B at price $0$ is unique almost surely, because $\tilde Y$ is Gaussian. **With this change "for all minimizers at once" is justified.**

**4. Step 1 and Lemma 4: the coupling needs one more sentence.** *Severity: gap with repair.* The note does not say in which order the replacement and the KMT coupling are made, or how $\tilde Y_j$ is defined for all $j$ on one space. Section 9, item 4 has only the idea.
*Repair.* Let $\mathsf K_j$ be the conditional law of the centred Gaussian path in $W_j$ given the Poisson sample there, under the KMT coupling. Given the data, draw the path from $\mathsf K_j$ with extra randomness that is independent over $j$ and of everything else. For each pair $(j,k)$ Lemma 4 then puts the law of the two paths and $(S_j,S_k)$ within $o(1)$ of the law in which the paths are independent of each other and of $(S_j,S_k)$, with the right Gaussian laws. The reason is that a kernel does not increase total variation. The drift $T\int(f-\bar g)$ depends on $S_j$ only and is added afterwards. So KMT and the independence of $S_j$ are compatible.
The coupling holds in each window with probability tending to one, not in all windows at once. The bad windows are a share $o_P(1)$, and Lemma 2 with the inequality of Cauchy and Schwarz bounds their counts.

**5. Step 5 into step 6: expectations do not pass through total variation.** *Severity: gap with repair.* The bound for $\mathbb E\,\mathcal N$ is proved when $\tilde Y$ is Gaussian given $S_j$. The true joint law is only within $o(1)$ of this. As $\mathcal N$ can be as large as $2R\lambda$, its true mean is not controlled.
*Repair.* Couple the true pair and the ideal pair so that they agree outside an event of probability $o(1)$. On that event bound $w^{1/2}|N_A-N_B|$ by Lemma 2 with the inequality of Cauchy and Schwarz. PG, step (e), does this.

## 2. Minor points

6. **Lemma 1, setting.** Item 2 bounds $|D'(t)|$ by $C\eta|t-i|$ with $D=T\int(q-f)$. This needs $|f'-\sigma|\le\eta|\sigma|$ on $I_0$ too, that is $f\in\mathcal Q_\eta$. (For the lattice the reference target is linear.) The statement does not ask for it. It holds in the application.
7. **Lemma 1, second case.** The interval of length $d$ must lie inside the interval of the fit, not only in $I_0$. For $d\le C(L_0)$ the statement is empty, so nothing else is lost.
8. **Lemma 1 for $K_{\theta,\beta}$.** Existence and uniqueness on all of $\mathbb Z$ need guards at all distances, as in MC. The version in the note stops at $(\log n)^2$, and the lattice has no $n$. One sentence repairs this: the guards hold at all distances with positive probability, and stationary ergodic shifts give infinitely many common knots.
9. **Lemma 1, item 1.** The proof bounds the probability of a violation near the tip without conditioning. Say that this is subtracted from $\Pr(\mathcal A^\kappa)\ge\Pr(\mathcal A)$, where $\mathcal A^\kappa$ drops the cone within $\kappa$ of the tip. So $\kappa$ is chosen with $C\Lambda\sqrt\kappa<\frac12\Pr(\mathcal A)$, and $C$ does not depend on $\lambda$. Also say that a tie for the argmin counts as a violation. The term $C\sqrt\lambda/T$ covers it.
10. **Lemma 2, statement.** Corollary 3 uses it for unit cells inside $W_j$, with a fit constrained at the ends of $W_j$ and not of the cell. The statement covers only global fits and fits constrained at the ends of $I$. The proof is local and covers all fits on an interval that contains $I$. Say so.
11. **Step 4, the error $C(\zeta+R^{-1/2})$.** The variance is at most $C(\zeta+\frac1R)+o(1)$. Chebyshev's inequality does not give a deviation $\zeta+R^{-1/2}$ with small probability. Use the deviation $(\zeta+\frac1R)^{1/4}$, which is exceeded with probability at most $C(\zeta+\frac1R)^{1/2}+o(1)$. The limits are unchanged.
12. **Step 4, the limit $\nu_*(-h_s)$.** (H) gives continuity of $\nu_*$ at $0$ only. So for random $s\to\sigma$ the means need not converge to $\nu_*(-h_\sigma)$. Use one price: $\psi(\theta_s,-h_s)\le\psi(\theta_s,-\bar h)$ with $\bar h=h\sup f_0^{-3/5}|s|^{-4/5}$. Then the upper limit has $\nu_*(-\bar h)$, and $h\to0$ gives $c_*$. The note hints at this in brackets. The displayed formula should be changed. The price $\bar h$ must be at most the $b$ of (H).
13. **Section 1.** The letter $b$ is used for the range of prices and for the bandwidth.

## 3. What I checked and found correct

* **Units and exponents.** Mesh $1/\lambda$, cost, $p=w^3$, $\theta_s$, $\beta_s$, $J$. (2.1) is $G\le n^{7/11-\epsilon}$. $\lambda^{28/5}\ll T$ is $\lambda\ll n^{5/84}$, that is $G\ll n^{11/28}$. The third term of (6.1) times $\lambda$ is $(\lambda^{11/10}\log n/T)^2$.
* **Lemma 1, item 1.** At scale $d'$ the two block minima agree up to $h$ with probability at most $C(h+\frac1T)/\sqrt{d'}$. The two one-sided excursion factors are independent of this up to constants. Their sum over blocks is bounded, since $\sum_k\{k(K-k)\}^{-1/2}$ is bounded.
  *Simulated* for a normal walk on an interval of length one: the probability divided by $\Lambda\sqrt\kappa$ is $1.10,\,1.32,\,1.39,\,1.40$ at $\lambda=10^2,10^3,10^4,5\cdot10^4$ ($\Lambda=1$, $\kappa=0.04$), and between $0.8$ and $1.6$ for the other three choices. It levels off. For Poisson steps the probability of a tie within $\kappa$, times $T/\sqrt\lambda$, is $0.61,\,0.88,\,0.93$ at $(\lambda,T)=(10^2,50),(10^3,200),(10^4,600)$. This agrees with the second term.
* **Lemma 1, item 4.** The errors from the bias, the drift and the price of the lost knots are proportional to $|c_1-t^*|+|c_2-t^*|$, and so is the gain in noise, by the cone. If $c_1=c_2\ne t^*$ no knot is lost. If $t^*$ is one of several knots in $S$, the same comparison removes the others. So the common knot is exact. The variation of $f'$ enters through $\eta$ only. The sign of $\sigma$ plays no role, because the cost is even in the path.
* **Exact common knots, numerically.** I solved six problems on one lattice path: prices $0,\pm0.4p$ on the whole interval, price $0$ on the middle half, slope $1.02$ with price $0.4p$ on the middle half, slope $0.98$ with price $-0.4p$ on the whole. In the middle half, 3 natural units from its ends, 56% to 70% of the knots of the first problem are in all six, for $\lambda$ from 30 to 3000. There are 1.2 to 2.6 of them per natural unit. This does not test the constant $p_0$.
* **Long bins.** A bin that meets $[\zeta,1-\zeta]$ and leaves $[\frac\zeta2,1-\frac\zeta2]$ is macroscopic, so $\int|e'|\to0$ is enough there.
* **Lemma 2.** (4.1), and the weighted sum. With $\bigl(\frac{l}{l_1l_2}\bigr)^{1/2}\le l_1^{-1/2}+l_2^{-1/2}$ the price term sums to $C\lambda w^{3/2}\ell\,l_1^{-1/2}$, and $\lambda w^{3/2}\ell_Y=c_0Y$. The lattice term is $o(1)$ under $\lambda^{4/5}\log\lambda=o(T)$. The weight telescopes and costs $(\lambda S)^{1/2}$ once. The cell counts follow from GL, Lemma 2 with $\mu=1$. Short runs add a power of $\log\lambda$, also in moments. The bound holds for all targets at once, since it uses the slopes only through $M_0$.
* **Lemma 4.** The shift $R^{3/2}/(nb^3)$, the smoothing scale $(nb^3)^{-1/2}$, and the extra points, which give $(Rb/T)^{1/2}$. $\varphi'$ is monotone on the smoothing range, so the uniform part exists. The smoothing points lie outside $W_j$ because $Tb\to\infty$. For two windows the kernel cut at $\frac\zeta4$ separates the points.
* **(6.1) and (6.2).** The Abel summation is right with $\delta=0$ at the ends of $W$. The bound applies to $K_A$ with slopes of $Y$ and to $K_B^{\pm h}$ with slopes of $\tilde Y$. (6.2) follows by adding two inequalities, and it holds for every minimizer.
* **Step 2.** The drift costs $R^{3/2}|s-\sigma|$ without a power of $\lambda$. The variances cost $\frac RT(R\lambda)^{1/2}$.
* **Step 5.** Both cases of $p_0\in K_A\triangle K_B$ are right, with $V$ restricted to short bins. The event concerns $\tilde Y$, $s$ and $\varepsilon_0$ only, so ties in the discrete problem A do no harm. The union over $(\lambda\ell')^2$ parabolas gives $A_1^{5/2}\lambda^3\varepsilon_0^{1/2}$.
* **Step 6.** For $g$ and for $f$ the window is compared with the same law D. For $f$ this uses $S_j=\sigma$ and $\omega_f\le CR/T$, which the condition on $\log n/T$ contains. The variance of both averages tends to zero as in step 4, since the conditional means are deterministic up to $o(1)$. No coupling of the two fits is needed.
* **Section 7, $C^{1,\alpha}$.** The drift is $R^{1+\alpha}T^{-\alpha}$ and $\omega$ gets $(R/T)^\alpha$. Theorem 2 still needs its condition on the slope error.
* **Section 8.** The counterexample to uniformity over all boundary data is correct.

# Part II. PG

## 4. Step by step

* **(a) Knots next to long bins. Correct.** Bins longer than $\ell'$ in one fit are disjoint, so their left ends are more than $\ell'$ apart and lie in distinct cells. With $\ell_Y=c_0Yw\asymp A_1w$ Lemma 2 gives $w^{-1/2}Y^{-3/8}$ up to constants. A long bin has two ends, which costs a factor two. *Minor:* the step needs $Y\ge1$, so say $A_1\ge4c_0$.
* **(b) The near tie. Correct,** as in STL, step 5. It holds for every minimizer of A.
* **(c) The split. Correct.** The cost to the left of $p_0$ and the cost to the right see $z$ only through the two bins at $p_0$. The restriction to bins of length at most $\ell'$ is a separate condition on $a$ and on $c$. So $V$ is a sum of two minima, and $\alpha_a,\gamma_c,V^\neg$ do not depend on $z$.
* **(c) The envelope. Correct.** Two terms of one minimum have different leading coefficients, so they cross at most twice. Each envelope has at most $2N-1$ pieces, and the sum has at most $4N-3$.
* **(c) The length on one piece. Correct.** The set $\{|\kappa(z-z_0)^2-u|\le2\varepsilon_0\}$ has length at most $2(4\varepsilon_0/\kappa)^{1/2}$. With $\kappa\ge\frac2{\ell'}$ this is $2\sqrt2(\varepsilon_0\ell')^{1/2}$, below the bound in the note.
  *Checked numerically* on 12 short random paths ($\lambda=12$, $N=9$): the split agrees with a direct dynamic program to $2\cdot10^{-15}$, $V$ has at most 28 pieces against the bound 36, and the *total* near-tie length is at most $3.6(\varepsilon_0\ell')^{1/2}$ on these paths.
* **(Q4). True in the ideal law, but the wording is wrong.** *Severity: gap with repair.* The note says "Given $S_j$ and the inside of the window". Given the inside, $\tilde Y$ is almost determined, because KMT builds it from the sample. It is not Gaussian then. The right statement is: *there is a coupling of $(\tilde Y,S_j)$ with a pair $(\tilde Y',S_j')$ that agrees with it outside an event of probability $o(1)$, and given $S'_j$ alone $\tilde Y'$ is Gaussian with independent increments of variance between $\frac c\lambda$ and $\frac C\lambda$.* This follows from Lemma 4 with the repair in finding 4.
  Then the conditioning in (c) is legitimate. It is on $S_j'$ and on the other grid values of $\tilde Y'$, and the event $\{|V-V^\neg|\le2\varepsilon_0\}$ is a function of $(\tilde Y',S_j')$. **It must not involve $\varepsilon$ or problem A, which are not independent of $z$.** The note respects this, since $\varepsilon_0$ is deterministic. Say it explicitly.
* **(d) The exponent. Correct.** $-\frac15+1+\frac12+\frac35-\frac15=\frac{17}{10}$, and $A_1$ has the power $\frac32$. The third term of $\varepsilon_0$ gives $\lambda^{23/5}(\log n)^2/T^2$, which is smaller. $\lambda^{17/5}\ll T$ is $\lambda\ll n^{5/51}$, that is $G\ll n^{22/51}$. At $G=n^{5/12}$ the ratio is $n^{-1/20}$, times the logarithm.
* **(e) Exceptional events. Correct** if "the decoupling fails" is the event that the coupled pairs differ. The failure of the KMT bound and of (6.1) belongs to the same list. This step also repairs finding 5 for STL.
* **(f) Order of the limits. Correct.** First $n\to\infty$ with $R,\zeta,A_1,k_0$ fixed, then $k_0\to\infty$, then $A_1\to\infty$, and only then $R\to\infty$ and $\zeta\to0$ through Corollary 3 and the variance. *Minor:* the note does not name the last two. The bound has the factor $R$, so $A_1$ must go first.

## 5. Side remarks in PG, section 4

14. **"Would reach the limit $n^{7/11}$ of STL". Wrong arithmetic.** *Severity: minor, heuristic.* A near-tie count $\lambda^{7/5}\varepsilon$ per natural unit must be small against $\lambda^{1/5}$. This is $\lambda^{6/5}\varepsilon\to0$, and with $\varepsilon\approx\log n/T$ it is $G\le n^{11/18-\epsilon}$. Here $\frac{11}{18}=0.611<\frac7{11}=0.636$. Also, the $\frac7{11}$ does not come from $\varepsilon$ at price $0$. It comes from the price term $\lambda^{1/10}$ in (6.1).
15. **A random price.** *Severity: the sketch is incomplete.* The argument compares A with B at a random price. It must still compare slope $s$ with slope $\sigma$. The rescaling in step 6 does this if $\lambda^{1/2}\sup|g'-f'|\to0$, and it changes the price by a factor $1+o(1)$, which the average over the price absorbs. State the condition. For $b\asymp n^{-1/5}$ it holds up to $n^{7/11-\epsilon}$. With this I see no obstacle.
16. **The gain from sites near the tube** ($\lambda^{12/5}\varepsilon\to0$, $G\le n^{1/3+5/36}$). The arithmetic is right. It is marked heuristic, and I agree that the dependence of the curve on $z$ is the difficulty.

# Verdict by statement

| Statement | Verdict |
|---|---|
| STL, Lemma 1 | correct, small changes in the wording (6 to 9) |
| STL, long bins | correct |
| STL, Lemma 2 | correct given the quoted steps, state it for fits on larger intervals (10) |
| STL, Corollary 3 | correct with largest and smallest counts as an upper and a lower bound (3) |
| STL, Lemma 4 | correct |
| STL, step 1, (6.1) | correct after the repair of the coupling (4) |
| STL, steps 2 and 3, (6.2) | correct |
| STL, Theorem 1, given (H) or (H′) | correct after repairs 3, 4, 11, 12. (H′)(ii) is not needed if $\lambda^{1/2}\sup\lvert g'-f'\rvert\to0$ (2) |
| STL, step 5 | correct |
| STL, Theorem 2, $G\le n^{11/28-\epsilon}$ for $b\asymp n^{-1/5}$ | correct after repairs 3, 4, 5. Superseded by PG |
| STL, bandwidth from the sample, tight on a dyadic menu | correct |
| STL, $f\in C^{1,\alpha}$ | correct |
| STL, Lemma X, first bound | **false**, the sum is of order one (1) |
| STL, Lemma X, second bound | plausible at price $0$, probably a logarithm short at negative prices (1b) |
| STL, "small exactly for $G\ll n^{3/4}$" | **wrong**, the method as built stops at $n^{2/3}$ at best (1) |
| STL, zeros of $f'$ | sketch, not refereed |
| STL, section 8, counterexample | correct |
| STL, section 8, (H-box) and Lemma T give (H) | heuristic, as marked |
| PG, (Q4) | correct after rewording: given $S_j$ only, for a coupled copy |
| PG, (a) to (f) | correct, with the wording changes above |
| PG, Theorem, $G\le n^{22/51-\epsilon}$ for $b\asymp n^{-1/5}$ | correct given STL with repairs 3 and 4 |
| PG, the grid $G\asymp n^{5/12}$ | covered for $f\in C^{1,1}[0,1]$ with $\inf f,\inf\lvert f'\rvert>0$. Not for the normal density, as the note says |
| PG, random price | plausible sketch, needs the slope condition (15) |
| PG, heuristic limit $n^{7/11}$ | wrong, it is $n^{11/18}$ (14) |
