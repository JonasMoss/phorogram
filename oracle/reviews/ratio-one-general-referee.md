# Referee report on "The pilot has as many bins as the oracle"

**Status.** Written by an AI agent, the same one that wrote the [report on the two drafts](sample-to-limit-referee.md). No human has checked it. It concerns [ratio-one-general.md](../notes/ratio-one-general.md) as committed in 930778b.
I read the note in full and compared it with my earlier findings. I read [normal-grid-count.md](../notes/normal-grid-count.md) (NG) in full, with its proofs, and the appendix "The cross-validated pilot" of [histograms.tex](../note/histograms.tex). I did not recheck the lemmas that NG quotes. This is a check by reading and by hand. I ran no new programs for it.

**Verdict.** I found no fatal error. Theorem 1, Theorem 2 (given (J)), Theorem 3 (given (H)) and Corollary 5 are correct after small repairs. Three repairs are more than wording: findings 1, 2 and 3. Each takes a few lines. The repairs from the earlier report were made correctly.

## 1. Findings that need a repair

**1. Section 5, "Moments". The bounds for $g_b$ hold only while $|g_b'|\le M_0$.** *Severity: gap with repair.*
The note says that $w^{1/2}N_A$ and $w^{1/2}N_B^\beta$ are bounded in $L^4$, because Lemma 2(i) holds for all slopes $S_j$ at once. Lemma 2(i) holds for all targets with $|q'|\le M_0$. For $g=g_b$ the bound $|g_b'|\le M_0$, and so $|S_j|\le M_0$, holds only with probability tending to one. On the exceptional event the count can be as large as $2R\lambda$, so $L^4$ bounds do not follow from "probability tending to one". Steps 3a(e), 4 and (5.3) use them.
*Repair.* By Bernstein's inequality on a mesh the event $\sup|g_b'|>M_0$ has probability at most $n^Ce^{-cnb^3}$. As $nb^3/\log n\to\infty$, this is at most $n^{-K}$ for every $K$ and large $n$. The counts are at most $2R\lambda\le n$. So the event adds $o(1)$ to every moment. The ideal law keeps the law of $(S_j,S_k)$, so the same holds there and for $M_j^\beta(S_j)$. For deterministic $g$ there is nothing to do. The other half of the argument is right: the sample in $W_j$ has a bounded density with respect to the Poisson one, and a kernel keeps this bound.

**2. Corollary 5, tails: the region is not $[M,\infty)$.** *Severity: gap with repair.*
The note applies NG, Theorem 1, to $W=[M,\infty)$ and $W=(-\infty,-M]$ within the core. The theorem needs condition (B) on every shell. NG proves (B) only where $b^2x^2\le C$ and only out to the first shell with $n_U<n^{1/3}$, that is for $|x|\le C\sqrt{\log n}$. The core goes to $2n^{1/12}$. Also $M$ must be an end of a shell.
*Repair.* Take shells that start at $M$, and let $W$ be the shells in $[M,\infty)$ out to the first with $n_U<n^{1/3}$. Beyond $W$ count observations: they number $O(n^{1/3})$ in mean and bound the *occupied* bins there. The empty bins there are not bounded, and they need not be, since $m_q$ counts occupied bins. The displayed bound is then right. The two half lines are treated separately.

**3. Corollary 5, "for all minimizers".** *Severity: gap with repair, one sentence.*
The knots in $W$ are bounded for a minimizer without adjacent empty bins. An arbitrary minimizer can have many free cuts between empty cells.
*Repair.* Merge adjacent empty bins. This gives a minimizer with the same occupied bins, to which the proof of Proposition 5 applies. All bounds there are for all such chains at once, so the largest number of occupied bins in $W$ is bounded in mean.

## 2. Minor points

4. **Section 2, long bins, cases.** The first case needs $B\subset[\frac\zeta2,1-\frac\zeta2]$. A bin inside a steep interval that reaches $0$ or $1$ and leaves $[\frac\zeta2,1-\frac\zeta2]$ is in neither case as written. It contains an interval of length $\frac\zeta2$ in the steep interval, so the second argument covers it. Let the first case be "$B$ lies in a steep interval and in $[\frac\zeta2,1-\frac\zeta2]$".
5. **Lemma 2(ii), hypothesis on $f$.** The proof says that a bin costs $(\Delta Y)^2/l$ plus at most $Cl^3$ and that all of (i) carries over. The energy bound and (3.1) use the slope of $f$ as well as that of $q$. So add $|f'|\le3\delta$ on $I$. It holds on the flat intervals. The constants $C_r$ depend on $\inf f$ and $\sup f$. Say so.
6. **Step 4, the parameter $\zeta'$.** $S_j$, and so $X_j$, is defined with a kernel cut at $\frac{\zeta'}4$. So "for every fixed $\zeta'$" concerns a different $X_j$ each time. The statement in italics does not follow for one fixed definition. This is harmless: $N_j^\pm$ and $\Sigma^\beta$ do not depend on $\zeta'$. For each $\zeta'$ steps 3a and 4 give $\limsup_n\Pr(|\cdot|>\eta)\le C_{R,\delta}\zeta'/\eta^2$ for the difference of their averages. Then let $\zeta'\to0$. State step 4 in this form.
7. **Corollary 5, the middle.** Say that $M$ is fixed while $n\to\infty$ and then $R,\zeta,\delta$ go to their limits, so that all constants may depend on $M$. Say also that only windows inside $[-M,M]$ are used, and that the two windows cut by $\pm M$ cost $O_P(w^{-1/2})$ knots for fixed $R$.
8. **Corollary 5, uniformity.** "For every deterministic sequence, so uniformly" is right, but give the reason: if $\sup_b\Pr_b(|m_g/m_f-1|>\eta)$ did not tend to zero over $C''^{-1}\le bn^{1/5}\le C''$, a sequence of near-maximal $b_n$ would contradict the result. The union over the bounded number of menu elements then costs a constant factor.
9. **Status and marks.** NG is called "refereed". Its own status line says that the repairs were not reread. Corollary 5 is "given NG", but it also uses GL, Theorem 2(a) (through NG) and the appendix of histograms.tex. Theorem 1 is marked [P] without condition, while Lemma 2 is "[P, given GP and GL]". Put the same words at Theorem 1, or say once that all results rest on the quoted lemmas, some of which are on paper only.
10. **The result table.** The sentence above it fixes $f\in C^{1,1}[0,1]$, $\inf f>0$ and a reflected pilot with $b\asymp n^{-1/5}$. The second row is outside this setting. Separate it, or say so. Theorem 1 itself is more general than the first row, which is fine.
11. **NG is now out of date.** Its status line and its section 7 list the ratio as open.

## 3. What was asked, and the answers

**Section 2 and the order of the limits.**
* *Flat and steep intervals: correct.* Compactness gives finitely many intervals. Off them $|f'|>\delta$, and by continuity the sign is constant on each. For small $\delta$ there is a steep interval, since $f$ is not constant.
* *Second case of the bound on long bins: correct.* A bin that meets $D$ and leaves its steep interval covers at least $\zeta$ of it. A constant misses $f$ there by at least $c\delta\zeta^{3/2}$ in norm. The bound for $\|H_q-f\|$ uses $\int|e'|\to0$, which holds although $e'$ is $O(1)$ near $0$ and $1$.
* *$|g'|\le3\delta$ on flat intervals: correct* inside $[\zeta,1-\zeta]$, as $\sup|e'|\to0$ there and $\delta$ is fixed. It is used only there. Near the ends of $[0,1]$ part (i) is used.
* *Lemma 2(ii): correct* with finding 5. I checked the change of units. The bias is $Cl^3$, the variance is $f$ per unit, the mesh is $1/\lambda_\delta$ and the height step is $\delta^{1/3}/T$. The exponent is $\frac23-\frac2{15}=\frac8{15}$. The slope bound in the new units is absolute, so $C_r$ does not depend on $\delta$. Only the threshold for $n$ does. The same holds for $g$, because the bound is for all targets at once. If $f$ is constant on an interval the bound is not sharp, but it is enough.
* *Corollary 3: correct.* The error has three parts. $\frac{C_\delta}R$ comes from the ends of windows, with the rate in Lemma 1. $C_\delta\zeta$ comes from the pieces at the ends of the intervals, whose number depends on $\delta$. $C\delta^{8/15}$ comes from the flat intervals. The order $R\to\infty$, $\zeta\to0$, $\delta\to0$ removes them, and $m_f\ge cJ$ has a $c$ that does not depend on these. The splicing argument with ties is right.

**Step 4: correct** with findings 1 and 6. Centring at $M_j^\beta(S_j)$ is right. In the ideal law the two brackets are independent given $(S_j,S_k)$ and have mean zero. The passage to the true law uses the $L^4$ bound in both laws. This replaces the wrong use of Chebyshev's inequality in the draft. The bad windows have an expected share $o(1)$, and the $L^2$ bound turns this into $o_P(\mathcal Jw^{-1/2})$ knots.

**Corollary 5.**
* *Is the tail bound local? Yes,* for $W$ as in finding 2. NG, step 1, compares the fit with one bin between two of its knots. Step 2 merges two neighbours. Lemma 1 uses the first and the last knot in a block. The chains are counted inside $W$. Nothing outside $W$ enters, except one bin across each end.
* *Is the sum over shells beyond $M$ equal to $\{\epsilon(M)+o(1)\}J$? Yes.* The first term is a sum over the shells in $W$. With $r_U\asymp1/(1+|x|)$ it is at most $CJ\int_{|x|\ge M-1}\{(x^2+1)\varphi_0\}^{4/15}dx$, and $C$ does not depend on $M$, since the constant in (B) is the same for all shells. The pilot term is $J(nb^3)^{-4/15}\sqrt{\log n}$ with $nb^3\asymp n^{2/5}$. The ties add at most $n^{0.31}$ up to logarithms by my count for $b\asymp n^{-1/5}$. All other terms are $n^{1/3}$ up to logarithms. All are $o(n^{7/20})$.
* *Do sections 2 to 5 localize inside the global fit? Yes.* Long bins are the only global step, and the argument given is right: $\|H_{\rm cells}-f\|\to0$ and $\|g_b-f\|\to0$ on the core, while a long bin over a fixed piece of a steep interval costs a constant that depends on $M$. Lemma 1 (second case), Lemma 2 (fits on larger intervals) and Lemma 4 (points near the windows) are local. The conditions of Theorem 1 hold with room $n^{-1/20}\log n$.
* *Range of the bandwidth: correct.* The appendix gives $M_{\hat b}\le9M_{b_*}+8F/n+288Z$ and $\mathbb EZ\le C\log(en)/n$. So $Z\le n^{-4/5}$ with probability tending to one by Markov's inequality. For the normal density
$$\|\mathbb Eg_b-f\|^2=\frac1{2\sqrt\pi}\Bigl\{1+\frac1{\sqrt{1+b^2}}-\frac{2\sqrt2}{\sqrt{2+b^2}}\Bigr\},$$
which is $\frac{3b^4}{32\sqrt\pi}(1+o(1))$ as $b\to0$ and positive on $(0,1]$. So the lower bound $cb^2$ holds on the whole menu. The two terms of $M_{\hat b}$ give the two sides of the range. This is sharper than the range in NG, and the sharper range is needed here.
* *Uniformity over sequences: correct,* see finding 8.
* *The limit under (H): correct.* $f'^2/f=x^2\varphi_0$. The tail is removed by $M\to\infty$.
* *The ratios quoted from NG, section 6, agree with its table.*

## 4. The earlier repairs

| Earlier finding | In the merged note |
|---|---|
| Lemma X, first bound false | removed, and the lower bound is stated with the right proof. The range $n^{2/3}$ is right |
| (H′)(ii) not needed | done, (J) is (H′)(i). The price factor $(\sigma/s)^2$ in step 2 is handled by $2h$ |
| Ties in Corollary 3 | done correctly, with $N_j^\pm$ |
| Order of KMT and independence, (Q4) | done correctly, (4.1) and the kernels $\mathsf K_j$ |
| Means and total variation | done correctly in step 3a(e), up to finding 1 |
| Lemma 1: hypothesis $f\in\mathcal Q$, place of the interval, guards on $\mathbb Z$, the tip | done |
| Lemma 2 for fits on larger intervals | done |
| Chebyshev's inequality in step 4 | replaced by the new step 4 |
| Continuity of $\nu_*$ only at $0$ | done, with one price $\bar h$ |
| Heuristic limits $n^{11/18}$, $n^{17/36}$ and the random price | corrected |

I also rechecked the exponents: $\frac{17}{10}$ in step 3a(d), $\lambda^{23/5}$ for the third term, $\frac{22}{51}$, $\frac7{11}$, and $\lambda^{1/2}\le n^{0.152}$. With the bound of the revised Lemma X the price term in step 1 is $\lambda^{-1/5}$, so $n^{2/3}$ would indeed be reached.

## 5. Verdict by statement

| Statement | Verdict |
|---|---|
| Section 2, intervals and long bins | correct, change the split into cases (4) |
| Lemma 1 | correct |
| Lemma 2(i) | correct given the quoted steps |
| Lemma 2(ii) | correct with $\lvert f'\rvert\le3\delta$ added (5) |
| Corollary 3 | correct |
| Lemma 4 and (4.1) | correct |
| Moments in section 5 | correct after repair 1 |
| Steps 1, 2, 3a, 3b | correct, 3a(e) uses repair 1 |
| Step 4 | correct after repairs 1 and 6 |
| Theorem 1 | **correct** after repair 1, given the quoted lemmas |
| Theorem 2, given (J) | correct after repair 1 |
| Theorem 3, given (H) | correct after repair 1 |
| Remarks on smaller grids, bandwidth from the sample, $C^{1,\alpha}$ | correct |
| Corollary 5, deterministic $b\asymp n^{-1/5}$ | **correct** after repairs 1, 2, 3, given NG |
| Corollary 5, cross-validation | correct after the same repairs |
| Corollary 5, limit under (H) | correct after the same repairs |
| Section 7, lower bound for the slope sum | correct |
| Section 7, heuristics and sketches | plausible, as marked |
| Section 8, counterexample | correct |
| Result table | exact for the first, third and fourth row. The second row is outside the setting stated above the table (10) |
| Status paragraph | right about what is new. NG and the quoted lemmas should be described more exactly (9) |
