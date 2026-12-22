# Referee report B on general densities

Report on sections 1, 2, 5, 6 and 8 of [general-densities.md](../notes/general-densities.md): the identities, Lemmas 1 to 3, Theorems 2, 3 and 5, and the corollary.
Read against the [draft](../note/count-growth.tex), its [audit](../note/count-audit.tex) and [borel-law.md](../notes/borel-law.md).
Theorem 1 and Proposition 4 belong to the other referee.

## Verdicts

| Part | Verdict |
|---|---|
| Split identity (1), cutting (2), locality | Correct |
| Lemma 1 (contacts) | Correct |
| Lemma 2 (comparator) | Correct |
| Lemma 3 (one interval) | Correct, with trivial repairs (issues 4, 5) |
| Theorem 2, countable partitions | Correct, given that $L_*>-\infty$ is added (issue 3) |
| Theorem 2, uniform grids | Correct, with one line added (issue 6) |
| Theorem 3 | Upper bound correct. One sentence after it is false as worded (issue 1). |
| Corollary and its list | Upper bound correct. The matching lower order rests on Theorem 1. |
| Theorem 5 | Correct after a repair of step 3 (issue 2), **conditional on Theorem 1(b)** |

I found no fatal error. Issues 1 and 2 are the only ones where the text claims something it does not prove.

## Issues

**1. Theorem 3, "$m^+=o_P(n^{2/3})$ whenever $f'=0$ almost everywhere". Severity: gap (false as worded, easy repair).**
The upper bound needs $\sum_k w_{S_k}^{2/3}<\infty$, and this sentence drops it. Without it the claim fails. Take a decreasing step density with height proportional to $2^{-j}$ on plateaus of
length $2^jj^{-a}$, $1<a<3/2$. Then $f'=0$ almost everywhere and $I(f)=0$, but the argument of Proposition 4 gives $m^-\ge c(n/\log n)^{1/a}\gg n^{2/3}$. The note itself says so below its table.
*Repair:* "whenever $\sum w_{S_k}^{2/3}<\infty$ and $f'=0$ a.e." The example of one plus a Cantor function (normalized) is fine.

**2. Theorem 5, step 3, "$w$ tends to zero for shrinking neighbourhoods". Severity: gap (repairable in two lines).**
This is false if $f$ is unbounded at the end of a piece. For Beta(0.3, 1) every neighbourhood of 0 has $\sup f=\infty$, so $w=\infty$ and Lemma 3 says nothing. The theorem claims to cover this case.
*Repair:* fix the partition from (H2) first. Choose a finite set $K$ with $\sum_{k\notin K}w_{S_k}^{2/3}<\varepsilon$. This removes the far shells and also the shells near poles.
On $S_k$, $k\in K$, $f$ is bounded and of bounded variation. Choose the compact $J$ inside these $S_k$ and inside the strictly monotone pieces. What remains of these $S_k$ is constant pieces ($V=0$, count $O(n^{3/5})$)
and finitely many short intervals with $w\le|S|\,\psi_{S_k}\to0$. Lemma 3 then gives $\varepsilon n^{2/3}+o(n^{2/3})$.

**3. Setting, $L_*$ for $f\notin L^2$. Severity: minor (omission).**
All of $m^\pm$, $L_*+\tau$ and locality need $L_*>-\infty$. This is not stated. It is true for each sample with distinct observations.
*Proof:* a bin with $c\ge1$ observations, length $h$ and probability $p$ contributes $\frac c{nh}\left(\frac cn-2p\right)$. This is negative only if $p>c/(2n)\ge1/(2n)$. By absolute continuity that forces $h\ge h_0>0$, with
$h_0$ depending on $f$ and $n$ only. The contribution is then at least $-2/h_0$, and there are at most $n$ occupied bins.

**4. Lemma 3, choice of $M$. Severity: minor.**
For $V_S=0$ the formula gives $M=0$, while Lemma 2 needs $M\ge1$. Constant pieces are exactly where this is used.
*Repair:* $M=\max(1,\lceil\cdot\rceil)$. All later bounds hold unchanged, since $X\ge2$.

**5. Lemma 3, wording. Severity: minor.**

* Locality gives $L_{[a,b]}(H)\le L_{[a,b]}(\pi)+\tau$, so $D_S$ needs the term $n\tau$. Restrict to $\tau\le\psi_S/n$, a deterministic bound.
  The threshold may depend on $S_k$: for a fixed sample only finitely many $S_k$ contain observations, so the limits can be summed.
* The noise has at most two bins with data-dependent ends, so its bound is $2\Upsilon$.
* For $X<1$ the last inequality of the display does not follow from the middle expression, because $X^{2/3}(V/\psi)^{1/3}$ can exceed $X$. It follows directly from $m_S\le nP_n(S)$. State it separately.
* $f$ should be the right-continuous version throughout, or $\varphi_S$ an essential supremum. Otherwise "$V\le\varphi/2$ implies $f\ge\varphi/2$" can fail through the value at an endpoint, since $V_S$ only sees the interior.

**6. Grids in Theorem 2. Severity: minor.**
Here $P(S)=1$, so the interval must be split before comparison with the Poisson model, but the loss bound is for the whole of $S$. Splitting $S$ and applying Lemma 3 to each half is not available, since a bin may cross the median.
*Repair:* keep one comparator and one $D_S$ on $S$. Add the median of $f$ to the division into high and low intervals (in the case $V\le\varphi/2$, to the single interval). This costs one more interval and one more bin.
The noise of a comparator bin is bounded on each half of $I^+$ separately.

**7. Theorem 5, step 1. Severity: minor.**
Bound (4) is for $b-a\ge s_1$. In the short case use the count $O_P(n^{7/16})$ directly.

**8. Theorem 5, coverage sentence. Severity: minor.**
"All densities of the corollary ..., except the uniform" should read "with $I(f)>0$". Step densities satisfy the corollary, (H1) and (H2), but not (H3). So do strictly increasing densities with purely singular derivative.
For the densities *named* in the corollary the sentence is right.

## What I verified

**Identities.** I rederived (1) and (2) for general $f$, including the sign conventions and $D=ab(\mu_b-\mu_a)/w$. The replacement argument is exact also if $f\notin L^2$, provided $f$ is bounded on $[a,b]$.

**Lemma 1.**

* Rescaling by $b$ and $\sqrt b$ gives jump size $b^{-1/2}\le1$ and tube radius exactly one jump, the smallest that the tube lemma allows. So blocks of length at least one are admissible, down to $Y=1$.
* The charge holds for any absolutely continuous $u$ with $y+u$ nondecreasing on the segments, with no bound on $|u(0)|$. A knot placed at an observation gives a segment of length zero and is charged to its jump.
* Leaves at depth $j\ge1$ number at most $\min(2^j,2E)$, also for small $E$. The Hölder sum gives $C\sqrt{1+E}$ in both regimes.
* $\Xi$ is a function of the path only. The bound on $\mathbb E\sup_j\xi_j^4$ uses independence under the Poisson model and eighth moments of $K_B$, which the tube lemma supplies. The passage to the iid sample costs a constant,
  since the interval has probability at most $1/2$.

**Lemma 2.** Greedy cutting gives at most $M+1$ intervals even with jumps at the cuts. A group is one interval of small variation plus at most two parts shorter than $s_0$. In the restricted partition the open end zones have length $s_0$ and so hold at most one knot each. The constants 3 and 5 hold.

**Lemma 3.**

* *Random knots.* The two bins sticking out of $S$ are the only ones not covered. The replacement uses only the masses at $a$ and $b$, so nothing outside $S$ enters. The comparator depends on $a,b$ only through its two end bins, and these are longer than $s_1$.
  The bound $\mathbb E\Upsilon\le C\psi X^{3/16}$ is right: $O(X^{3/4})$ windows, each with fourth moment $C\psi^4$, using $n\psi s_1=X^{1/4}/4\ge1/4$.
* *Exponents.* $7/16$ and $19/32$ are both below $3/5$.
* *Zeros of $f$.* The energy on the low set $f<4\theta$ is never used. That set holds at most $4X^{2/3}$ observations on average. On a high interval $\inf f\ge\theta>0$, so the change of time is legitimate.
* *The cancellation (5).* $Y_i\le n|I_i|\sup f$, $E_i\le nL_i/\inf f$ and $\sup f\le4\inf f$ give $Y_iE_i\le4n|I_i|\,nL_i$. This is correct, and it is the step that makes the constant independent of $\inf f$.
* *Tiny intervals.* For $Y_i<1$ take $\Xi_i=nP_n(I_i)/\sqrt{Y_i}$, whose second moment is at most a constant.
* *Attainment.* The proof bounds the supremum over all fits within $\tau$, so no minimizer is needed.

**Theorem 3.** Hölder with exponents 3 and 3/2 gives $I_S\le w_S^{2/3}$. Pieces with $V>\varphi/2$ contribute $O(r^{-1/3})$. On the others $(2fg_r)^{1/3}$ is bounded in $L^3$, hence uniformly integrable, and $g_r\to|f'|$ a.e. by
differentiation of $|Df|$. Jumps and singular parts disappear for this reason. The constant stays absolute, $2^{1/3}$ times that of Lemma 3. The order of limits ($n$, then $r$, then $\varepsilon$) is right.

**Corollary.** On either side of $z_i$, and for $f$ increasing or decreasing towards it, $w_S\le2\Pr(\text{neighbour})$ holds. Only the shells need bounded $f$, so Beta and Gamma with small shape are covered, including shape at most $1/2$ where $f\notin L^2$ (given issue 3).
All named densities satisfy the hypotheses. The shell orders $n^{1/a}$, $n^{2/3}\log n$, $n^{2/3}$ follow from Theorem 2.

**Theorem 5.**

* Lemma 2 of the Borel proof holds on the $y$-interval of $J$ with $u$ kept constant outside $[a,b]$. The tube input (I1) holds for every continuous $F$ and every such curve.
* The blocks, levels, first returns and the union bound do not see $f$. Blocks that contain $a$ or $b$ are discarded at the cost of polylogarithmically many ranks. In all other blocks the bin covering a window lies in $J$, so $D\ne0$ by strict monotonicity.
* *Near-minimizers.* For a fixed sample there are finitely many pairs $(I,\theta)$ and windows. If forced contact failed along $\tau\downarrow0$ in one window, the knots of the covering bin converge in $J$, with constant counts and a contact strictly inside.
  The margins $\delta$ are closed conditions and persist. A split on the side given by the sign of $D$ then gains a fixed amount, a contradiction. So one threshold $\tau_0$, depending on the sample, works for all windows.
* The errors are $o(n^{2/3})$ uniformly in $k$, using the upper bound of Lemma 3 for $m^J$. The final division needs only $m^-\ge cn^{2/3}$. $J$ is fixed before $n\to\infty$, and $\varepsilon\to0$ last.

## Numerical checks

Independent scripts, one thread. The step densities in the first two rows had up to 40 pieces, with clustered knots.

| Check | Result |
|---|---|
| Identity (1), 6000 random step densities and samples | relative error below $10^{-15}$ |
| Lemma 2, 6000 densities, and 8 random $[a,b]$ each | largest ratios 0.93 and 0.86, against 3 and 5. Shortest interval equals $s_0$. |

Fits by dynamic programming over observations (both counts), points in the gaps, and repeated insertion of contact points. This is a heuristic, not a certified optimum. Entries are $m/n^{2/3}$, with the largest standard error in the row.
$\hat\kappa=m/(n^{2/3}I(f))$, and $D_1/m$ has limit $0.368$.

| Density | $n=100$ | 300 | 1000 | 3000 | Largest SE | $\hat\kappa$ at 1000 | $D_1/m$ at 1000 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $1/2+x$ | 0.84 | 0.78 | 0.73 | 0.66 | 0.05 | 0.73 | 0.351 |
| $2x$ (zero) | 1.05 | 0.91 | 0.93 | 0.87 | 0.04 | 0.78 | 0.358 |
| $5x^4$ (zero of high order) | 1.19 | 1.13 | 1.07 | 0.90 | 0.05 | 0.77 | 0.362 |
| Beta(0.3, 1), not in $L^2$ | 1.59 | 1.55 | 1.47 | 1.55 | 0.05 | 0.74 | 0.369 |
| Exponential | 1.26 | 1.19 | 1.17 | 1.13 | 0.05 | 0.78 | 0.367 |
| Half constant, half linear | 0.85 | 0.80 | 0.72 | 0.63 | 0.05 | 0.81 | 0.355 |
| One plus Cantor, normalized | 0.57 | 0.44 | 0.34 | 0.22 | 0.02 | none | 0.213 |

* Zeros and poles cause no excess count. Mean counts on dyadic shells of Beta(0.3, 1) stay below $1.5\min(X,X^{2/3})$ over all shells with $X>0.2$.
* The Cantor density falls clearly below order $n^{2/3}$, as Theorem 3 says. Its Borel shares do not match, in line with (H3).
* Limits of the check: at $n=3000$ the solver still leaves contacts strictly inside bins (about 1 to 2 for the linear, $2x$, $5x^4$ and exponential densities, 35 for the half constant one, 65 for Cantor), so counts there are somewhat low. The $n=3000$ column has only 10 samples.

## What I took on trust

* The tube lemma with all moments, and its version for fixed $n$. I read the statements and the audit, and did not check the Lean files.
* The refereed Borel proof for the linear density. I checked which steps transfer, and did not redo the renewal argument in full.
* **Theorem 1**, in particular part (b). It enters Theorem 5 (step 4), the two-sided statement in Theorem 3 and the order $n^{2/3}$ in the corollary. If 1(b) failed but 1(a) held, these would still stand for densities with a $C^1$ piece on which $f>0$ and $f'\ne0$, which covers every named density except the uniform. In that case Theorem 5 and the lower order would hold, but the lower constant $c_*I(f)$ would need all of $I(f)$ to come from such pieces.
* Proposition 4, which I used in issue 1.

## Summary

Lemmas 1 to 3 and Theorem 2 are correct for every density, with absolute constants and without $\inf f>0$. The key step (5) is sound. Theorem 3 and the corollary are correct as upper bounds. Two statements need repair: the $o_P(n^{2/3})$ claim for $f'=0$ a.e. must
keep the hypothesis $\sum w^{2/3}<\infty$, and step 3 of Theorem 5 must treat poles through the partition of (H2). Everything else is minor. Theorem 5 and all lower bounds remain conditional on Theorem 1.

## Second pass

Reread of the repaired sections 5, 6 and 8, version of Dec 22, 10:01. I rederived the new arguments. Section 9 was not refereed, but I checked that (6) delivers what its proof takes from it.

| Item | Verdict |
|---|---|
| Lemma 3, repairs and explicit tolerance $\tau\le\psi_S/n$ | Correct |
| Lemma 3, $L^2$ version for $X\ge2$ | Correct |
| Grids with the median cut | Correct |
| Equation (6), local form for every interval $R$ | **Correct**, after one convention on endpoints (below) |
| $m^+=o_P(n^{2/3})$ for $f'=0$ a.e., hypothesis restored | Correct, and so is the remark that it cannot be dropped |
| Condition (M) in Theorems 3 and 5 | Correct, given Theorem 1(b) |
| Theorem 5, step 3 through (6) | **Correct**. Better than my repair. |
| Finiteness of $L_*$ | Correct |

All eight issues of the first pass are resolved.

**New issue, minor: endpoints of $S$.** $V_S$ sees only the interior, but $\varphi_S=\sup_Sf$ includes the endpoints. If $S$ contains its right endpoint and $f$ jumps up there, "$V\le\varphi/2$ implies $f\ge\varphi/2$ on $S$" fails.
Right-continuity cures the left endpoint only. The sets $S_k\cap R$ in (6), with $R$ arbitrary, make this case occur.
*Repair:* one sentence in the setting. All intervals $S$, $S_k$, $R$ may be taken of the form $[l,r)$, since endpoints carry no observations almost surely.

**$L^2$ version.** With $\mu=n\psi|I|\ge1/4$ the fourth moment of the centred count is at most $C\mu^2$, so each full interval costs at most $C\psi$ in $L^2$, and Minkowski gives $(M+1)C\psi$.
$\Upsilon$ and the short case were already bounded in $L^4$. The products need only $\mathbb E\,\Xi^4$ and $\mathbb ED_S^2$. The first sum on the high intervals follows from Minkowski.
The low part and the parts with $Y_i<1$ are binomial counts of mean at most $CX^{2/3}$. If a median cut leaves a half with $Y<1$, its count has mean below one and Lemma 1 is not needed there.

**Equation (6).**

* Length, supremum and variation are monotone, so $w_{S_k\cap R}\le w_{S_k}$. A finite $w$ makes $f$ bounded and of bounded variation there. Hence no separate treatment of poles or of unbounded $R$ is needed: they sit in the discarded tail of $\sum_kw_{S_k}^{2/3}$, which is bounded by $\varepsilon n^{2/3}$ **uniformly in $n$**.
* For a fixed sample $m_R=\sum_km_{S_k\cap R}$ is a finite sum, so the suprema and the limits in $\tau$ add up.
* For fixed $r$ and finitely many $S_k$ the terms $X^{3/5}$ vanish after division by $n^{2/3}$. The limit $r\to\infty$ is the one checked in the first pass, now on $S_k\cap R$, and gives $\sum_kI_{S_k\cap R}\le I_R$.
* The constant is absolute, and $R$ enters only through $I_R$. (M) is not used. The count refers to near-minimizers on the whole line, as section 9 needs.
* *Use with the tolerance $\eta_nn^{-3}$.* After subdivision Lemma 3 is applied to subintervals $S'\subset S_k$. If $X_{S'}\ge2$ then $\psi_{S'}/n\ge2/(n^2|S'|)\ge2/(n^2|S_k|)$ and also $X_{S_k}\ge2$. So the condition $|S_k|\le Cn$ is enough. For $X_{S'}<2$ the count bound holds for every $H$.

**Condition (M).** The good points form an open set. On each of its components $f$ is strictly monotone, because local strict monotonicity has a constant direction on a connected set. The components carry all of $I(f)$, so finitely many compact intervals in them reach $I(f)-\varepsilon$.
Infinitely many turning points are therefore allowed. A bin can be counted for two different $J$ at most (number of $J$) minus one times.

**Step 3 of Theorem 5.** $I(f)<\infty$ by Theorem 3. The complement of finitely many $J$ is a finite union of intervals $R$ with $\sum I_R\le\varepsilon$, and (6) bounds its count by $C_*\varepsilon n^{2/3}+o(n^{2/3})$ in expectation. Poles, zeros, tails, turning points, constant and singular parts are all covered.
The $J$ are fixed before $n\to\infty$, and the lower bound in step 4 does not depend on $\varepsilon$. The short case in step 1 is now treated.

**Numerical check of (6)**, same heuristic solver, new samples (200, 100, 40 and 10 per size). Entries are $m_R/n^{2/3}$.

| Density and $R$ | $I_R(f)$ | $n=100$ | 300 | 1000 | 3000 |
|---|---:|---:|---:|---:|---:|
| Beta(0.3, 1), $R=[0,0.01)$, at the pole | 0.792 | 0.572 | 0.609 | 0.586 | 0.562 |
| Exponential, $R=[2,\infty)$ | 0.395 | 0.306 | 0.308 | 0.310 | 0.278 |
| Half constant, the constant half | 0 | 0.084 | 0.041 | 0.019 | 0.010 |

At $n=1000$ the first two ratios $m_R/(n^{2/3}I_R)$ are 0.74 and 0.78, the same as for whole densities.

**Still on trust:** the tube lemma, Theorem 1(b) and the refereed Borel proof.
