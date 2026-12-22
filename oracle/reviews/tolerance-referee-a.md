# Referee report A on `tolerance.md`: Theorems 1, 2 and 4

Sections 1 to 4 and 6. Theorem 3 (section 5) has its own referee. "Draft" is [count-growth.tex](../note/count-growth.tex), "mean note" is
[mean-constant.md](../notes/mean-constant.md). $T=n^{1/3}$, $\rho=\|g-f\|_2$.

## Verdict

| Result | Verdict |
|---|---|
| Lemma 1 (local moves) | **Correct** |
| Lemmas 2, 3 and (J) | **Correct**, a few steps to write out (issues 4, 5) |
| Theorem 1, all six entries | **Correct**, with probability tending to one and in expectation (issues 6, 7) |
| Theorem 2, limit, sharpness, upper half | **Correct** |
| Theorem 4(a) | **Correct** (issue 8) |
| Theorem 4(b) | **Correct if $g$ is absolutely continuous.** False as literally stated (issue 2) |
| Theorem 4(c) | **False for the largest count, correct for the smallest** (issue 1) |

Nothing fatal. Both errors in Theorem 4 are repaired by changing the statement, not the proof. The same two changes are needed in [theorems.md](../notes/theorems.md), section F.

## Issues

| # | Where | Severity |
|---|---|---|
| 1 | Theorem 4(c), ties | **gap**: the statement is false for $m^+$. Repair below |
| 2 | Theorem 4(b), jumps of $g$ | **gap**: a hypothesis is missing. Repair below |
| 3 | "No $L^2$ rate slower than $1/n$ suffices" | minor: true for $m^-$, but $1/n$ is not shown to suffice. See the addition below |
| 4 | Section 4, steps 1 and 2: the event | minor |
| 5 | Lemma 3(b): "step 4 of the draft gives" | minor |
| 6 | Theorem 1, "equal bins give the converse" | minor |
| 7 | (J) and $m^+$: conditioning, constants w.h.p. | minor |
| 8 | Theorem 4(a): random tolerance | minor |
| 9 | Theorem 4(b): mode of convergence | minor |

**1. Ties in 4(c).** The proof merges bins of equal height. For a step function $g$ this matters.
At any interior zero of $X$ a knot can be inserted **for free, for every $g$**, because the curve $A$ does not change. Take any minimizer $H_g$
and insert zeros until each bin holds at most one $\beta$-robust crossing. The result is again a minimizer, and each of these bins is occupied. So, for every $g\in L^2$,
$$
S(H_g)-E_1\ \le\ m^+(H_g),\qquad m(H_g)\le S(H_g).
$$
Moreover $\|H_g-f\|\le\|H_g-g\|+\rho\le\|H_f-g\|+\rho\le\sqrt{L_*}+2\rho$, so
$$
L_f(H_g)-L_*\le4\rho\sqrt{L_*}+4\rho^2=o_P(n^{-2/3})\quad\text{if }\rho=o_P(n^{-1/3}).
$$
Then (2) of the mean note gives $S(H_g)/n^{2/3}\to\kappa I(f)$, hence
$$
\boxed{\ \rho=o_P(n^{-1/3})\ \Longrightarrow\ m^+(H_g)/n^{2/3}\to\kappa I(f)\ \text{in probability, for every such }g.\ }
$$
This contradicts $m(H_g)=O_P(n^{1/3}+n^{1/6}\rho_n^{-1/2})$ for the largest count whenever $n^{-1}\ll\rho_n\ll n^{-1/3}$.

*Repair.* State (c) for the **smallest** count $m^-(H_g)$ among minimizers. The proof then holds as written. State (a) and (b) for all minimizers.
"The order $n^{2/3}$ can fail" is still right, since it fails for some minimizers. The simulation in section 8 should say which count is shown.

**2. Jumps in 4(b).** The proof integrates by parts, so $e=g-f$ must be absolutely continuous. $\operatorname{ess\,sup}|g'-f'|$ does not see jumps.

*Counterexample.* $g=f-J\mathbf 1_{x>1/2}+J/2$ with $0<J<\frac12$. Then $g'=f'$ almost everywhere. With $D=A-F$,
$$
\int(H-g)^2=\int(H-f)^2-2J\,D(\tfrac12)+\text{const}.
$$
A bin $[l,r)\ni\frac12$ of width $w$ in a fit close to $f$ gives $w^3/12-J(\frac12-l)(r-\frac12)$. The unique minimum over bins is at $l,r=\frac12\mp J$, with value $-J^3/3$. So for large $n$, $D$ is close to the parabola
of this bin, which is positive inside. Knots need $A=P_n[0,\cdot)$, so they stay near or outside its ends. The count tends to $\kappa\int_{|x-1/2|>J}f^{1/3}dx<\kappa I(f)$ in the scale $n^{2/3}$
(outside, the fit is asymptotically optimal for $f$, and the local argument of the mean note applies. I only sketched that last step).
Simulation at $n=500$, mean of six samples: $m=46,43,30,28,21$ for $J=0,0.1,0.2,0.3,0.4$.

*Repair.* Add "$g$ absolutely continuous" (then $g$ is Lipschitz with probability tending to one). A kernel pilot with a Lipschitz kernel qualifies. One with jumps, or with a cut-off at an interior point, does not.

**3. What the $L^2$ rate gives.** (c) shows that rates slower than $1/n$ fail for $m^-$. The sentence suggests that $1/n$ is the threshold, which is not shown. The split argument gives a sufficient rate that is not in the note.

> **Addition.** If $\|g-f\|_2=o_P(n^{-7/6})$, then $m^\pm(H_g)/n^{2/3}\to\kappa I(f)$ in probability, for every $g\in L^2$, also depending on the data.

*Proof.* By issue 1 only the lower half for $m^-$ is left. Insert zeros $p_2,p_4,\dots$ as in Theorem 2. Each piece $P=[p_{2i},p_{2i+2}]$ holds two robust crossings and a point $x$ with
$z=\min(\frac12ab,\beta/2n)$, $a,b\ge c\beta/n$. Since $H_g$ minimizes $L_g$, $2z\Delta_g\le z^2w/(ab)$. So $\Delta_g\le w/4$, while $\Delta_f=w/2$. Hence
$$
\frac w4\le|\Delta_e|\le\|e\|_{L^2(P)}\Bigl(\frac w{ab}\Bigr)^{1/2},\qquad \|e\|^2_{L^2(P)}\ge\frac{wab}{16}\ge c\beta^3n^{-3}.
$$
The pieces are disjoint, so there are at most $C\beta^{-3}n^3\rho^2=o(n^{2/3})$ of them. Let $n\to\infty$, then $\beta\to0$. $\square$

Between $n^{-7/6}$ and $1/n$ the question is open. *Heuristic:* pieces that matter cover a share of about $n^{-1/3}$ of $[0,1]$. A pilot depending on the data can put all its error there, which suggests $n^{-7/6}$.
A deterministic pilot cannot, which suggests $1/n$.

**4. The event for the windows.** Step 2 uses Lemma 2 on a block with $R\le B$, for all dyadic $a$ at once and for the pattern $\xi$. This is not part of "the draft's event with guards".
Add it: $R$ has bounded moments, so the block event keeps positive probability, and it depends on the block's increments only. Use $t\le1-w$, so that no window leaves the block. This costs time $a^2\ll a$.
For all $a$ at once, take $y+C\log(1/a)$ in the union bound, which $\ell_a$ absorbs.

**5. Lemma 3(b).** Step 4 of the draft states the bound at its last level, with a shifted indicator. The bound for $g_j$ at *every* level $j\ge j_0$ needs one line. Run the chain with
$\mathbf 1_{x>0}$ from $j_0$ to $j-1$ and take $g_j$ in the last step. This is allowed since $g_j=\mathbf 1_{x>0}$ off $[-6a_j,6a_j]$, and the error is at most the full sum. I checked that $D\le\varepsilon^2/(16a)$ lives on $[-5a,4a]$, that
$\varepsilon^2dN-dt=\varepsilon\,dZ$, and that $\varepsilon a^{1/6}\log^5(1/a)$ is small against $a$ for $C\varepsilon\le a\le a_0$. Passing from $v_j$ to $u$ changes $5a$ to $6a$, so rename $a$.

**6. Equal bins.** With $N=\lceil\tau^{-1/2}\rceil$ the noise has mean at most $2\tau^{-1/2}/n$, which is below $\tau/2$ only for $\tau\ge Cn^{-2/3}$. For $c_0n^{-2/3}\le\tau\le Cn^{-2/3}$ use that $m^-$ is monotone in $\tau$.
In expectation, the failure probability is at most $4n^{-1}\tau^{-3/2}$ (Markov), and there $m^-(\tau)\le m^-(n^{-2/3})\le Kn^{1/3}$. The product is $O(\tau^{-1/2})$. To avoid correlation with $K$ use Cauchy–Schwarz and a second-moment bound.
In the lower bound $N\le2m+1\le3m$ also covers $\tau$ near one.

**7. "Below a constant with probability tending to one".** Before conditioning this follows from Chebyshev's inequality over blocks. Conditioning on $N(T)=n$ may cost $\sqrt n$, so split $[0,T]$ into halves, each of which costs a constant.
For the count of zeros in the $m^+$ construction the same works: the variance is $O(n)$ and the mean $\asymp n\sqrt\tau\ge cn^{2/3}$.

**8. Theorem 4(a).** The tolerance is $C(L_*+\rho^2)$, which is random, so $m^+(\tau)\le K(n^{2/3}+n\sqrt\tau)$ is needed for all $\tau$ at once with one $K$. This holds. The leaf sums at root length $\beta$ are bounded by
$\sum_{b\le\beta}(b/\beta)^{1/4}A_b$, where $A_b^4$ is the average of $K_J^4$ over the at least $T/b$ candidates of length $b$. The variances sum geometrically over dyadic $b$, so $\sup_bA_b$ has the required moments. For $\rho>1$ use $m\le n$. One sentence would do.

**9. Theorem 4(b).** (2) of the mean note assumes $\mathbb E(L-L_*)=o(n^{-2/3})$. Here the excess is only $o_P(n^{-2/3})$. Replace $H_g$ by $H_f$ on the event where it exceeds a suitable $\delta_nn^{-2/3}$.

## Points checked

**Lemma 1.** (a) $\|f-\bar f\|^2-\|(H-\bar H)-(f-\bar f)\|^2\le\|f-\bar f\|^2$. (b) Splitting at $z=0$ leaves $A$ unchanged, so the sub-bins are independent problems and gains in disjoint windows add **exactly**. (c) $X+T^2ab/2$ is continuous between upward jumps, so
its passage from positive to negative goes through zero. Zeros found this way are never at observations. In an empty bin $X\equiv0$ and nothing is claimed there. A knot at an observation with either count has $|X_-|\le\varepsilon$, which (J) tolerates.

**Lemma 2.** The list integrand $I_t$ is known at time $t$, and $\xi_t$ is independent of it and known at $t+w$. So the lattice product is a supermartingale, by $1+p(e^\theta-1)\le\exp\{p(e^\theta-1)\}$. Jensen gives the average over $s$. The entropy $Ra^{-2/3}\ell_a$ is multiplied by $w$ only, so with $w=a^2$ the error is
$a^{4/3}\ell_a\ll a$. Selection after seeing the data is covered by the union over lists. The inclusions $\{|X|\le a\}\subset\{I=1\}\subset\{|X|\le3a\}$ hold.

**Lemma 3(a).** For $\varepsilon\le a$ the oscillation on length $2a^2$ has tail $Ce^{-c2^k}$ (the exponential, not the Gaussian, range). The sums converge. Radii above one contribute $a^{-q}e^{-c/a}$ to the $q$-th moment, summable over dyadic $a$.

**(J).** $\varepsilon\le a$ on a leaf is exactly $w\ge T^{-2}$. It holds for all histograms and all $w$ at once, so $w$ may depend on $K$ and on the fit.

**$m^-$, upper bound.** The cost of thinning is at most $\frac n{12}\sum(\text{span})^3\le CJ_ww^3$ for the **actual, data-dependent** knots, by Lemma 1(a) and (J). So $Tw^{5/2}$ is right.

**$m^-$, lower bound. Good blocks at the larger tolerance.** This was the main risk, since the draft proves forced knots for tolerance $cn^{-3}$. The note does not quote that conclusion. It counts failures. A bin over $j$ buffers has a cut with $a,b\ge cj/T$, so
the gain in $nL$ is at least $cj^3\ge cj$. Local excesses above $d^3$ add up over disjoint blocks. Both numbers are bounded by $C(d)c_0T$ on the sample event, for all fits at once. $c_0$ is chosen after $d$. The height bound of the draft is not needed, because the windows have fixed length.
In a window $|u-u_t|\le\eta a$, so $X\ge5a$ and $X\le-5a$ do alternate three times.

**$m^+$.** $T\sqrt\beta\cdot n\tau=n\sqrt\tau$, and $\beta\ge T^{-2}$ iff $\tau\le1$. In the construction $\mathbb EZ(\beta/2)_+\le\varepsilon\,\mathbb E\#\{\text{up-crossings}\}$ is the compensator formula. Between two up-crossings there is a downward zero. Near $\tau=1$ a block has $C'$ observations, so $C'$ must be large, as it is.
For $\tau\le Cn^{-2/3}$ use $m^+(\tau)\ge m^-(0+)$.

**Theorem 2.** The pairing gives $\lfloor k/2\rfloor$ pieces with two crossings each. $z$ passes $\min(\frac12ab,\beta/2n)$ continuously upwards, because $z$ jumps only down. The rest of the lower half is the mean note's, whose inputs hold for tolerance up to $n^{-1}$.
*Sharpness:* at least $\frac12(m-2J_w)$ disjoint pairs lie in single cells, which is more than claimed. The fraction lost is fixed for each $c$. Compared with borel-law.md 8.4: the mechanism is the same (merging pairs at cost $Cn^{-3}$), and the results agree. 8.4 has failure with probability at least $1/3$,
this note has probability tending to one, and it gives the order $n^{2/3}$ at $cn^{-7/3}$ for *every* $c$, where 8.4 needs small $c'$.
*Upper half:* part 2 of the mean note's Theorem 1 already gives it in $L^1$, with a near-maximal choice of the fit. The almost sure version is also right, and the remark of the other referee is quoted correctly.

**Theorem 4(b), given issue 2.** $|\Delta_e|\le\epsilon w/2$ for the essential supremum, since $\Delta_e=\int e'K$ with $K\ge0$, $\int K=w/2$. So the split survives. $\kappa$ is the same constant because $S$ depends on $H_g$ through its excess in $L_f$ only.
The bound $\int|X|dt\le C(nL_f+V)$ holds also for bins longer than one. For small fixed $\epsilon$, step 1 of section 4 applies with $c_0\asymp\epsilon$.

**Theorem 4(c), for $m^-$.** At most two knots per step after merging, and $w=T/k\ge T^{-2}$ iff $k\le n$. $n^{1/6}k^{1/2}=n^{2/3}(n\rho_n)^{-1/2}$.

## Numerical tests

Exact dynamic program for $L+\lambda m$, knots at both sides of observations and 10 to 12 points per gap, then up to six rounds of added candidates near zeros of $X$. One thread. $L_*$ is **not certified**: for $n=1000$ it was missed by up to $4n^{-7/3}$, so I do not use smaller excesses there.

*Smallest count,* $n=1000$: slope of $\log m$ against $\log\tau$.

| Sample | $\tau n^{7/3}$ from, to | $m$ from, to | Slope (theory $-0.2$) |
|---|---|---|--:|
| 1 | 24, 1049 | 16, 8 | $-0.18$ |
| 2 | 4.8, 2955 | 43, 11 | $-0.21$ |
| 3 | 4.9, 2632 | 38, 11 | $-0.20$ |

*Largest count,* $\tau n^{2/3}$ between $0.1$ and $8$: $m/(n\sqrt\tau)$ falls from $3.9$–$5.9$ to $2.3$–$3.2$ while $m$ rises to $0.65$–$0.68\,n$. This is crossover followed by saturation at $m\le n$. It neither supports nor contradicts the exponent. Larger $n$ would be needed.

*Issue 1.* Step pilots, $n=500$, mean of six samples. $m^+$ is $m^-$ plus the number of free zeros (for this one minimizer, so a lower bound). For $f$ itself $m=46.0$ and there were no free zeros.

| $k$ | 8 | 32 | 128 | 512 |
|---|--:|--:|--:|--:|
| $m^-(H_g)$ | 13.0 | 27.8 | 42.0 | 45.8 |
| $m^+(H_g)$ | 52.2 | 46.3 | 45.7 | 45.8 |

So the smallest count drops as (c) says and the largest does not.

## Verified and trusted

**Rederived:** Lemmas 1 to 3, (J), all entries of Theorem 1, Theorem 2, Theorem 4, the split identity for general $g$.
**Read for hypotheses only:** the draft's tube lemma (with its chain (3)), crossing event, good blocks and leaf sums, and the mean note's Theorem 1, Theorem 2 and (2). They are quoted correctly and used within their hypotheses, given issues 4, 5 and 9.
**Not checked:** section 5, the heuristic constant $c\,\mathcal J(f)^{6/5}$ in section 7, the simulations of section 8.
**New here and unrefereed:** the statement on $m^+(H_g)$ in issue 1, the counterexample in issue 2, the addition in issue 3.

## Suggested status

Theorems 1 and 2: refereed. Theorem 4: refereed once (b) says "absolutely continuous" and (c) says "smallest count".

---

# Second pass

Changes in sections 4 and 6 only (version of 22 December, 10:42). I rederived each new argument. Section 5 is with referee B.
No new computation in this pass.

**Everything in my part is now correct.** No gap is left. The step marked "unwritten" for the pilot with a jump can be closed in a few lines, given below.

| Item | Verdict |
|---|---|
| 4(a), random tolerance | **Correct** (remark 1) |
| 4(b), statement and mode of convergence | **Correct** |
| Pilot with a jump: one bin covers $\lvert x-\frac12\rvert<J$ | **Correct** |
| Pilot with a jump: value of the limit | **Correct**, with the two additions below |
| 4(c) | **Correct** |
| 4(d) and its extension to $\tau=o(n^{-7/3})$ | **Correct** (remark 2) |
| 4(e) | **Correct** |
| Section 4, expectation for $\tau\ge n^{-2/3}$ | **Correct** |
| Section 4, one $K$ for $m^+(\tau)$ at all $\tau$ | **Correct** |
| Section 4, extended block event | **Correct** |

## The pilot with a jump

**The wide bin.** $F''=1$, so the chord lies $\frac12(\frac12-l)(r-\frac12)$ above $F$ at $\frac12$. $\varphi\ge w^3/12-Jw^2/4$, with minimum $-J^3/3$ at $w=2J$ only. The comparison fit costs $O_P(n^{-2/3})$ outside the bin and $O_P(n^{-1/2})$ through $D(\frac12)$.
So $l,r$ converge for every minimizer, including those with extra free zeros.

**The end knots (minor, one sentence to add).** Forcing $l$ into $H_f$ by a plain split can be expensive. If the split leaves a sliver of width $a$ with one observation, $nL$ rises by about $1/(na)$, and $l$ depends on the data.
*Repair:* take knots $p'<l<s'$ of $H_f$ at $t$-distance at least $1$ from $l$ and at most $1+O_P((\log n)^{1/3})$, and use only the two bins $[p',l)$ and $[l,s')$ between them. By the exact cost formula they cost $nL\le C(h^3+(\Delta Z)^2/h)$ with $h\ge1$, a power of $\log n$. Same at $r$.
The bound $(\log n)^{1/3}$ for bins of $H_f$ is right: a midpoint split pays once $h^2\ge C\sqrt{h\log n}$.

**The localized (2) follows from what is written in the mean note.** Let $I\subset(0,1)$ be a fixed interval in the coordinate $v=F(x)$, and let $S_I$ count the jumps of $S$ with $t\in TI$.

1. *Width comparison.* The proof of Theorem 2 there bounds a sum over leaves of **absolute** errors. Restrict it to roots inside $TI$. The at most two boundary roots contribute $o(T^2)$. So
   $\limsup_n\mathbb E|S_I/T^2-\frac1T\int_{TI}\rho_a(X)dt|\le Ca^{1/14}$.
2. *Limit for fixed $a$.* $\frac1T\int_{TI}\rho_a(X)dt$ is the mean over $U$ of $\mathbf 1_I(U)\rho_a(X(UT))$. Proposition 6 gives **joint** convergence with $U$, and $\mathbf 1_I$ is almost surely continuous at $U$. So the proof of Corollary 7 applies, with one and with two places, and gives $\int_I\gamma^{1/3}\omega(a\gamma^{1/3})dv$.
3. Let $a\to0$: $S_I/T^2\to\kappa\int_{F^{-1}(I)}(f|f'|)^{1/3}dx$ in $L^1$.

Apply this to the completed fit, whose excess is $o_P(n^{-2/3})$, on $|x-\frac12|>J+\delta$. Bins of $H_g$ outside $[l,r)$ that start within $\delta$ of its ends number at most $C\delta^{1/4}T^2$ in the limit, by the last claim of Theorem 2 there. $[l,r)$ is one bin. Outside it no bin holds two robust crossings of moderate height,
since $e$ is constant there. Let $n\to\infty$, then $\beta\to0$, then $\delta\to0$. So
$$
m^\pm(H_g)/n^{2/3}\to\kappa\int_{|x-1/2|>J}f^{1/3}dx\quad\text{in probability}
$$
**is proved, given the mean note.** Its row in section 7 can say so once these lines are added.

## The other items

**4(c), 4(e).** As in my first report. (e) now speaks of the smallest count, and its last remark on the largest count agrees with (c).

**4(d).** Rederived again. $2z\Delta_g\le z^2w/(ab)$ and $z\le ab/2$ give $\Delta_g\le w/4$, so $\Delta_e\le-w/4$. The norm of $\mathbf 1_{[x,q)}/b-\mathbf 1_{[p,x)}/a$ is $(w/ab)^{1/2}$.
*Extension:* for $\Delta_g>\frac38w$ the gain is at least $z(\frac34w-\frac12w)=zw/4\ge c\beta^3n^{-3}$, gains in disjoint pieces add, and the free insertions do not change $L_g$. So there are at most $C\beta^{-3}n^3\tau=o(n^{2/3})$ such pieces. In the others $|\Delta_e|\ge w/8$, so $\|e\|^2_{L^2(P)}\ge wab/64$.

**Expectation for $\tau\ge n^{-2/3}$.** With $N\le Cn^{1/3}$ equal bins the noise is $n^{-1}$ times a sum of $N$ terms with bounded moments. By Minkowski's and Markov's inequalities it exceeds $\tau/2$ with probability at most $(C/(n\tau^{3/2}))^q$. For $q=2$, Cauchy–Schwarz gives $Cn^{1/3}/(n\tau^{3/2})\le C\tau^{-1/2}$ when $\tau\ge cn^{-2/3}$.

**One $K$.** At leaf length $b=\beta2^{-j}$ the contribution is at most
$$
C\,T\sqrt b\,(n\tau)^{3/4}(T/b)^{1/4}A_b=C\,n\sqrt\tau\,(b/\beta)^{1/4}A_b ,
$$
times a power of $1+L_*/\tau$, which has bounded moments for $\tau\ge n^{-2/3}$. $\operatorname{Var}(A_b^4)\le Cb/T$ sums over dyadic $b\le1$, so $\sup_bA_b$ is bounded in $L^8$. This covers random $\tau$ in 4(a).

**Block event.** $R$ in Lemmas 2 and 3 depends on the increments in the unit part of the block once $t\le1-w$. So the event stays local, and the frequency argument of the draft is unchanged. The constants are chosen in the order $B$, $d$, $c_0$, which is consistent.

## Remarks (wording only)

1. 4(a): the tolerance is $C(L_*+\rho^2)$, so $\tau\le1$ can fail already for $\rho$ below one. Write "for $\rho\ge c$ use $m\le n$".
2. 4(d): say that pieces are taken in bins of height at most $C_0$, the others being in $E_2$. For the extension add that $S(H)/n^{2/3}\to\kappa I(f)$ still holds, since
   $\|H-f\|\le\sqrt{L_*}+2\rho+\sqrt\tau$ gives an excess $o_P(n^{-2/3})$ in $L_f$. It would help to put the extension into the statement of Theorem 4.

## Status

Sections 1 to 4 and 6: **refereed, repairs reread and found correct.** Theorem 4(c), (d) and the limit for a pilot with a jump originate in my first report. The author rederived (c) and (d). The localization above is new and has been read by nobody else.
