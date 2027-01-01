# Referee report A on `limit-theorem.md`

Scope: sections 0 to 6 of [limit-theorem.md](../notes/limit-theorem.md), that is Theorem A and the tolerance statement. Theorem B, Lemma 4(3) as an input to it, and sections 7 and 8 belong to another referee.
Notation as in that note. "Mean note" is [mean-constant.md](../notes/mean-constant.md), "compact note" is [compact-h1-counts.md](../notes/compact-h1-counts.md), "A1" is part A1 of [count-almost-sure.md](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/count-almost-sure.md).

## Verdict

**Theorem A is correct, given Q1 to Q8.** I found no fatal error and no gap. All issues are minor: words to add, no changed estimate.
I also failed to construct a density satisfying (T) that violates it.

| Part | Verdict |
|---|---|
| Section 1, use of the inputs | Correct. Each input states what is used, or its proof gives it (table below) |
| Section 2, good set, Lemma 1, Lemma 2 | Correct |
| Lemma 3, Lemma 4(1), 4(2) | Correct, two wordings (issues 1, 2) |
| Lemma 4(3) | Correct, read only briefly |
| Proposition 5, Corollary 6 | Correct, one wording (issue 3) |
| Lemma 7 | Correct, wordings (issues 4, 5) |
| Section 6, almost sure limit | Correct, one choice to spell out (issue 6) |
| Section 6, $L^p$ for every $p<\infty$ | Correct |
| Case $I(f)=0$ | Correct |
| Tolerance $\eta_nn^{-3}$ if $\lvert S_k\rvert\le Cn$ whenever $nw_k\ge1$ | Correct |

## Issues

| # | Where | Severity | Issue and repair |
|---|---|---|---|
| 1 | Lemma 4, second part of 1, and 2 | Minor | Lemma 3 asks for a bound for **all** $u$ on last-generation cells. $K_J=R(\dots)$ or $Q$, and $K_J=B_{\varepsilon_J}(D_J)\le Q$, cover only energy at most one. Repair: add $N(J)$ to $K_J$ on the last generation, as in the first part of 1. It has bounded moments since $T^2b\le2$, and it does not change $\vartheta_j$ at any fixed $j$ |
| 2 | Section 3, $n_j\asymp T2^j$ | Minor | The lower constant depends on $P(V)$. The remark "constants depend on $V$ through $\Lambda$ only" needs that the Hölder sum uses only $n_j\le CT2^j$ and at most $CT$ roots, which hold with absolute $C$ for large $n$. The lower bound on $n_j$ enters the failure probabilities only. Say so, since $h\to0$ in Corollary 6 rests on it |
| 3 | Proposition 5, step 4 | Minor | Put $x_0$ itself into the tuple that is represented with almost sure convergence. Otherwise (4.2) and the factor $f(x_0)$ have no meaning on the new space. $x_0$ lives in the compact set $G$, so tightness is free. $f(x_0^{(n)})$ need not converge to $f$ at the limit point, but it lies in $[f_0,1/f_0]$, so divide the optimality inequality by it |
| 4 | Lemma 7, fluctuation | Minor | $C_{p,\eta}n^{-p/6}$ is the Poisson probability. For the sample it is $C_{p,\eta}n^{1/2-p/6}$. Harmless, since $p$ is free. In (1.1) say that $\mathbb E$ and $\lVert\cdot\rVert_p$ are Poisson |
| 5 | Lemma 7, "for every interval $R$, almost surely" | Minor | The null set depends on $R$. Only countably many $R$ occur (components of $\mathbb R\setminus V_h$ for the chosen $G$ and $h$). Section 9 says so, the lemma does not |
| 6 | Section 6, "small enough for Lemma 7" | Minor | One sequence $\tau_n$ has to serve countably many lists $(R,k_0,r)$. For fixed $n$ each list needs only $\tau_n\le\min\lambda_J/(n^2\lvert J\rvert)$, a minimum over finitely many cells. Let $\tau_n$ satisfy this for the first $n$ lists. For the statement with $\tau\downarrow0$ also take $\tau_n$ so small that the set of values $m(H)$, $H\in\mathcal H_n(\tau_n)$, has stabilized |
| 7 | Q7, form (1.1) | Minor | A1 is written for $H^1$, $p=12$ and tolerance $n^{-3}$. Say where the general form comes from: bounded variation from compact note section 4, all $p>2$ by replacing 16 by any $r>p$ in A1 (the sums are $\sum_i2^{-i/2+i/r}$ and $\sum_j2^{-j/2+j/p}$), tolerance from the one-chord comparison, which needs $n\tau\le a_J$ |
| 8 | Section 2, (2.1) | Minor | $y$ should range over the open $S_k$ that contains $x$. Right-continuity, and so the rational supremum, is only arranged there. Irrelevant for small $h$ |

## The inputs, at the cited places

| Input | Used here | Found there |
|---|---|---|
| Q1 | All fixed moments, all curves, $\varepsilon\le1$ | Lemma 1 of the draft: "all fixed moments", every $e(u)\le1$, $u(0)$ free. Widths in $[\varepsilon,1]$, respected in Lemma 4 |
| Q2 | $m\le S$ with $[l,r)$ bins, and the split | $m\le S$ holds for every $f$. The split is stated there for $C^1$ densities. (6.1) replaces that hypothesis correctly |
| Q3 | Corollary 4 on cells with $\varepsilon_J\le a/\sqrt b\le1$ | Yes. $R$ is bounded in every $L^p$ uniformly in $\varepsilon$. $\varepsilon_J\le a/\sqrt b$ means $Ta\ge1$. Fourth moments occur only in Theorem 2 there, which is not used directly |
| Q4 | Two arbitrary ground states of one path agree | Yes. For almost every $W$, over all pairs $(K,u)$, with no measurability condition |
| Q5 | Existence, scaling, $\lvert\omega(r)-\kappa\rvert\le Cr^{1/14}$ | Yes. Sections 6 and 7 there, from $f_0=1/(\alpha+x)$. No circularity with the present theorem |
| Q6 | (2), uniform over Borel sets with $\lvert D\rvert\le\delta$, supremum outside the probability | Yes. The sets here are deterministic but change with $n$ and $J$, which is allowed |
| Q7 | (1.1) for bounded variation, all $p$ | Yes, combining two notes (issue 7) |
| Q8 | (2) for unbounded bins and $f\notin L^2$. Lemma 2 for bounded variation with jumps | Yes. Lemma 2 needs $b-a\ge2s_0$, true here since $b_i-a_i\ge h_1$ |

## What I rederived

### Section 2

* **Good set.** $I(f)<\infty$ by Hölder on each $S_k$, without (M). $\{f>0,f'\ne0\}$ inside the open $S_k$ is an increasing union of the level sets. Egorov for $\sup_{|y-x|\le h}$ and inner regularity give $G$. $I$ is a finite absolutely continuous measure, so $I_{\mathbb R\setminus G}$ is small, and $I_G>0$ forces $P(G)>0$.
  A compact $G$ meets finitely many $S_k$, also if the $S_k$ accumulate elsewhere.
* **$L_*$.** A bin costs less than zero only if $p>1/(2n)$, hence $h\ge h_0(f,n)$. So $L\ge-2/h_0$ also for $f\notin L^2$. (2) needs only $P(B')<\infty$. The bin around $K$ may reach over poles or be unbounded.
* **Lemma 1.** Constants: affine error at most $0.0142$, distance to constants $0.1021$, new bias at most $(0.0102+0.0142)^2$, in units $|g|h^{3/2}$ before squaring. The two parts of the bin outside $K'$ have length at least $h/4$. The exceptional event does not involve $\tau_n$.
* **Lemma 2.** With $M=\lceil T\rceil$ the bias is $O(n/T^2)=O(T)$ whatever the jumps. Every bin has $n|B|\ge c_GT$, so the noise terms have bounded moments of all orders. $p=9$ gives $n^{-3}$, and $n^{-5/2}$ after conditioning. The two data-dependent end bins are longer than $s_0$ and cost $O(\log n)$.
  Equal bins would cost $\asymp T^2$ at a jump, so this comparator is needed.

### Section 3

* **Lemma 3.** Selected cells at depth $j$ number at most $2\Lambda T$. $\sum_{\rm sel}K_J\le(\#)^{3/4}n_j^{1/4}(n_j^{-1}\sum K_J^8)^{1/8}$ gives $T^2 2^{-j/4}$. All depths $j=O(\log n)$ are controlled at once, and $\vartheta_j$ is a limit at fixed $j$. Dominated convergence in $j$ is legitimate. The order is $n$, then $\eta$. $h$ and $a$ come later.
* **Lemma 4(1).** Units: $S_J=T\sqrt b\,(\varepsilon_JS)$ and $T\int_J\rho_a(X)=T\sqrt b\int_0^1\rho_{a/\sqrt b}$. The sum $\sum_j2^{-j/4}(a2^{j/2})^{1/14}$ converges.
* **Lemma 4(2).** Cells of one depth have lengths within a factor two, so at most $2\sqrt\delta\,n_j$ of them have $|D_J|>\sqrt\delta$, by Markov, for every $V$. $\mathbb EB^8\le b^8+C\Pr(B>b)^{1/2}$ turns (2) into the eighth moment. At fixed depth $\varepsilon_J\to0$ uniformly in $J$. So $\Omega$ is universal.
* **Measurability of $B_\varepsilon(D)$.** The supremum depends only on finitely many jump times and heights. Each admissible pattern is a closed condition. So $K_J$ is a function of the increments in $J$, as Lemma 3 needs.
* **Corollary 6.** $S_G$ does not depend on $h$ or $a$. For fixed $a$, $\delta_h/a\to0$ and $\Omega(\delta_h/P(V_h))\le\Omega(\delta_h/P(G))\to0$. Then $a\to0$. The order is right, and $\Lambda_G$ is common to all $h$.

### Section 4

* **(4.1).** The unit pieces with $O(R)$ colours give failure $e^{-c\eta^2T}$. The limit law of the path does not depend on the place, hence the independence of $\gamma$. Only countably many tests occur, chosen before any fit.
* **Differentiability at one point.** (4.2) is (2.1) on a window of length $O(1/T)$. For a bin of $t$-length $\theta$ it gives bias $f(x_0)\gamma^2\theta^3/12+o(1)$ and noise $f(x_0)(\Delta W)^2/\theta+o(1)$, also if the bin does not contain $x_0$. Two points in the window need no derivative of their own.
* **Tightness.** The no-knot probability on $[R,2R]$ is $O_G(R^{-2})$ for **every** $R$. $\{K\cap[R,2R]=\emptyset\}$ is open for closed-set convergence, so the bound passes to the limit in the right direction. $K$ is unbounded on both sides.
* **Optimality.** It holds for every $x_0$, every $n$ and all pairs $p<q$ in $K$, by a deterministic comparison with excess $n\tau_n\to0$. No frequency argument is needed. Lower semicontinuity is used on $[p+\delta,q-\delta]$, then $\delta\to0$.
* **$K$ null.** The proof with $|W(t+s)-W(t)|\le Ms$ covers all absolutely continuous functions at once, so curves selected from the path are included.
* **Is almost sure uniqueness enough?** Yes. For a fixed sample path every subsequential limit has first components $(\gamma,W)$ with $W$ Brownian and independent of $\gamma$, whatever the fits are. The null set for $\gamma=1$ pulls back by Fubini. Conditional coupling with the Q5 state then fixes the law of $W(0)-u_\infty(0)$.
  Arbitrary sequences on one path give uniformity over $\mathcal H_n(\tau_n)$.
* **Constant.** $P(G)\mathbb E\rho_a(|\gamma|^{-1/3}X(0))=\int_G|\gamma|^{1/3}\omega(a|\gamma|^{1/3})f\,dx$ and $|\gamma|^{1/3}f=(f|f'|)^{1/3}$.

### Section 5

* **Mean.** $\sqrt{nw_k}\,n^{-2/3}=w_k^{2/3}(nw_k)^{-1/6}$ and $nw_k\,n^{-2/3}=w_k^{2/3}(nw_k)^{1/3}$. Both sums are dominated by $\sum w_k^{2/3}$ and tend to zero term by term.
* **Rest of the line.** Only finitely many $S_k$ have $nw_k\ge1$, so there are finitely many large cells. Everything else is one Poisson variable of mean at most $n$. Rosenthal gives $C_pn^{p/2}$. The threshold uses the Poisson mean, so no second centring occurs.
* **Refinement.** The $r$ parts sum to $\int(\bar f_rg_r)^{1/3}$ exactly. Jumps at division points are dropped and those inside belong to the singular part, whose density is zero almost everywhere. The constant stays absolute.
* **$L^p$.** $\mathbb E(m^+/n^{2/3})^p\le C+Cn^{p/3-q}$.

### Section 6

* **Upper bound.** Different bins get different witnesses, each in $V_h$. At most two bins per component are lost. Bins with one witness in $G$ and other crossings outside are counted once.
* **Lower bound.** For a bin with one point $x\in G$ and any cut, both averages differ from those of the affine function by at most $e(w)w$, so (6.1) holds with $0.48\,g_0w$ in place of $g_0w/4$. Then $|z|\in[\kappa_0,2\kappa_0]n^{-2}$ and $ab\ge\beta^2/(4C_0^2n^2)$ give a gain of at least
$$
|z|w\Bigl(\frac{g_0}2-\frac{8\kappa_0C_0^2}{\beta^2}\Bigr)\ge\frac{g_0\kappa_0\beta}{4C_0}\,n^{-3},\qquad\kappa_0=\frac{g_0\beta^2}{32C_0^2}.
$$
  The cut and the second crossing may lie outside $G$. Both signs of $f'$ work (last zero and right, first zero and left).
* **High bins.** $H_0\ge2f$ on $V_0$ gives $nwH_0\le4nL_{\rm bin}/H_0$, hence $O_G(T)$ observations.
* **Order of limits.** $n$, then $h$, $a$, $\beta$ for fixed $G$, then $G$. All $C_G$ are multiplied by something that vanishes for fixed $G$. $C_*$ in front of $I_{\mathbb R\setminus G}$ is absolute.
* **$I(f)=0$.** Lemma 7 with $R=\mathbb R$.
* **Tolerance.** A cell with $\lambda_J>4$ lies in an original $S_k$ with $nw_k>4$, so $\lambda_J/(n^2|J|)\ge4/(Cn^3)$. All other cells use the observation count, valid for every $H$. The condition does exclude the known bad case $\Pr(X>x)=x^{-\nu}$, $\nu<1/7$, where $|S_k|$ reaches $n^{1/\nu}$.

## Attempts to construct a counterexample

| Density | Why it fails to break the theorem |
|---|---|
| Jumps at all rationals | Differentiable almost everywhere, $G$ nowhere dense. Jumps enter Lemma 2 only through $V_S$, and (6.1) only through $e(h)$ |
| Slope one almost everywhere, compensated by dense downward jumps | At scale $n^{-1/3}$ around almost every point the jumps are $o(n^{-1/3})$. The limit is as claimed, only $n$ must be large |
| Slope on a fat Cantor set, constant in the gaps | Crossings in gaps gain nothing, so $S>m$ is possible there. They lie in $V_h\setminus G$ and are removed by Lemma 4(2) |
| Singular part, Cantor function | Contributes to $V$ at each fixed $r$, and not to the limit $r\to\infty$ |
| Plateaus with tiny slopes, infinitely many | Each fixed plateau is asymptotically as claimed. The tail of the list is controlled uniformly in $n$ by $\sum w_k^{2/3}$, which is exactly what fails in Proposition 4 of general-densities.md |
| Infinitely many poles or zeros | Each needs its own shells. If (T) holds, only finitely many shells are active at each $n$, the others hold $o(n^{2/3})$ observations |
| Very long $S_k$ | Harmless for $\tau\downarrow0$, since the admissible $\tau$ depends on $n$. For $\eta_nn^{-3}$ the extra condition is used, exactly once |
| A fit that uses one bin from $G$ to a bad region | Lemma 1 forbids it, at distance $h_1$, whatever $f$ is outside |

## Numerical check

Dynamic programming with 30 rounds of inserted knots (throwaway C++ program, one thread, near-minimizers that are **not** certified optimal). $m/(n^{2/3}I(f))$ with standard errors:

| Density on $[0,1]$ | $n=300$ | $1000$ | $3000$ |
|---|---:|---:|---:|
| $1/2+x$ | $0.776\pm.024$ | $0.765\pm.035$ | $0.841\pm.050$ |
| Constant slope, downward jumps at all dyadic points | $0.753\pm.020$ | $0.751\pm.040$ | $0.680\pm.051$ |
| Slope on a fat Cantor set only, constant gaps with a jump in each | $0.903\pm.023$ | $0.820\pm.026$ | $0.759\pm.059$ |

100, 30 and 8 samples. The program truncates the two irregular densities at 20 and 8 levels. Without truncation they satisfy neither (M) nor (S).
All ratios are of the same size, and there is no sign of a different constant. The rows at $n=3000$ differ by up to $2.3$ standard errors, so this is a plausibility check only. It does not test the limit.
With only six fixed knot positions per spacing the ratios fall to $0.28$ to $0.35$ at $n=3000$. This is the known effect of grids coarser than $n^{-2}$, not a contradiction.

## Verified and trusted

**Rederived.** Everything in sections 2 to 6 needed for Theorem A, all constants in Lemma 1 and (6.1), the general-$p$ form of A1, and the passage from (2) of the compact note to Lemma 4(2).

**Read at the cited place for statement and hypotheses only.** The tube lemma, Corollary 4, Theorem 3 and Lemma 5 of the mean note, sections 6 and 7 there, compact note section 2, Lemma 2 of general-densities.md.

**On trust.** The proofs of those inputs, as instructed.

**Beyond the claims.** The two consequences in section 10 are also right as far as I can see: the lower half needs no tail condition, and the upper half needs only $n\tau_n\to0$ and (1.1). For bounded support $c_f=4/|{\rm supp}|$ works in the latter.

## Suggested status

Theorem A with its $L^p$ and tolerance statements: refereed, after the wording changes above.

## Second pass

Recheck of the changed passages in sections 0 to 6 only. Lemma 8 and the rest of section 7 are not mine.

**Verdict: all repairs in my part are correct. No gap was introduced.** Two optional half-lines and one remark are below.

| Item | Verdict |
|---|---|
| One sequence of tolerances (section 6) | Correct, optional addition (a) |
| (0.1) and its equivalence with the old condition | Correct, optional addition (b) |
| $I(f)<\infty$ in one line | Correct |
| Origin of (1.1) | Correct |
| (2.1) with $y$ in the same $\operatorname{int}S_k$ | Correct |
| Bounds on $n_j$, constants free of $V$ | Correct |
| $N(J)$ on the last generation | Correct |
| Markov step in Lemma 4(2) | Correct |
| $x_0$ in the represented tuple | Correct |
| Poisson against sample probabilities, null set of Lemma 7 | Correct |
| Tolerance paragraph after Lemma 7 | Correct |

**One sequence $\tau_n$.** The family of $(G,h)$ depends on $f$ only, so the enumeration is deterministic. For given $n$ each list has finitely many cells with $\lambda_J>4$, so the second point is a finite minimum. List number $j$ is served for all $n\ge j$, which is enough for an upper limit.
At $\tau_n$ the envelope of Lemma 7 bounds $m_R(H)$ directly for all $H\in\mathcal H_n(\tau_n)$. So it does not matter that $m_R$ is not a function of the bin sizes.
The sequences of occupied bin sizes are compositions of $n$, a finite set. The attained sets are nonempty and shrink as $\tau\downarrow0$, so they are constant below some $\tau_0>0$ that depends on the sample. $m$ and all $D_k$ are functions of the sequence. So the suprema in Theorems A and B at $\tau_n$ are their limits.
$n^3\tau_n\le1/n$ covers every use of $n\tau_n\to0$ and of $o(n^{-3})$. The almost sure events do not involve $\tau_n$, so its dependence on the sample is harmless.

(a) Put $R=\mathbb R$ on the list of intervals too. It is used if $I(f)=0$, where no $(G,h)$ exists.

**(0.1).** Both directions hold: $|S_k|\le M/w_k\le Mn$, and $|S_k|w_k\le C(1/w_k+1)w_k=C(1+w_k)$ with $w_k$ bounded by summability. The examples are right: dyadic pieces of $x^{-1-\alpha}$ have $|S_k|w_k\asymp2^{k(1-\alpha)}$. For bounded support only pieces that meet the support have $w_k>0$, and their lengths are bounded.

(b) In the converse say $w_k>0$. For $w_k=0$ there is nothing to show.

*Remark (new, optional).* (0.1) is weaker than the dyadic example suggests, since the pieces may be chosen shorter. For tails $x^{-1-\alpha}$ take pieces of length $x^{(1+\alpha)/2}$ at $x$. Then $|S_k|w_k\asymp1$, and $[x,2x]$ contributes $x^{(1-\alpha)/2}\cdot x^{-(1+\alpha)/3}=x^{(1-5\alpha)/6}$ to $\sum w_k^{2/3}$.
So (T) and (0.1) hold together for every $\alpha>1/5$, and the tolerance $\eta_nn^{-3}$ is allowed there. The heuristic counterexample in general-densities.md starts at $\alpha<1/7$. The range between is not decided by this.

**$I(f)<\infty$.** $\int_S(f|f'|)^{1/3}\le(\sup_Sf)^{1/3}|S|^{2/3}(\int_S|f'|)^{1/3}\le w_S^{2/3}$, as $\int_S|f'|\le\operatorname{Var}_Sf$. Off $\bigcup S_k$ $f=0$ almost everywhere.

**Origin of (1.1).** For $r>p>2$ both geometric sums converge, and Hölder needs only a fixed higher moment of $B_U$. $\lambda_J/(n^2|J|)=P(J)/(n|J|)$ is the one-chord condition. Short spans: a maximum over $O(1+\lambda_J)$ unit cells costs $(1+\lambda_J)^{1/p}$.

**Sections 2 to 5.** If the $4h_1$-neighbourhood of $G$ lies in the union of the disjoint open $\operatorname{int}S_k$, the segment from $x$ to $y$ lies in one of them, so the restriction in (2.1) is void. $e$ is used only at $2h$, $3h_1$ and $4h_1$.
$n_j\le2T2^j$ follows from $b\ge2^{-j-1}$ and total length at most $T$. The lower bound also holds at the last depths, where only some components may still have cells, with $c_V$ from the shortest component.
The law of $(x_0,\gamma(x_0))$ is the same for all $n$, so $\gamma=\gamma(x_0)$ in the limit, although $\gamma$ is only measurable. $p\ge16$ gives sample failure at most $Cn^{-13/6}$, which is below $n^{-2}$ for large $n$. Under (0.1) the threshold $\eta_n\le4/C$ is the same for all lists.

**Status.** Theorem A, its $L^p$ form and the tolerance statement can be marked refereed, with the repairs reread.
