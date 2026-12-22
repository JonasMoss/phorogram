# Referee report B on limit-theorem.md

Scope: Theorem B (section 7), what it uses from sections 0 to 6, and section 8. Theorem A and Lemmas 1 to 7 are taken as given. I checked that they are applied as stated.

## Verdicts

| Result | Verdict |
|---|---|
| Lemma 8, part (a), both signs of $f'$ | Correct |
| Lemma 8, part (b), injection | Correct. One case is left unsaid (issue 2) |
| Theorem B, almost surely, in total variation | **Correct**, given Theorem A and Lemmas 1, 2, 4, 7. No fatal error, no gap |
| Tolerance $\eta_nn^{-3}$ for Theorem B | Correct |
| Consecutive bins | Correct. The stated reason is incomplete (issue 3) |
| Proposition 9 (section 8), $\delta^{1/13}$ with all moments | Correct |
| Replacing Q6 by Proposition 9 in Lemma 4(2) | Correct |

## Issues

All are minor. None changes a statement.

| | Location | Problem | Repair |
|---|---|---|---|
| 1 | Section 7, Conclusion: "(3.3) and (7.1), which hold with summable failure" | (3.3) is a deterministic inequality. The two probabilistic inputs are (6.1) and (7.1). | "from its (3.3), and from (6.1) and (7.1), which hold with summable failure". |
| 2 | Lemma 8(b), last sentence | "Windows of different counts are disjoint" does not cover the same count $c$ failing in two blocks $J\ne J'$ with different levels. | Add: $B$ is strictly increasing on $\mathcal B$, so $B=c$ has one solution $y^*$, and $y^*$ lies in only one block. |
| 3 | Consecutive bins | "Needs only (3.3) for patterns" omits (7.1) for patterns. That needs Hoeffding within residue classes modulo $q$, as in borel-law.md, 8.2. Bins not counted in $m^V$ also destroy patterns. | Name both. Each such bin or junction touches at most $q$ patterns, so the cost is $q\,(m_{\mathbb R\setminus V}+C_h)$ and the same limits apply. |
| 4 | Displayed bound for $D^V_k-p_km^V$ | Under the root, $\sum_Jh_J\le m^V+C_h+j_n(2+\Delta_n)+S_E$. The term $C_h$ is missing. | Harmless, absorbed by $C$ once $j_n\ge C_h$. |
| 5 | Lemma 4(2), proof | $K_J=B_{\varepsilon_J}(D_J)$ covers energy at most one. Lemma 3 wants a bound for **all** $u$ on the last generation. | Add $N(J)$ there, as in part 1. $\vartheta_j$ for fixed $j$ is not affected. |
| 6 | Section 0, tolerance condition | "$\lvert S_k\rvert\le Cn$ whenever $nw_k\ge1$", for all $n$, is the same as $\sup_k\lvert S_k\rvert w_k<\infty$ (take $n=\lceil1/w_k\rceil$. Only finitely many $w_k\ge1$). | State it in that form. It holds for Cauchy tails and fails for the dyadic pieces of $x^{-1-\alpha}$, $\alpha<1$. |

*Simplification for (b).* In every occupied bin of an ordinary histogram,
$$
\#\{\text{jumps with }-1<X_-\le0<X\}=1+\#\{\text{interior contacts}\},
$$
because $X$ decreases strictly between jumps, starts at zero and ends at zero from above. So $S=m+\#\{\text{interior contacts}\}$ (up to observations at which $X=0$). Lemma 8(b) follows at once, and the inequality $m\le S$ too.

## Theorem B, step by step

**Which steps of borel-law.md see $f$.** I opened each cited equation.

| Cited | What it uses there | Valid under (T)? |
|---|---|---|
| (I4) conditioning, maximal inequality | $F$ continuous | Yes. All failure probabilities are $n^{-A}$ with $A$ free, so summable after the factor $C\sqrt n$ |
| $B(y_c)=c$, (3.2) | Knots, count $N(y-)$ | Yes, between the first and last knot in the component |
| (3.1) energy $O(T)$ | $f\ge1/2$, regular comparator | Replaced by Lemma 2 of the note. Local to $V_0$, where $f\ge f_0/2$. A jump of $f$ is absorbed by the comparator with bins of length $\ge s_0$. Every component of $V_{h_1}$ meets $G$, so $b_i-a_i\ge h_1\ge2s_0$ and the short-bin case does not occur |
| Lemma 1, forced contact | $\bar f_2>\bar f_1$, exact minimizer | Replaced by Lemma 8(a) and (b) |
| Lemma 2, tube time | (I1) and the energy bound | Replaced by Lemma 4(3). Homogeneous in $r$, so one event serves all $r\ge1$ |
| (5.1), (5.2) | Poisson path, Cauchy–Schwarz | Yes, on blocks of $nF(V)$ |
| Lemma 3 apart from contact | $5\delta<1$, $6\delta<1$, $B$ nondecreasing | Yes. A short last block only affects the two dropped counts |
| (6.1), (7.1) | At most $n^4$ pairs $(J,\theta)$, law of $N$ on $[0,\infty)$ | Yes. $\lvert\theta\rvert\le n+1$ still holds |
| (7.2) | $m\ge cT^2$ | Replaced by Theorem A |
| (7.3) | Two probability vectors | Yes |

Monotonicity, a bounded interval and the slope of $f$ enter only through (3.1), contact and $m\ge cT^2$. All three are replaced.

**Lemma 8(a).** Rederived. $\mathcal B$ covers $V_c$ and lies between two knots of $V_i$, because an active block is not an end block. So $f_0/2\le f\le2/f_0$ on $\mathcal B$.
$B$ rises by $5\delta$ to $7\delta$ over $y$-length $6\delta$, so $c_G\le H_0\le C_G$. The end counts are integers $\le c-1$ and $\ge c+1$, so the contact is $1/(nH_0)$ or more from both ends. The contact is at $y$-distance at least $c\delta$ from the ends of $V_c$, and the move is $O_G(1/n)$ in $y$, so no observation is passed.
With $|z|=\kappa'n^{-2}$ and $a'b'\ge1/(4n^2H_0^2)$ the gain is
$$
2|z|\,|\bar f_2-\bar f_1|-\frac{z^2w}{a'b'}\ge|z|w\Bigl(\frac{g_0}2-4\kappa'H_0^2\Bigr).
$$
The sign of $z$ is free: right of the contact $z>0$, left of it $z<0$. So $f'(x)<0$ needs no separate argument. (6.1) holds with $w\le3h_1$, by $2e(3h_1)\le g_0/50$. Its input is one point of $G$ in the bin. The contact may lie outside $G$.

**Lemma 8(b).** After the contact $X<0$. Before the next contact, or before the right end, $X>0$. The first jump to a positive value has $-1<X_-\le0<X$. It lies in $\mathcal B\subset V_i\setminus G$, so it is counted by $S_E$ (with $\bar u=u$, as $\mathcal B\subset[a_i,b_i]$).
The intervals between successive contacts of one bin are disjoint, and so are bins. With issue 2 the map is injective.

**Exceptional jumps.** $S_E\le C_G\,\Omega(\delta_h/P(G))\,T^2$ for large $n$, at fixed $h$. $E=V_h\setminus G$ is deterministic, which Q6 needs. $\Omega\to0$ as $h\to0$, while $C_G$ and $\Lambda_G$ stay fixed. The order $n\to\infty$, $h\to0$, $G\uparrow$ is respected.

**Orders after division by $T^2$**, with $b=\lceil(\log n)^8\rceil$, $\delta=1/b$: bad blocks $T^{-1}(\log n)^{32}$, end blocks $C_hbT^{-2}$, level replacement $(\log n)^{-7/2}\Delta_n=O((\log n)^{-5/2})$, renewal $(\log n)^{-5/4}$. Correct.

**Selection after seeing the sample.** The fit only chooses among deterministic objects: cells, blocks, levels $\theta\in\delta\mathbb Z$, prefixes $q\le b+2$, sizes $k\le n$. The thresholds in $n$ depend on $G,h$ and the path, not on $H$. Countably many $G,h$ occur. So the almost sure statement holds uniformly over the fits.

**Other bins.** A bin with first observation in $V_i$ and an end outside covers an end point of $V_i$, so there are at most $C_h$. The rest is $m_{\mathbb R\setminus V}$, and Lemma 7 applies to the finite union of intervals $\mathbb R\setminus V$.

**Tolerance.** Three places limit it: $n\tau\to0$ (Lemmas 1 to 4), $\tau<c_Gn^{-3}$ (Lemma 8a and the lower half of Theorem A), and $\tau\le\lambda_J/(n^2|J|)$ in (1.1), where $\lambda_J>4$ and $|J|\le Cn$. $\eta_nn^{-3}$ meets all three.

*Remark, not needed.* Theorem B does not use $\kappa$. From Theorem A it needs only $m=O(n^{2/3})$ and $\liminf m/n^{2/3}>0$.

## Section 8, step by step

Rederived in full.

* **Identity.** $\partial_rG_r=\varepsilon^{-2}[G_r(\cdot+\varepsilon)-G_r-\varepsilon G_r']$ gives the equation for $\psi$. A jump changes $\psi(t,X)$ by $\varepsilon g_1(t,X_-)$. With $\varepsilon\,dN=dZ+\varepsilon^{-1}dt$ the drift terms cancel. Left limits are in the right places. $q$ continuous and $k\in C^2$ make $\psi$ a classical solution.
  $6B_4(\pm1)=1$, so $k_0\ge\mathbf 1_{[-1,1]}$. (8.1) follows.
* **Bounds (8.2).** Both Poisson difference formulas are exact, also at $m=0,1$. The factor $|x|+\varepsilon$ in $G_r'$ is right and needed. The shift by $\varepsilon$ in $g_1$ and the term $q\,k_0$ are harmless since $\delta\ge\varepsilon^2$.
* **Chain.** On shell $\varrho=2^ic_j$ the increment is at most $C2^{-i}a_j/c_j$, also for small $i$, where $|g|\le C$ is used. Cell counts, list entropy and both regimes of the displayed check are right. The starting sum at $a_{j_0}\asymp\sqrt\delta$ gives
  $(2^{-5i/2}\delta^{1/4}+2^{-3i}\delta^{1/6})^{1/2}$, so $\delta^{1/12}$ up to logarithms. This is the worst exponent, and $1/13$ absorbs the logarithms. For $a_j<\varepsilon$ the $O(\log1/\varepsilon)$ terms $\varepsilon^{1/2}$ are fine since $\varepsilon\le\sqrt\delta$.
* **Moments.** $R$ is a polynomial in tube, range and oscillation variables. The random bounds are handled by integer levels in the union bound, as in the draft. Monotone convergence in $q\uparrow\mathbf 1_O$ and Fatou give $\mathbb ER_D^p\le C_p$ uniformly in $D,\varepsilon,\delta$.
* **Use in Lemma 4(2).** $n_j^{-1}\sum_J\max(|D_J|,\varepsilon_J^2)^{8/13}\le C(\delta+\varepsilon_J^2)^{8/13}$ by concavity, so $\vartheta_j\le C\delta^{1/13}$ at each fixed depth.

## Numerical checks

One thread, scratch programs.

**Theorem B.** Density on $[0,1]$: $\frac12+x$ on $[0,0.4)$, a jump, constant $1.5$ on $[0.4,0.55)$, a jump, then $1.1+\mathrm{Cantor}(s)-s$ with $s=(x-0.55)/0.45$. On the last piece $f'=-1/0.45$ almost everywhere, while $f$ rises by a singular part. Solver adapted from sim/countlaw/countlaw.cpp with exact integrals. It is a heuristic and may stop in a local minimum.

| Share of bins with | 1 | 2 | 3 | 4 | 5 | more than 10 | (1,1) neighbours |
|---|---:|---:|---:|---:|---:|---:|---:|
| Limit | 0.368 | 0.135 | 0.075 | 0.049 | 0.035 | 0.246 | 0.135 |
| $n=10^3$, 40 fits, 72 bins | 0.347 | 0.138 | 0.076 | 0.063 | 0.032 | 0.243 | 0.130 |
| $n=10^4$, 20 fits, 331 bins | 0.342 | 0.129 | 0.074 | 0.052 | 0.040 | 0.264 | 0.123 |
| $n=10^5$, 3 fits, 1390 bins | 0.365 | 0.134 | 0.066 | 0.040 | 0.032 | 0.269 | 0.136 |
| Singular piece only, $n=10^5$, 672 bins | 0.364 | 0.136 | 0.065 | 0.039 | 0.038 | 0.271 | 0.132 |

The deviations are like those of the linear density in sim/countlaw/countlaw_summary.csv (0.347 and 0.274 for the first and sixth column at $n=10^4$). The table does not test the rate.
Interior contacts occurred only in bins that lie in or touch the flat piece (421, 706 and 51 in total). None occurred on the sloped or the singular piece. Tube jumps minus bins equalled the contacts in all but two bins (rounding at a knot on an observation), as in the identity above.

**Section 8.** Independent program, $\varepsilon$ from 0.2 to 0.025, $\delta$ from 0.16 to 0.01. The scaled suprema stay below 4.7 ($\psi$), 5.7 ($\psi_x$), 5.6 ($g_1$), 9.8 ($g_{1,x}$) and level off. On two paths that enter the tube the identity holds within $6\cdot10^{-4}$. Two others missed the tube and agree trivially.
The bound $\delta^{1/13}$ itself was not simulated.

## Verified and taken on trust

* **Verified by hand:** Lemma 8, the conclusion of Theorem B, the tolerance, the pattern extension, (6.1) as used, every borel-law.md equation cited in section 7, all of section 8, and that Lemmas 1, 2, 4 and 7 and Theorem A are applied within their statements. I also read the proofs of Lemmas 2 to 4 and found only issue 5.
* **On trust:** Theorem A, Lemma 7, Proposition 5, the envelope (1.1), the draft's tube lemma with all moments, and estimate (2) of compact-h1-counts.md (Proposition 9 now gives a second proof of the latter).
* **Lean** covers the linear density in probability only. It says nothing on Lemma 8 or on almost sure convergence.

## Second pass

Reread after the repairs: Lemma 8(b) and (c), the consecutive bins and the conclusion in section 7, the numerical note in section 8. I also read the choice of $\tau_n$ in section 6, as far as section 7 uses it.

| Item | Verdict |
|---|---|
| Lemma 8(b): $q$ interior contacts give at least $q+1$ tube jumps | **Correct.** Checked with an observation at the left end: there $X_-=0$, $X=1$, and this jump counts for the first interval. At a contact there is no observation, so the $q+1$ jumps are distinct. $X_->-1$ holds because $X=X_-+1>0$. |
| Lemma 8(c): $B=c$ has one solution | **Correct.** $B$ is nondecreasing between the first and last knot in $V_i$, and strictly increasing on the bin that contains $y^*$ in its interior. So a second failure of the same $c$, at any level, has the same $y^*$. The windows $V_c$ are open and lie in their blocks, and blocks overlap at most in end points. |
| (a), (b), (c) together: at most $S_E(\bar u)$ failures | **Correct.** Failures map injectively to contacts, a bin with $q$ of them has at least $q+1$ jumps, and all these bins lie in $E$. |
| Consecutive bins | **Correct, complete.** All four costs are right. Two bins that are neighbours across two components, with no uncounted bin between, are junctions and are in $q\,C_h$. End blocks cost $C_hb$, as in the conclusion. |
| Conclusion of Theorem B | **Correct.** Issues 1 and 4 are repaired. The one sequence $\tau_n$ is legitimate here: the third condition fixes the *sequence* of bin sizes, which determines $D_k/m$ and all pattern shares. $n^3\tau_n\to0$ is what (a) needs. |
| Numerical note, section 8 | The labels are now right: 9.7 belongs to $g_{1,x}$. **One digit is slightly low:** on a finer grid I get 9.79 at $\varepsilon=0.02$, $\delta=0.16$, one interval. $\psi$ gives 4.66, $\psi_x$ 5.68, and $g_1$, which the note omits, 5.63. *Repair:* write "9.8". Nothing depends on it. |

Issues 1 to 6 of the first pass are all repaired. The new form (0.1) of the tolerance condition and its equivalence are correct. No new issue apart from the digit.
