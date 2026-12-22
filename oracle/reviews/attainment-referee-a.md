# Referee report A on `attainment.md`

Scope: [attainment.md](../notes/attainment.md), Theorem 1 and its proof, sections 2 to 7. Theorems 2, 3, 4, the grid sketch and section 10 were **not** refereed.
L = [limit-theorem.md](../notes/limit-theorem.md), B = [borel-law.md](../notes/borel-law.md), TOL = [tolerance.md](../notes/tolerance.md). I have not read the other report on this note.

## Verdict

**Theorem 1 is correct, given the quoted inputs, in all three parts and in both senses (almost surely, in probability).** I found no fatal error and no gap.
All seven issues are minor: wordings, one missing null-set or conditioning remark, no changed estimate.

| Claim | Verdict |
|---|---|
| (2.1), (2.2), (2.3) | Correct |
| Lemma 1 | Correct |
| Lemma 2, under (P) and under (P$'$) | Correct |
| Lemma 3, $\Lambda$ independent of $A$ | Correct (issue 4, a misprint-sized slip) |
| Lemma 4 | Correct |
| Lemma 5(1), (3): jumps of $u$ at root ends | Correct |
| Lemma 5(2) for deterministic $E_n$ | Correct, and it does not need Proposition 9 of L (issue 5) |
| Lemma 5(4), family chosen from the data | Correct |
| Proposition 6, Corollary 7 | Correct |
| Lemma 8(a), (b), claim (5.1) | Correct (issue 3) |
| Theorem 1(a): upper bound and $m^+$ | Correct |
| Theorem 1(b): $m^-$ under (D), kinds 1 to 3 | Correct (issue 1) |
| Theorem 1(c) | Correct |
| Remark: $g$ deterministic or independent, (P) implies (D) | Correct, one word needed for independent $g$ (issue 2) |
| Order of limits $n$, $h$, $A$ (with $a=A^{-1/4}$), $\beta$, $G$ | Correct |

## Issues

1. **Section 6, kind 3, definition of $B_n$. Minor.** $B_n$ is defined with $\sup\nu_n\ge g_0/16$. If the supremum is not attained, such an $x$ need not have a $y$ within $n^{-1/3}$ with $\nu_n(y)\ge g_0/16$, so "union of intervals of length at least $n^{-1/3}$" does not follow literally.
   *Repair:* use strict inequality. $\int_P\nu_n>g_0w/16$ gives a point $y\in P$ with $\nu_n(y)>g_0/16$. Then $B_n=\bigcup\{[y-n^{-1/3},y+n^{-1/3}]\cap[0,1]:\nu_n(y)>g_0/16\}$, and $P\subset B_n$.

2. **Section 1, "or independent of the sample". Minor.** Then $r_n=|g'-f'|$ is random, so (D) does not hold as written. One has to condition on $g$, and Lemma 5(2) then applies to the sets $E_n(g)$.
   For the almost sure version the whole sequence $(g_n)_n$ must be independent of the whole sequence $(X_i)_i$. Independence of $g_n$ and $X_1,\dots,X_n$ for each $n$ gives the version in probability only.
   *Repair:* say this in one sentence.

3. **Lemma 8(b), order of quantifiers. Minor.** The proof gives $m_{\bigcup\mathcal F}\le(\omega_G(\delta)+o(1))T^2$, with $o(1)$ from $\|e'\|_2$ or $n\|e\|_2^2/T$. So "for large $n$" depends on $\delta$ and on the path of $g$.
   Every use has fixed $\delta$, or lets $\delta\to0$ after $n\to\infty$. *Repair:* write "for every rational $\delta>0$, $\limsup_n\le\omega_G(\delta)$". The same reading applies to Lemma 5(4).

4. **Lemma 3, tolerance term. Minor.** One comparison on the union of all spans costs $n\tau_n$, not $Tn\tau_n$. If each span is compared separately, $Tn\tau_n=o(n^{-1})$ is right. Both are $o(1)$. Also the spans have length at least 4, not only 2 (at least 8 middle roots of length at least $\frac12$).

5. **Lemma 5(2) for $E_n$, source. Minor, strengthens the note.** Section 9 makes this step depend on Proposition 9 of L alone. It does not have to. For fixed rational $\delta$ one has $|E_n|\le\delta$ for large $n$. By Markov at most $C_G\sqrt\delta\,n_j$ cells of depth $j$ have $|D_J|>\sqrt\delta$, so the proof of Lemma 4(2) of L with input Q6
   (estimate (2) of [compact-h1-counts.md](../notes/compact-h1-counts.md), where the supremum over sets is outside the probability) gives $\vartheta_j^8\le C_G\sqrt\delta+\varpi(\sqrt\delta)$ for every $\delta$, hence $\vartheta_j=0$. So the use of (D) has two independent proofs, as in L.

6. **Null sets. Minor.** Lemma 5(2) for $E_n$ is almost sure for *one* sequence $(E_n)$. The sequences used are $\{\mathcal Mr_n>g_0/16\}$ and $G\cap\bigcup\mathcal K_1$. They depend on $G$ and on $(G,A)$, so there are countably many. This should be said, because the lemma would be false for sets chosen after the data.
   In the version in probability the lemmas hold for the full sequence almost surely and are then read along the subsequence. $r_n$ and $E_n$ do not change with the subsequence. "In probability" for suprema means outer probability, as in B.

7. **Notation. Minor.** In Lemma 2 the letter $h$ is the $t$-length of a bin, elsewhere the radius of $V_h$. In section 6 $\lfloor\rho/2\rfloor$ pieces arise only if the insertions stop at $p_{2(\lfloor\rho/2\rfloor-1)}$ (for $\rho=3$ insert nothing). The bracket "the last piece ends at the end of the bin" means this.

## What I rederived

**Section 2.** $L_g(H)-L_g(H')=L_f(H)-L_f(H')-2\int(H-H')(e-c)$ uses only $\int_p^q(H-H')=0$, which holds because $p,q$ are knots of both fits. $H-f=[H-(g-c)]+(e-c)$ and $f-(g-c)=-(e-c)$ give the factor 2. $\int g=1$ is not needed.
In (2.3) $\Delta_e=\int e'k$ with $k=(y-l)/a$ on the left part and $(r-y)/b'$ on the right.

**Are fits compared only between their own knots?** Yes, everywhere.

* Lemma 1: the bin $[l,r)$ that is cut, of any length. The remaining parts are longer than $h/4$. The cutting bound (2) of general-densities.md holds for every $H$, not only for minimizers for $f$.
* Lemma 2: a split of one bin. Lemma 3: first and last knot of a block. Proposition 6: $p_n,q_n$. Lemma 8: first and last knot in a cell.
* *Bins longer than a block* leave an end part without a knot. That block is then not good and is counted by Lemma 4 and Lemma 8(b). Bins outside $V_0$ may have any length. Lemma 8(a) charges at most two crossing bins to a cell, and $\sqrt{\lambda_J}>2$ pays for them.

**Lemma 2.** Midpoint gain $2z(\Delta_g-2z/w)$ with $z=w\Delta_f/4-\varsigma$. The factors are $\frac14-\frac1{32}=\frac7{32}$ and $1-\frac18-\frac12-\frac1{16}=\frac5{16}$. The bin lies in $[x_0-\frac32h_1,x_0+\frac32h_1]\subset V_0$ by Lemma 1, so $t$-length and length are comparable and (3.1) holds, for every length up to $3h_1$.
$\operatorname{osc}Z\ge c_Gh^2$ on a window of length $2^k\in[h,2h)$ has probability at most $C\exp\{-c\min(8^k,T4^k)\}$. At $2^k\ge(\log n)^{2/5}$ the exponent is $(\log n)^{6/5}$. Hoeffding with deviation $2^{-4k}$ is applied for $2^k<(\log n)^{2/5}$ only. The bad event does not involve $H$ or $g$.
Under (P$'$): energy at most $\Lambda T$ and Markov give $r^{-2}$, by step 3 of L.

**Lemma 3.** New bins have $t$-length in $[\frac12,\frac32]$. Their cost sums to $C_GT(\|f'\|_{L^2(V_0)}^2+1)$, whatever $A$ is. $A$ enters only through $C_GA^2T\|e'\|_2^2=o(T)$, that is through $n(A)$. $f'\in L^2$ suffices, no bound on $f'$ is used.

**Lemma 4.** The four counts, including $\sqrt A\,\pi(\sqrt A/4)\le CA^{-1/2}$ already for $\pi(r)=Cr^{-2}$. $\mathcal K_1$ depends on $n,A,G$ only.

**Lemma 5.** Lemma 3 of L is a sum over roots. The number of selected leaves at a depth is bounded by the number of disjoint parents of energy above one, and energies add over roots. The tube lemma allows any starting value on each cell. So jumps at root ends are harmless. Roots that contain an end of $V$ go into item 4 with any fixed $\delta$.

* *$E_n$:* the average of $|D_J|$ over the cells of one depth is at most $C_G|E_n|$, and $x\mapsto x^{8/13}$ is concave. The last generation is not at a fixed depth.
* *Item 4:* the moment bound $\sum_JK_J^8\le CT2^j$ is over **all** candidates at all depths, so the choice of $\mathcal F$ after the data costs nothing. The sum $\sum_j2^{-3j/8}\min(\delta2^j,1)^{7/8}$ is $\asymp\delta^{3/8}$. The high-energy leaves of the last generation are covered by $N(J)$.

**Proposition 6.** The path, and with it $g$, is fixed. Only $x_0$ is random, so data dependence of $g$ cannot enter. $\mathbb E_{x_0}\zeta\le C_GR'^3\|e'\|_2^2$, since $n/T^3=1$. The set $\mathcal B_n$ is moved by $R/T$ with bounded Jacobian. The tuple contains all $\zeta_{R'}$. Steps 4 and 5 of L use the minimizer property only through the displayed inequality, which is proved here for $g$.
The limit identifies $u_\infty$ by uniqueness for $f$'s own ground state. So no hypothesis "minimizer for $f$" is left.

**Corollary 7.** $\bar u\ne u$ at $t_0$ has probability at most $C_GA^{-1/2}+o(1)$. Error $C_GA^{-1/2}/a$. The left side does not depend on $h$. With $a=A^{-1/4}$ all terms tend to zero.

**Lemma 8.** $V_J/v\le\lambda^{-1/2}<\frac12$, so $f\ge v/2>0$ on every cell where energy is used, and zeros of $f$ lie in cells with $\lambda_J\le4$. Leaf sum $\sum_i2^{-i/4}\min(2^i,1+E)^{3/4}\le C\sqrt{1+E}$. $\lambda n/v=n^2|J|$. The factor $K_J$ does not see $g$, which appears only in $\Xi$. This is why one bound serves all pilots.
(a): $M_S\le1+x+(wT/A'+1)$, and $\sum_S\sqrt{qw}\le1$. Pilot term $n(A'/T)\|e'\|_2=A'\|e'\|_2n^{2/3}$. Tolerance term $n^{3/2}\sqrt{\tau_n}=o(n^{1/3})$ over at most $n/4$ cells. (b): Cauchy–Schwarz as displayed.

**Section 6.** *Upper bound:* at most two bins start in a good block but do not lie in its span. $C_G\sqrt A|V_h\setminus G|\to0$ for fixed $A$.
*$m^+$:* the last time with $X\ge0$ before the second robust crossing is a zero without observation. A knot there leaves $H$ and $L_g$ unchanged, so this works at every tolerance, hence for $m^+$.
*$m^-$:* with $\kappa_0=g_0\beta^2/(32C_0^2)$, $|z|/(ab')\le g_0/8$. The stated gain follows. No lower bound on the height is needed. Pieces are disjoint and gains add. $(\rho-1)\le2\lfloor\rho/2\rfloor$. Each kind of failure is right:

* Kind 1 by total length.
* Kind 2: $P\subset E_n$ because the maximal function is uncentred. Each piece has its own $x_{2i+1}\in E_n\cap G$ in a span, where $\bar u=u$.
* Kind 3: a component of $B_n$ of length $\ell\ge n^{-1/3}$ meets at most $C_GT\ell+2\le C_G'T\ell$ roots. $B_n$ may depend on the sample, since item 4 of Lemma 5 is used.

**Section 7.** For ordinary fits $N-B=0$ at both ends of a bin. So $q$ contacts give at least $q+1$ jumps from $(-1,0]$ to a positive value, inside this bin. On one span $B$ is continuous and nondecreasing, and strictly increasing on an occupied bin. So a contact belongs to one count and to one small block. Different spans have disjoint small blocks (up to end blocks), so nothing is counted twice.
A small block over the border of two blocks either contains an end of a span or no knot of any span at all. So the jump of $\bar u$ there does no harm. The $O(T)$ spans cost $O(Tb_0)$. Bad blocks cost $T(\log n)^{32}$. The last display tends to $\kappa I_G-\kappa I+C_*I_{[0,1]\setminus G}\to0$, and $S^\circ-m^\circ\ge0$.

## Attacks that failed

| Attack | Result |
|---|---|
| $g$ built from the same sample | Handled. All probabilistic bounds are for the sample alone and hold for all curves at once. $g$ enters by $e$, $\mathcal B_n$, $B_n$, and none of them has to be deterministic. The only deterministic requirement is on $r_n$ and is stated in (D) |
| Jump in $g$ (TOL, section 6) | Not covered by (P), as $g$ is not absolutely continuous, nor by (P$'$), as $\Vert e\Vert_2$ is of order $J$. Steep ramps of height $J$ have $\int\lvert g'-f'\rvert\ge J$, so they violate (P) and (D) |
| Step pilots of TOL Theorem 4(e) | (P$'$) can hold, (D) fails (no absolute continuity). A continuous version has $g'=0$ on most of $[0,1]$, so (D) still fails. The note then claims only the upper half and $m^+$, as in TOL |
| Flat pieces of $g$ | On sets of small measure they are allowed by (P), and are caught by kind 2 or 3 under (D). If the flat set depends on the data and has short pieces, (D) fails, and the note claims nothing for $m^-$ |
| Zeros of $f$, $f'=0$ on a large set | Both lie outside $G$ and carry no $I$. Lemma 8(a) covers them |
| $f'$ unbounded | Only $f'\in L^2$ is used, in Lemma 3 and Lemma 8(b), plus (2.1) of L on $G$ |
| Ties, knots at observations | $\mathcal H_n$ consists of ordinary fits and all bounds are uniform over it. Limiting minimizers are reached by $\tau\downarrow0$ |
| Results stated for minimizers for $f$ | L Lemmas 1, 2, 7, 8(a) and B Lemma 1 have this hypothesis. The first three are proved again for $g$. The last two are not used and are replaced by the count of contacts |

## Checked by computer

One thread, about four seconds, 4000 random samples ($f=\frac12+x$, $n\le60$, random piecewise linear $e$, random partitions). Relative error of the identity before (2.1) at most $10^{-15}$. No violation of (2.1), of the midpoint gain formula, of its lower bound (only 72 cases met the hypotheses), or of "$q$ contacts need $q+1$ jumps" (13307 bins, 24605 contacts).

## Taken on trust

* Tube lemma with all moments, Corollary 4, the uniqueness theorem and $\kappa$ in mean-constant.md.
* In L: steps 1, 2, 5 of Proposition 5 and Proposition 9 (read, not rederived), estimate (2) of compact-h1-counts.md.
* In B: (3.3), (6.1), (7.1), (7.3). I checked that they concern the sample and deterministic levels only.
* Rosenthal, Hoeffding, weak type of the maximal function.
* The simulations in section 10, and everything in section 8.
