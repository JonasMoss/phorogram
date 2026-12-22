# Referee report on grid-law.md

Every step of [grid-law.md](../notes/grid-law.md) was rederived. My own code is in the scratch folder only. Notation as in the note.

## 1. Verdicts

| Claim | Verdict |
|---|---|
| Theorem 0 | **Correct.** Uniqueness, continuity and $\psi\to1$ are self-contained. The order $\theta^{4/15}$ rests on Theorems 1 and 2, without circularity |
| Theorem 1 | **Correct**, both parts, uniform in $\lambda$ on compacts. Two one-line additions (issues 2, 3) |
| Lemmas 1, 2, 3 | **Correct.** The exponent $\frac17$ is justified ($\frac16$ up to logarithms), and $\frac1{10}$ is what Lemma 3 needs |
| Theorem 2(a) | **Correct** after small repairs (issues 4 to 6). None changes the statement |
| Theorem 2(b) | **Correct**, in probability and in mean |
| Theorem 3(a), (b), (c) | **Correct.** All three examples are densities in $H^1[0,1]$ |
| Proposition 4 | **Correct statement, one gap in the proof** (issue 1). A one-line repair closes it |
| The exact grid of note/histograms.tex | **Covered by Proposition 4 after that repair.** The count on the core and the total count are of order $n^{7/20}$, in probability and in mean (section 3) |

No fatal error.

## 2. Issues

**1. Gap. Proposition 4, range 2 ($\log^3n\le n_U\le n^{0.51}$), "the energy bound still holds".** Not with the proof of section 6. That proof cuts the bins crossing the ends of $U$ at the nearest grid points. A cut-off piece can have one cell. By Bernstein its noise, divided by $f_U$, is at most
$$C\Bigl(\log n+\frac{G_U}{n_U}\log^2n\Bigr),$$
and the second term is attained up to logarithms if the piece contains an observation. Section 6 has $n/G\ge n^{1/4}$, so it is harmless there. In range 2 $G_U/n_U$ can be as large as $n^{5/12}/\log^3n$, far above $n_U^{1/3}$.

*Repair.* Move the border between ranges 2 and 3 from $\log^3n$ to $n^{0.34}$.

* For $n_U\ge n^{0.34}$: $\frac{G_U}{n_U}\log^2n\le Cn^{0.077}\log^2n=o(n_U^{1/3})$, since $n_U^{1/3}\ge n^{0.113}$. The energy bound holds as written, and the leaf sum gives $O(n^{0.34})$ in total.
* For $n_U\le n^{0.34}$: the expected number of observations there is $O(n^{0.34})$, because $n_U$ decreases geometrically.

Both are $o(n^{7/20})$. In range 1 the term is at most $n^{-0.09}\log^2n$, so nothing changes there. (Alternatively, change $H$ only between two knots in the neighbouring intervals, with no new piece shorter than a block.)

**2. Minor. Section 4, "the sum is $G\int_{\mathcal G}\psi$ up to $\epsilon G$".** This needs that regular blocks lie in $\mathcal G$ up to a small share, but a block is regular as soon as it meets $\mathcal G$.
*Repair.* On a regular block $f\ge\eta/2$, so it does not meet $\{f=0\}$. Since $|f'(x_b)|\ge\eta$ and $\int_b|f'-f'(x_b)|\le C\eta'Rh$, the points with $f'=0$ fill at most a share $C\eta'/\eta$. The rest lies outside $\mathcal G\cup\mathcal G^0\cup\{f=0\}$, a set of small measure.

**3. Minor. Section 4, long bins.** A bin longer than $M$ that meets a regular block need not contain $x_b$. The bound $c_\eta M^3$ comes from $M$ of its cells within $3R$ cells of $x_b$. Their bias is at least $c\,nh^3(\eta^2M^3-C\eta'^2R^2M)$, which is enough because $\eta'$ is chosen after $R$. Say so.

**4. Minor. Section 7, step 2, bins longer than $R\ell$.** The pieces met by such bins are chosen by the data, so their leaf constants are not typical ones. Hölder with $p$-th moments gives $C_pR^{-(1-1/p)/2}$, not $R^{-1/2}$. Any positive power suffices.

**5. Minor. Section 7, step 4.** A chain is "knots in $U$ and counts between them". Before the first and after the last knot in $U$ the curve $u$ is not determined by the chain.
*Repair.* Drop these two pieces. If they are not longer than $R\ell$ they have measure at most $2R\ell=o(|U|(w/\ell)^{1/2})$. Longer ones were removed in step 2. This also covers the case of no knot in $U$.

**6. Minor. Section 7, step 1.** Proposition 5 of limit-theorem.md needs the error in (2.1) to vanish uniformly on the set of places. $\mathcal G_U$ only has the fixed error $\varpi$. Pass by Egorov to a compact subset of almost full measure where it vanishes. The factor $\frac12$ absorbs this.

**7. Minor. Proposition 4.** With $r_U=1/(1+x)$ the ratio $\sup_Uf/\inf_Uf$ is about $e$, not at most 2. Use $r_U=\frac1{2(1+x)}$, or allow any fixed ratio in section 6. Also, the claim "every bin with left end $y$ has length at most $1/(1+y)$" is proved for $y\ge R$. For $|y|<R$ add that a longer bin costs $cn$, more than the whole optimum.

**8. Minor. Lemma 1, martingale part.** The first sum of the chain, at $a_j\asymp b$, is not mentioned. It has at most $QR(1+j)^2b^{-2/3}$ cells and squared integral $CV$. So it gives the same bound $V^{1/2}b^{-1/3}$ up to logarithms.

**9. Minor. Theorem 3(b).** The noise bound $C+G^{o(1)}\log n$ holds in mean, hence with probability tending to one after a slowly growing factor. In (a) note that the normalization depends on all $\eta_I$. It lies between two positive constants for each fixed choice, so the bound for $|\bar f_i-\bar f_{i+1}|$ survives.

## 3. The grid of the paper draft

Core $[-M,M]$, $M=\lceil2n^{1/12}\rceil$, mesh $1/k$, $k=\lceil4n^{5/12}\rceil$, both ends kept, fixed bins of width $n^{-1/3}$ outside. Minimizers for the true normal density (the draft's second oracle).

* *Fit.* $M$ is an integer, so the core grid is uniform with ends on it. $k\asymp n^{5/12}$, $M\to\infty$, $M\le n$. The loss is a sum over bins, and the exterior bins are fixed. So the core solves exactly the problem of Proposition 4, with $G=k$. The forced knots only help: no bin crosses $\pm M$.
* *Core.* $m_{\rm core}^\pm\asymp n^{4/15}k^{1/5}\asymp n^{7/20}$ with probability tending to one.
* *Outside.* $n\Pr(|X|>M)\le n\,e^{-2n^{1/6}}\to0$. So **the total count equals the core count** with probability tending to one, and the two means differ by $o(1)$.
* *Mean.* The lower bound follows from the one in probability. For the upper bound:
  * range 1: (8) with $s=2^i\sum_UJ_U$, as in Theorem 2(b), all moments of $K_U$ being uniform in $U$,
  * range 2: $\mathbb E$ of the leaf sum,
  * range 3: the expected number of observations,
  * the exceptional events (Bernstein, long bins) have probability at most $n^{-p}$, and there are $O(n^{1/2})$ bins.

**So the sentence can become a statement**, once issue 1 is repaired in the note:

> For the linear density $1/2+x$ on $[0,1]$ with a grid of spacing of order $n^{-5/12}$, and for the standard normal density on the grid above, the count of the second oracle is of order $n^{7/20}$. So the corresponding ratio diverges, though only like $n^{1/60}$.

**It must not include the pilot rule.** Proposition 4 is about minimizers for $f$. For an estimated density nothing is proved on this grid.

## 4. Numerical checks, own code

**$\psi$.** Exact dynamic program on four Gaussian samples of $3$ or $6\cdot10^5$ sites. The standard error is below $0.4\%$. The search range was at least 2.3 times the longest bin.

| $u=\theta^{1/3}$ | 4 | 2 | 1 | 0.5 | 0.25 | 0.125 | 0.0625 | 0.031 | 0.015 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| $\psi$ | 1.0000 | 0.9624 | 0.6911 | 0.4501 | 0.2799 | 0.1691 | 0.1002 | 0.0579 | 0.0330 |
| $\psi\,\theta^{-4/15}$ | 0.330 | 0.553 | 0.691 | 0.784 | 0.849 | 0.893 | 0.921 | 0.933 | 0.950 |

This agrees with the note's table. All of the 158,571 forced sites found were knots.

**Theorem 1.** $m_G^-$ and $m_G^+$ over all ties, 25 to 150 samples each, against $G\int\psi(nf'^2/(G^3f))dx$ from my table. Nothing is fitted.

| Density | $n$, $G$ | predicted | $m_G^-$ | $m_G^+$ | s.e. |
|---|---|--:|--:|--:|--:|
| $\frac12+x$ | $10^6$, 100 | 69.7 | 69.6 | 69.8 | 0.2 |
| | $10^6$, 200 | 91.0 | 91.0 | 91.5 | 0.4 |
| | $10^6$, 400 | 113.4 | 115.0 | 115.6 | 0.6 |
| | $10^8$, 464 | 323.3 | 323.4 | 323.6 | 0.9 |
| | $10^8$, 1856 | 526.2 | 524.4 | 525.0 | 2.1 |
| $c(0.3+\lvert x-\frac12\rvert^{0.7})$, $f'$ unbounded | $10^6$, 100 | 83.3 | 82.6 | 82.7 | 0.2 |
| | $10^6$, 200 | 116.0 | 115.0 | 115.3 | 0.4 |
| | $10^6$, 400 | 148.9 | 149.7 | 150.3 | 0.7 |
| | $10^8$, 464 | 386.8 | 388.1 | 388.2 | 0.7 |
| | $10^8$, 1856 | 691.1 | 692.4 | 693.2 | 2.4 |
| flat on $[0,\frac12]$, then a ramp | $10^6$, 100 | 48.8 | 50.6 | 50.6 | 0.1 |
| | $10^6$, 200 | 78.5 | 79.9 | 80.1 | 0.3 |
| | $10^6$, 400 | 105.1 | 106.5 | 107.1 | 0.5 |
| | $10^8$, 464 | 226.2 | 230.8 | 231.0 | 0.1 |
| | $10^8$, 1856 | 487.6 | 489.8 | 491.4 | 1.9 |

The flat half has prediction zero, and the total exceeds the prediction by only 1.4 to 4.6 bins, as claimed. Unbounded $f'$ does no harm.

**Normal density on the draft's grid**, all ties:

| $n$ | 250 | 1000 | 4096 | 65536 | $10^6$ (8 samples) |
|---|--:|--:|--:|--:|--:|
| $m^-$ | 24.2 | 44.3 | 78.6 | 236 | 644 |
| $m^+$ | 27.3 | 49.3 | 86.4 | 252 | 669 |
| $m^-/n^{7/20}$ | 3.51 | 3.95 | 4.27 | 4.87 | 5.12 |
| $m^-$ / prediction by $\psi$ | 0.72 | 0.80 | 0.86 | 0.91 | 0.94 |

The draft's own counts (25.5, 46.4, 80.9, 236.7) lie between $m^-$ and $m^+$ up to sampling error. At these sizes $m/n^{7/20}$ still grows, because $k/n^{1/3}$ is only 6 to 13. The formula with $\psi$ describes this growth, with a shortfall that shrinks. **A fitted exponent from the draft's table would exceed $\frac7{20}$**, and the tie rule moves the count by 4 to 13%.

## 5. What I rederived

* **Identities (1), (2)** and their lattice form. The gain at a forced site is strict, because a bin with a site on both sides has $k_1+k_2\ge2$.
* **Theorem 0.** Forced sites for $\theta_0$ are forced for every larger $\theta$, so one finite random interval serves a whole neighbourhood of $\theta$. Different partitions have different projections, so ties have probability zero. Only infinitely many forced sites are needed, not mixing.
* **Theorem 1.** All block variables depend on one block only. The long bins, which do not, are handled pathwise by (3). Order of constants: $\epsilon,\eta,R,\eta',\delta,n$. Ties enter only through $m_b^-\ne m_b^+$. Occupied and all bins agree where $f\ge\eta/2$. Where $f=0$ only the trivial bound is used, and Theorem 3(a) shows it is attained.
* **Lemma 1.** The factor $\theta_b(t)$ is deterministic, so each integrand stays predictable for a fixed list, and the entropy is unchanged. Both bounds of $V$ hold. The increments sum to $V^{1/2}b^{-1/3}$, that is $\min(\mu^{1/2}b^{-1/3},b^{1/6})$ with crossover at $b=\mu$. The linear terms give $\varepsilon^{1/3}\le\mu^{1/6}$, up to logarithms.
* **Lemma 2.** The remainder $a^{-2/3}(1+\log\frac1a)^4$ is below $a^{-1}\mu^{1/7}$ because $\mu\ge a^2$ and $\frac13>\frac27$.
* **Lemma 3.** Cells of width $w$ cover a share $(w/w_0)^5$. The sum over $w<w_0$ is that of $(w/w_0)^{5/7-1/2}$. The charge in case (ii) is exact. The depth sum is $2^{-i/4}$, for $\Phi_1$ and $\Phi_2$ alike. The powers combine to $|\mathcal B_U|^{4/5}|U|^{1/5}G^{1/5}$.
* **(6), (7), (8).** A triple of level at least $k$ straddles a change of visited cell of $\mathcal Q_{2^{k-1}}$, and there are $v_{2^{k-1}}-1$ changes, each in at most two triples. The two terms of (7) are $(G^2n|Q|^4F_Q/f)^{1/2}$ and $(G^2|Q|/(nf))^{1/2}$, as claimed.
* **Energy in section 6.** The outer parts keep at most the old bias of $H$ there, also if one bin covers $U$. Slivers cost $n|B|^2F_B+nh^2F_s$, so a singular neighbour does no harm.
* **Section 7.** The scales, the strip of $M^2n|s|w_U^2$ counts, the two moments of $\mathcal N$, the supermartingale over lattices, and the independence of left halves and total counts for a fixed chain. For Proposition 5 on grids two facts suffice: the mesh $T/G$ tends to zero, and the new knots lie between two old ones.
* **Theorem 3.** *(a)* The condition is $G^{7/2}\operatorname{polylog}/n=o(G)$, that is $G\le n^{2/5-s}$. *(b)* and *(c)* need $G^2\le n^{1-c}$. In (c) $\sum_kw_k^{11/15}=\infty$, and the main term is positive because $3-\frac1\beta<1$.
* **Proposition 4.** Rescaling, the four ranges with the repair, $\varphi_0^{4/15}r_U^{7/15}$, and $n_U^2/G_U^2\ge n^{0.18}$. $G_U\le Cn_U^{3/4}$ fails for $n_U<n^{5/9}$. This is harmless: only the second term of $J_U$ grows, and it stays below $n^{0.25}$.

**Taken on trust** (refereed elsewhere, read but not rechecked line by line): the tube lemma with all moments, the potential bounds behind (8.2) in limit-theorem.md, Corollary 4, uniqueness of the Brownian ground state and $\kappa>0$ in mean-constant.md, and the counting argument of Lemma 2 in tolerance.md. Theorems 1 and 3 need none of these.

**Not checked numerically:** Theorem 3, and the constants in Theorem 2.

## 6. Cleanest statement for a paper

> **Theorem.** Let $f\in H^1[0,1]$ be a density, and let $m_G$ be the number of occupied bins of any histogram that minimizes $\int(H-f)^2$ for the sample among those with knots in $\{i/G\}$.
>
> 1. There is a universal continuous $\psi:(0,\infty)\to(0,1]$ with $\psi(\theta)\to1$ as $\theta\to\infty$ and $\psi(\theta)\asymp\theta^{4/15}$ as $\theta\to0$, such that if $f>0$ almost everywhere and $G/n^{1/3}\to\lambda\in(0,\infty)$, then almost surely
> $$\frac{m_G}{n^{1/3}}\to\lambda\int_0^1\psi\Bigl(\frac{f'^2}{\lambda^3f}\Bigr)dx,\qquad \psi(0)=0 .$$
> 2. If $\inf f>0$, $f$ is not uniform and $n^{1/3}\le G\le Cn^{3/4}$, then $m_G\asymp n^{4/15}G^{1/5}$ in probability and in mean. The lower bound holds without $\inf f>0$. The upper bound does not.
> 3. For the standard normal density and a grid of spacing of order $n^{-5/12}$ on $[-M_n,M_n]$, $M_n\to\infty$, $M_n\le n$, the count is of order $n^{7/20}$ in probability and in mean.

In 2 the constants depend on $f$ and $C$. If $n^{1/3}\ll G\ll n^{3/4}$ the constant is $\int(f'^2/f)^{4/15}dx$ up to absolute factors.

## 7. Second reading

I reread every change listed in section 11 of the repaired note. Sections 1 to 6 above refer to the first version.

| Item | Verdict |
|---|---|
| Proposition 4, new proof | **Correct**, in probability and in mean, for $m^-$ and $m^+$. The gap (issue 1) is closed |
| Corollary 5 | **Correct.** It describes exactly the grid of the draft |
| Section 4, long bins and conclusion (issues 3, 2) | Confirmed |
| Section 5, Lemma 1, first sum (issue 8) | Confirmed |
| Section 6, energy | Confirmed. The new term is at most $\frac Gn\log^2n\to0$ there |
| Section 7, step 1, subset $\mathcal G'$ (issue 6) | Confirmed. The integrand is nonnegative, so passing back to $\mathcal G_U$ loses nothing |
| Section 7, step 2, both items (issues 4, 5) | Confirmed. $\ell=o((w/\ell)^{1/2})$ is $w\gg\ell^3$, and here $w\ge cn^{-1/2}$, $\ell^3\asymp n^{-1}$ |
| Theorem 3(a) and (b) (issue 9) | Confirmed |

**Issue 4: the author is right, I was wrong.** Fourth moments do give $R^{-1/2}$. I bounded the leaves used at every depth by the total energy. At depth $i$ there are also at most $2^i$ leaves in each of the $CR^{-2}|U|/\ell$ selected pieces. The terms are then $2^{i/2}R^{-3/2}$ up to $2^i=R^2$ and $2^{-i/4}$ after it, and both sums are of order $R^{-1/2}$.

### Proposition 4, step by step

* *Set-up.* $xr_U+\frac12r_U^2\le0.49<\log2$. $f_U$ falls by a factor of at most $e^{-1/8}$ from one $U$ to the next, and $r_U$ varies within a factor two. So all sums over $U$ are geometric, although $n_U$ itself need not decrease at every step. In range 2 $n_U\le Cn^{0.51}$, in range 3 $n_U\le Cn^{0.34}$.
* *(9).* There are at most $Cn^4$ grid intervals, so any power $n^{-p}$ is available.
* *Step 1.* The mean contrast of the two halves is at least $0.207\,\varphi_0(y)$ for all $y\ge0$ (computed, minimum at $yr=0.08$). Rounding to the grid changes this by $o(1)$, since $1/G\ll r$ for $y\le C\sqrt{\log n}$, and the hypothesis forces such $y$. A crossing bin with left end below zero would contain $[0,1]$, and that is excluded by $O(n^{5/6}\log^2n)\ll n$, also for $M_n=n$. The factor $e^{3/2}$ is right.
* *Step 2.* Bias inside $n_U^{1/3}$, end cells $n_UG_U^{-3}$, noise inside by Rosenthal: all correct. For the cut pieces $\frac1{n|I|f_U}\le\frac{CG_U}{n_U}$, so (10) is right **with both logarithms**: $n^{0.0767}\log^2n$ against $n^{0.1133}$. The bound is deterministic on the event, which step 4 uses.
* *Step 3.* Mean counts of cells at least $n^{0.174}$ and $n^{0.187}$. Second terms at most $n^{0.247}$, times $\log n$. The term from (6) is $n^{1/3}\log n=o(n^{7/20})$. A border between two $U$ meets at most two triples, so their weight is $e^{O(\log^2n)}$ in total, against $e^{-cn^{7/20}}$. The local constants of (7) do not depend on $U$.
* *Step 4.* The number of used leaves is at most $Cp_U$ by step 2, not only in mean. Hölder gives $p_U\lambda^{1/2}2^{-i/4}\asymp n_U^{2/3}2^{-i/4}$. The tube lemma needs mean count at least one on a leaf. This holds because parents have at least two. The sum is $O(n^{0.51\cdot2/3})=O(n^{0.34})$, without a logarithm.
* *Step 5.* Correct.
* *Mean.* Correct. The levels have mean at most $C\sum_UJ_U$, the failures in (8) are summable even with the factor $\sqrt n$ and the size of the count, and exceptional events cost at most $n\cdot n^{-2}$.
* *$m^-$ and $m^+$.* All upper bounds hold for all minimizers at once, ties included, so for $m^+$. The lower bound of section 7 also holds for all minimizers, so for $m^-$.

**All margins are asymptotic only.** $n^{0.0367}$ exceeds $\log^2n$, and $n^{1/60}$ exceeds $\log n$, only beyond about $n=10^{136}$ and $10^{152}$. This does not affect the proof. It does mean that no constant or finite-sample claim should be drawn from it.

*Two wording points, no action needed for correctness.* In step 3 "the energy bound is step 2" holds for the $U$ beyond $\pm1$. On $[-1,1]$ it is the one of section 6. In the set-up say that the last two $U$ are adjusted so that the division ends at $M_n$. The range allowed for $r_U$ leaves room for this.

### Corollary 5 against the draft

The draft allows any subset of the interior grid points of $[-M,M]$ with spacing $1/k$, keeps both endpoints, and uses fixed bins of width $h=n^{-1/3}$ outside, with $M=\lceil2n^{1/12}\rceil$, $k=\lceil4n^{5/12}\rceil$. This is what the corollary assumes. $M$ is an integer, $4n^{5/12}\le k\le5n^{5/12}$, $\frac4{15}+\frac1{12}=\frac7{20}$, and $\Pr(|X|>M)\le e^{-M^2/2}\le e^{-2n^{1/6}}$. The position of the outer bins plays no role. The restriction to the oracle is necessary and is stated.

### May the draft state it as proved?

**Yes, for the second oracle and not for the pilot, in these words:** "For the linear density $1/2+x$ on $[0,1]$, a grid with spacing of order $n^{-5/12}$ gives counts of order $n^{7/20}$. For standard normal samples on the grid of Section~\ref{pilot}, the count of the second oracle is also of order $n^{7/20}$, in mean and with probability tending to one. So the corresponding ratios diverge, though only like $n^{1/60}$. We have not proved this for the pilot."
