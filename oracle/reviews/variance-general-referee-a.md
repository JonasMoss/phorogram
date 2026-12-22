# Referee report: variance-general.md, sections 1 to 5

Scope: condition (C), Lemmas 1 to 7, Proposition 8, Lemma 9. Sections 6 to 9 were not refereed here.

**Outcome.** No fatal error and no gap. I rederived every step, and all constants are independent of $k$, $f$ and $n$. The issues below are minor. Issues 1 to 3 need a changed sentence or a short added proof, the rest is wording.
I found no counterexample.

## Verdicts

| Item | Verdict |
|---|---|
| (C), (C) implies (T), (C) strictly stronger | Correct |
| Table of densities | Correct, but two entries do not follow from Lemma 2 as written (issues 2, 3) |
| Lemma 1 and (4) | Correctly quoted. (4) correct in both models (issue 5) |
| Lemma 2 | Proof correct. Hypothesis too narrow for the named densities (issue 2) |
| (1), (2), (3) | Correct |
| Lemma 3 | Correct, including Case 1 and the ring knot |
| Lemma 4 | Correct. [D, Lemma B] applies with the new shape |
| Lemma 5 | Correct, all three cases, with nothing assumed about $f$ outside $S_k$ |
| Lemma 6 | Correct, for all limiting minimizers |
| Lemma 7 | Correct in the Poisson model (issue 4) |
| Proposition 8 | Correct, also when a whole gap is resampled |
| Lemma 9 | Correct in both models. (C) gives $o(\sqrt n)$ in $L^2$ |

## Issues

**1. Minor. Section 2, meaning of "limiting minimizer" on the line.** The infimum need not be attained by bounded bins, and a limiting fit can have an **occupied** unbounded bin of height 0. Example: $n=2$, density $0.999$ uniform on $[0,1]$ plus an exponential tail of mass $0.001$ from 1, observations $0.5$ and $6$. With bins $[0,1)$, $[1,r)$ the loss falls to its limit $-0.749$ only as $r\to\infty$. One common bin gives at best $-0.167$.
[G] says unbounded bins are empty, and the closure argument of step-counts.md is for a compact interval. The tie rule needs an attained minimum.
*Repair:* allow knots in $[-\infty,\infty]$. An unbounded bin has height 0, costs 0 and may be occupied, and then counts as one bin. Merge adjacent empty bins, so there are at most $2N+1$ bins. Then the class is compact, the loss is continuous along sequences of bounded loss, minimizers exist, and their extreme counts are $m^\pm$.
Lemma 5 survives: (6) with $H_0=0$ is right for the middle parts also if the unbounded bin is occupied, and the new unbounded part again costs 0. Everything else happens inside $S_k$.

**2. Minor. Lemma 2, hypothesis.** "$ff'\ne0$ except at finitely many points" fails for every density that vanishes on an interval: exponential, Pareto, lognormal, Gamma, Beta. Also $\Lambda_j=\infty$ for a large shell that contains another exceptional point.
*Repair:* let $\{f>0\}$ be an open interval up to a null set, ask for $f\in C^1$ and $f'\ne0$ on it except at finitely many points, take $z$ among these points and the end points, restrict $E_j$ to $\{f>0\}$, and sum over $j\ge j_0$. The proof is unchanged.
The uniform density Beta$(1,1)$ is flat and belongs to the row of step densities.

**3. Minor. Table, tail $1/(x\log^ax)$.** Lemma 2 gives (C) only for $a>4$, since $\sqrt{P(E_j)}(1+j)\asymp j^{1-a/2}$. The claim "exactly for $a>2$" is true, but has no proof in the note.
*Proof.* If $a>2$, cut each dyadic shell into a bounded number of $S_k$. Then $|f'|\asymp f/x$ and $|S_k|\asymp x$, so $q_k\asymp p_k\asymp j^{-a}$ and the sum is $\asymp\sum j^{-a/2}\sqrt{\log j}<\infty$.
If $a\le2$, take any decomposition. There are no flat pieces far out, and $f$ varies by at most a factor 2 on $S_k$, so $S_k$ meets at most two shells. Hence $\sum\sqrt{p_k}\ge\frac12\sum_j\sqrt{P(E_j)}=\infty$. $\square$ This also proves that (C) is strictly stronger than (T).

**4. Minor. Lemmas 4 and 7, model.** Both are statements about the Poisson model, and this is not said. For fixed $n$, Lemma 7 holds with an extra factor $O(\sqrt n)$, or with a constant factor if the $u$ blocks and their truncated guards have total probability at most $\frac12$ and guard violations farther away are counted with the factor $O(\sqrt n)$.
Lemma 5 holds directly for fixed $n$, since (5) is a Bernstein bound for binomial counts as well. Lemma 6 is deterministic. Lemma 9 only uses (4). Proposition 8 correctly names the Poisson model.

**5. Minor. Lemma 1, quotation.** (1.1) of limit-theorem.md is stated for $N=n$. In the Poisson model one needs the remark that the comparison with one chord between the first and last knot in $J$ is local and never uses $N=n$ (compact-h1-counts.md, section 1).
The single-interval form is the case $M=1$ of the subdivision there, because the hypothesis is exactly $n|J|^2V^2/P(J)\le1$.

**6. Minor. Order of constants.** $B_0$, $D_0$, $p_0$, $K_0$, $n_0$ are missing from the list in section 3. A valid order is
$$
s,M;\quad C_1;\quad B_1;\quad R;\quad B_0=M+2+\tfrac{3R}8;\quad \rho,\gamma;\quad p_0,K_0;\quad D_0;\quad n_0 .
$$
All are absolute. $C_1$ is also used in step (i), not only in (ii): one needs $2sy-12a_*\ge\frac s2y$, which $C_1>204$ covers. Say that Lemma 5 to Proposition 8 are for $n\ge n_0$ and that smaller $n$ are absorbed in $C$.

**7. Minor. Lemma 3, step (i), ring knot.** The error should read $C(a_*+y+\gamma)(1+z)^2$. This is harmless, since $z\le M+2$. The bin from $c$ to $b_0$ can be arbitrarily short, so $\gamma/(b_0-c)$ is not small. It does no harm, because $\gamma$ only replaces $z$ by $z-\gamma$ in a square: see the display below.

**8. Minor. Proposition 8, wording.** Say that the good intervals are finitely many ($p_k\ge q_k>n^{-1}\log^3n$), that $A_i$ includes the two decoupling blocks and extends to $\pm\infty$ if there is none, and that the inequality for $\Pr(j\in A_i)$ counts the blocks strictly between $i$ and $j$. The bound on the length of runs is not needed: two gaps are separated by at least one block, so at most two gaps have a given distance from $j$.

**9. Minor. Last row of the table.** If $f'\ne0$ almost everywhere, the Cantor set is null. "Large" should be something like "$\sum\sqrt{|\text{gap}|}=\infty$". Every sloping $S_k$ lies in one gap, so (C) then fails when $f\asymp1$.

**(C) and the decomposition.** (C) asks for the existence of one decomposition, so it is a property of $f$. The flat part is intrinsic: a sloping piece cannot meet an interval of constancy in positive measure, so every maximal one with $f>0$ occurs in every admissible decomposition. Thus $p$ and the limit law do not depend on the choice.
A bad choice of sloping pieces can make the sum infinite, so it is worth saying "for some decomposition".

## What I rederived

**Units and (3).** $\ell_k$, $N_k$, $M_k$ as in (2). $N_k/M_k^2=(f_k/(g_k|S_k|))^2\ge1$. The gain in bias is $\frac{h_1h_2}h(\bar f_1-\bar f_2)^2$ with $|\bar f_1-\bar f_2|\ge\frac h2$.

**Lemma 3.**

* *Case 1.* A bin $[-a,b]$ with $a,b\ge1$ exists, since $(0,\varepsilon)$ counts as an inside knot. From a ring knot $b$ to $b_0$ the drop is at least $s(b_0-b)-s\rho-2\gamma$, so the noise there is at least $s^2(b_0-b)-2s(s\rho+2\gamma)$, also if the bracket is negative. Further ring knots only add bias. The balance is $(a+b)(\frac14-\frac1{16})\ge\frac38$ against $C(\rho+\gamma)$. $C$ does not depend on $R$.
* *Case 2.* With $L=b_0+1$ the noise is $\frac{(sL+y-s)^2}L\ge s^2(b_0-1)+2sy$, twice the claimed term in $y$. So $y<\frac{s^2+1/3}s+o(1)<\frac52$ with room. Noise is counted up to $P$ from the left and from $P$ to the right, and the bias bins used on the two sides are disjoint. Nothing is counted twice.
* *Ring knot.* Let $D=b_0-c>0$. For $y=a_*=\gamma=0$
$$
\frac{(sc-z)^2}c+\frac{(sD+z)^2}D=s^2b_0+z^2\Bigl(\frac1c+\frac1D\Bigr).
$$
  So the extra is at least $\frac{z^2}{1+\rho}\ge\frac{s^2}4-o(1)$. **The claimed $\frac{s^2}{16}$ holds with a factor 4 to spare.** With $\gamma$, replace $z$ by $z-\gamma$ in the second square.
* *Step (ii).* The saving in noise is at least $\frac{sy}{2+a_*}-a_*$ and the bias rises by at most $4\cdot2^2a_*$. This gives $C_1>12\cdot17=204$.

**Lemma 4.** Two observations with (a) at distance $\delta<1$ would give $W(\tau'-)-W(\tau-)\ge\min(C_1\delta,M)>0$ and the reverse. The start uses only $\lambda\ge\frac12$, and the cap $M$ matters only after the start. The tube (a) to (c) is nonempty at $|t|=1$ and $|t|=1+\rho$.

**Lemma 5.** (6) is an identity for any $H_0$. The middle parts save at least $cd^3nf_k=cD_0^3\,nf_k\log n$ against noise $Cnf_k\log n$. If $\bar f_{B'}>16f_k$, the saving divided by the noise of $B'$ is at least $cdN_k/\log n\ge cd\log n$ in both subcases.
The third case uses only $\bar f_{Q_i}\le2f_k\le\frac12H_0$. One saving of the middle parts may pay for both outer parts, since each outer noise is a small fraction of it. $f$ enters outside $S_k$ only through $P(B')$, which is finite. So poles, jumps and empty regions do no harm.

**Lemma 6.** The bin containing $[2,R]$ cannot leave $S_k$, since it would contain a stretch of length $2d\ell_k$ in it. $|\text{height}-\text{chord}|\le2B_0+B_1+\frac{2A_1A_2}{A_1+A_2}$. With $A=\frac{R-2}2$ one needs $\frac{A^2}2-2A>2M+4+\frac{3R}4+B_1$, true for large $R$. The gain is strict, so all limiting minimizers are covered.

**Lemma 7.** Guards end inside their own $S_k$. Zones of blocks $2\sqrt u+1$ apart are disjoint, also across different $S_k$. The resampled piece meets at most one zone. $B_1$ depends only on $\lambda\in[1,2]$.

**Proposition 8, resampling a gap.** Let $j_-<i<j_+$ be decoupling for both data sets. Their shapes and blocks use common data. Their guards may reach into the gap (the end zone of $S_k$ belongs to it), and are required for both. So $\tau_{j_\pm}$ are knots of all minimizers of both problems, the loss is additive there, and the parts outside $[\tau_{j_-},\tau_{j_+}]$ are problems with equal data.
The tie rule (extreme count, then lexicographic) acts separately on the parts, so the chosen fits agree there. $f$ in the gap is irrelevant. There are at most $\sum M_k\le n/\log^2n$ blocks. The exceptional event costs $O(n\cdot n^2\cdot n^{-9/2})$. $\frac12=\frac16+\frac13$ in Hölder, and Schur's test gives $C\sum_jN_{k(j)}\le Cn\sum p_k$.

**Lemma 9.** End zones: $O(d)$ pieces of norm $C\sqrt{N_k}$, $N_k\le np_k/M_k$, and $d/\sqrt{\log n}\to0$. Others: $nq_k\le\log^3n$ gives $\log(2/q_k)\ge\log n-3\log\log n\ge\frac12\log n$, so $1+M_k\le C\log(2/q_k)$. The sum is a tail of (C) that loses each fixed $k$ eventually. Minkowski holds for countably many $k$.
For fixed $n$ the constants in (4) stay absolute once pieces of probability above $\frac12$ are halved.

**Lemma 2 and the table.** Short pieces, $|S|<e^{-2\Lambda_j-2j}$: $|S|\log(1/|S|)$ is increasing there, so $P(S)\log(2/q)\le Ce^{-\Lambda_j-2j}(1+\Lambda_j+j)$. Correct.
Zeros of $f'$ inside the support are simple for Beta, Gamma, lognormal, normal, logistic, Student and Cauchy (check $f'/f$). At a simple zero $p\asymp2^{-j}$ and $q\asymp2^{-5j}$. The exceptional shape parameters 1 and 2 give a finite nonzero limit of $f'$ or a boundary zero of power type.

## Numerical checks

One thread, a few seconds each, code in the scratch folder.

| Check | Result |
|---|---|
| Identity (6), 3000 random step functions | Relative error below $10^{-14}$ |
| (3), 20,000 random slopes in $\{1,2\}$ | All three inequalities hold, each nearly attained |
| Ring knot, $2\cdot10^7$ random cases | Smallest extra $0.0161$. Claimed $0.0039$, predicted $s^2/4=0.0156$ |
| Lemma 5, saving over noise, random $H_0$, $\bar f_{B'}$ up to $10^9f_k$, constant 4 in (5), $n=10^4$ to $10^{40}$ | Above 2 for $D_0=20$, above 18 for $D_0=40$. Fails for $D_0=5$, so "$D_0$ large" is needed |
| Sum (C) with explicit pieces: Beta pole ($0.1$), Gamma(6) at 0, normal, lognormal (tail, zero, mode), Student($0.3$) | Converges in all cases. $q_k\le p_k$ throughout |
| Tail $1/(x\log^ax)$, sum over $10^6$ shells | Grows for $a=1.8$ and $2$, settles for $a=2.5$ and $5$ |

*Lemma 3 against an adversary.* Exact shortest paths over about 500 candidate knots, $R=7$. Inside heights exactly $\min(C_1|t|,M)$ down to $|t|=10^{-8}$ or higher ones, ring knots anywhere in the allowed range, outer heights $-s|t|\pm\gamma$. Slopes 1 and 2 switched at random or chosen against the lemma. About 23,000 pairs of end knots per row.

| $C_1$ | $(\rho,\gamma)$ | $T$ not forced |
|---:|---|---:|
| 1 | the three pairs below | 45 to 65% of the pairs |
| 3, 205, 1000 | $(10^{-3},10^{-5})$, $(5\cdot10^{-3},5\cdot10^{-4})$, $(0.05,0.01)$ | 0 |

## Taken on trust

* The envelope (1.1), in particular the tube lemma behind it. I checked its hypothesis, that it is local, and how it is used.
* [D, Lemmas B, C, D] as given. I checked that they are quoted correctly and that their proofs cover the changed shape and the range $1\le\lambda\le2$.
* The Bernstein inequality for Poisson and binomial counts, Mecke's formula, Donsker's theorem, the Efron–Stein inequality.
* Sections 6 to 9, including the use of Lemma 7 and Proposition 8 for fixed $n$ and for window problems.

# Second pass

Rechecked after the repairs: only the passages listed here. Sections 6 to 8 go to the other referee. **All items are correct, and issues 1 to 9 are closed.** Two remarks on wording are at the end.
Several repairs follow proposals of the first pass (compact class, Lemma 2, the tail $1/(x\log^ax)$, the ring identity). For these this is a recheck by their author, not an independent reading.

| Item | Verdict |
|---|---|
| Section 2, compact class with knots at $\pm\infty$ | **Correct** |
| Section 2, example with $n=2$ | **Correct** |
| Lemma 5, unbounded bins | **Correct** |
| Section 1, flat part intrinsic, "for some decomposition" | **Correct** |
| Section 1, Lemma 2 on $\{f>0\}$ | **Correct** |
| Section 1, "exactly for $a>2$" | **Correct**, both directions |
| Section 1, row on Cantor sets | **Correct** |
| Section 3, order of constants | **Correct**, no circle |
| Section 3, step (i), ring knot | **Correct** |
| Lemmas 4 and 7, restated | **Correct** (remark 1) |
| Proposition 8, restated | **Correct** (remark 2) |

## What I rederived

**Compact class.** Let $c\ge1$ be the count, $h$ the length and $p$ the probability of an occupied bin.

* $h\to0$: $p\to0$ uniformly in the place, by absolute continuity of $F$, so $\frac c{nh}(\frac cn-2p)\to+\infty$ uniformly.
* $h\to\infty$: the modulus is at most $\frac c{nh}(\frac cn+2)\to0$.
* *Lower bound:* the term is negative only if $p>\frac1{2n}$, which forces $h\ge h_0(f,n)>0$. So each term is at least $-\frac{2c}{nh_0}$, and there are at most $N$ occupied bins.

So along bounded loss occupied bins do not collapse. Knots converge in $[-\infty,\infty]$ along a subsequence, each term converges, and the occupied counts do not change in the limit. Empty bins may collapse or escape at no cost.
Conversely, each member of the class is a limit of fits with bounded occupied bins and the same count: move the end at $\pm\infty$ to a large finite place, and shift knots at observations slightly. Hence minimizers exist and their extreme counts are $m^\pm$ as defined in [G]. This does not need $f\in L^2$. The set of minimizers with the extreme count is closed, so the lexicographic rule selects one.
Lemma 1 is not affected: in $J$ it uses only the finite knots, and at most one bin with first observation in $J$ starts before $J$.

**Example.** With $[0,1)$, $[1,r)$ the loss is $\frac12(\frac12-1.998)+\frac1{2(r-1)}\bigl(\frac12-2P[1,r)\bigr)$. The second term is positive and decreases to 0, so the limit is $-0.749$. One common bin has length above $5.5$ and gives $-0.1667$ at best. A grid search over fits with two occupied bins found nothing below $-0.749$, and for each finite $r$ something above it.

**Lemma 5.** With $H_0=0$ the middle parts still save $cd^3nf_k$, because that bound holds for every $H_0$. A bounded outer part falls under the first or second case. An unbounded one costs 0 before and after, occupied or not. If both are unbounded, only the middle parts change.

**Lemma 2.** If $f\ge0$ is $C^1$ near a point of $I$ with $f=0$, then $f'=0$ there. So interior zeros of $f$ are among the exceptional points, and between these points $f$ and $|f'|$ are bounded away from 0 on compact sets. Kinks and jumps (Laplace) count as exceptional points. All densities in the row are covered. At an end with finite nonzero limits $\Lambda_j$ is bounded and $P(E_j)\asymp2^{-j}$.

**Tail.** $f(2x)/f(x)=\frac12\bigl(\frac{\log x}{\log2x}\bigr)^a<\frac12$, so the end points of $S_k$ have ratio below 2, and $S_k$ contains at most one point $2^j$ in its interior. $\sqrt{P(E_j)}\le\sum_k\sqrt{P(S_k\cap E_j)}$. For $a>2$: $|f'|=\frac fx(1+\frac a{\log x})$, so $q_k\asymp xf\asymp p_k$. By (C) itself $\sum_{\rm sloping}\sqrt{p_k}<\infty$, since $\log(2/q_k)\ge\log2$.

**Cantor row.** $\sum_{S_k\subset G_i}\sqrt{p_k}\ge\sqrt{P(G_i)}\ge c\sqrt{|G_i|}$, and there are no flat pieces.

**Constants.** $R$ needs $M$ and $B_1$ only. $B_0$ covers $sR+\gamma$ and the strip beyond $R$ in the block. $D_0$ needs only the constant in (5). $K_0$ and $d_n>R$ are met for $n\ge n_0$. The claim that $C_1>204$ covers the errors in $a_*$ in step (i): for $y\le\frac52$ the noise loses at most $(s+y)^2a_*<7.6\,a_*$ and the bias at most $4(1+\rho)^2a_*$. Together this is below $12a_*\le0.06\,y<\frac s2y$.

**Ring knot.** The identity follows from $c+D=b_0$ and the cancellation of $\mp2sz$. With $z'=z-\gamma>0$ the second square is at least $\frac{(sD+z')^2}D$, with no error term. The first differs from $\frac{(sc-z')^2}c$ by at most $C(y+\gamma+a_*)$, since $c\ge1$ and $z\le M+1+s(1+\rho)<M+2$.
So the extra is at least $\frac{s^2}4-O(\sigma)$, once $y,a_*\le C\sigma$ is known. The text derives that first, in the right order. The bias on this side needs only $b[0,1+\rho]+b[1+\rho,b_0]-C(a_*+\rho)$, as before.

**Lemma 7, Proposition 8.** For fixed $n$ an event of Poisson probability $\pi$ has probability at most $C\sqrt n\,\pi$. Finitely many good intervals: $q_k=M_k^3/n>n^{-1}\log^3n$. If $j\in A_i$, no block strictly between $i$ and $j$ is decoupling for both data sets, also if $A_i$ extends to an end of $\mathcal J$. Two gaps on the same side of $j$ have different distances.

## Remarks (wording only)

1. *Lemma 7, fixed $n$.* The factor $O(\sqrt n)$ is clear for one data set. For two data sets "resampled" has no meaning yet at fixed $n$. Restrict the sentence to one data set, or define the copy.
2. *Proposition 8.* At distance 0 there are three blocks $i$, namely $j$ and its two neighbours, not two. This changes nothing.

## Numerical checks

| Check | Result |
|---|---|
| Ring identity, $2\cdot10^5$ random cases, $D$ down to $10^{-9}$ | Relative error below $10^{-14}$ |
| Noise from $P$ over $c$ to $b_0$ minus $s^2b_0$, $2\cdot10^6$ cases with $\rho\le10^{-2}$, $\gamma,y\le10^{-3}$ | At least $0.01556$. Needed $\frac{s^2}{16}=0.0039$ |
| Example, grid over the bin ends | $-0.749$ only at $r=\infty$. Common bin $-0.16666$ |
