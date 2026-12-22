# Referee report: variance-h1.md

Scope: the whole note. [V], [D], [L], [H] as there. Written by a fresh reader, not an author of any of these notes.

**Outcome.** No fatal error. **Theorem 1 is correct. Theorem 2 is correct.** Corollaries 3 and 5 are correct. Corollary 4 has one wrong step: its hypotheses do not give $f\in H^1$ (issue 1). Adding "$f$ absolutely continuous" repairs it.
The other issues are minor. Issues 2 and 3 need a changed sentence each, because a limit or an order of constants is not right as written.

## Verdicts

| Item | Verdict |
|---|---|
| Good points, $\mathcal G_n$ closed, (1), (2), (4) | Correct |
| Envelope with the oscillation, (5), (6), rules for $\mu_n$ | Correct |
| (3) | Correct |
| Lemma 1 | Correct. $C_1$ does not depend on $R$ |
| Lemma 2 | Correct, also for bins of any length and for problems on subintervals |
| Lemma 3 | Correct |
| Lemma 4 | Correct in the Poisson model |
| Lemma 5 | Correct, also given $\nu_a$, after issue 2 |
| Section 5, gaps | Correct. One case is not mentioned (issue 4) |
| Lemma 6(a), 6(b) | Correct. Gaps of very different sizes do no harm |
| **Theorem 2**, variance, normal limit, both models | **Correct** |
| Theorem 2, upper bound without (R) | Correct |
| **Theorem 1**, both models, $m^-$ and $m^+$ | **Correct**, after issue 3 |
| Remark after section 7 (any density on $\mathbb R$) | Correct as far as I can see (issue 8) |
| Corollary 3 | Correct |
| **Corollary 4** | **Gap in the hypotheses** (issue 1). Correct for absolutely continuous $f$, in particular in the Cantor example as intended |
| Corollary 5 | Correct |
| Section 9, example | In $H^1$, violates (R). Proof that $I_k$ is bad is incomplete (issue 5), the claim is true. The $C^\infty$ version needs another period (issue 6) |
| Section 9, "obstacle, not counterexample" | Right. Nothing there contradicts the target, and nothing proves it |
| Results table, "open" entries | Fair |

## Issues

**1. Gap, easy. Corollary 4, "So $f\in H^1$".** This does not follow. A continuous $f$ that is $C^1$ off a null set $Z$ with bounded $f'$ need not be absolutely continuous.
*Counterexample to the step:* $f(x)=x+\mathfrak c(x)$, $\mathfrak c$ the ternary Cantor function. $\int f=1$, $f\ge0$, $f'=1$ off $Z$, so both conditions hold with $\omega=0$, $A=1$. But $f\notin H^1$. The bound of $E_Q$ then says nothing about $\operatorname{osc}_Q f$, and (3) fails as a route to (R).
*Repair:* assume $f$ absolutely continuous (or $f\in H^1$, or $f(x)=f(0)+\int_0^xf'$). Nothing else changes. All examples listed after the corollary are of this kind if "$|f'|\asymp\delta^a$" is read as $f=c+\int f'$. Say so.
*Optional:* for continuous $f$ of bounded variation, use the variation $V_Q$ in place of $\int_Q|f'|$ in [H, (1)]. This gives $\mu_n(Q)\le C[P(Q)+F^{2/3}n^{1/3}w^{4/3}V_Q^{2/3}]$, and by Hölder
$$
\sum_Q\mu_n(Q)\le o(1)+C_f\,n^{1/3}\max_Qw_Q\,\Bigl(\sum_Qw_Q\Bigr)^{1/3}\operatorname{Var}(f)^{2/3} .
$$
So Corollary 3 also holds for continuous $f$ of bounded variation with $f'\ne0$ a.e., if Theorem 2 is stated for continuous $f$ (sections 2 to 6 use $H^1$ only through continuity, (7) and (3)). The counterexample above is then covered, since its runs have length at most $C(\Lambda/n)^{1/3}$ and the factor $\Lambda^{1/3}$ is beaten by $(\sum w_Q)^{1/3}$.

**2. Minor. Section 4, cells, (8) and Lemma 5.** The intervals on which $f,f'|_G$ vary "by a factor close to one" are *fixed*. Then a window has length $L\ell_c$, which is $L(1\pm\theta)$ units $\ell_a$ with $\theta$ fixed. So (8) with $1+o(1)$, and the limits $a_L,v_L$ in Lemma 5, hold only up to an error that depends on $\theta$.
*Repair:* let the intervals have length $h_n\to0$ with $h_nn^{1/3}\to\infty$. Since $f$ and $f'|_G$ are uniformly continuous on $G$, the factor is $1+o(1)$ uniformly, and incomplete cells at the interval ends have total length $O(n^{-1/3}/h_n)=o(1)$. Nothing else changes.

**3. Minor, order of constants. Section 7 (ii), "with another $B_1$".** $R$ was chosen after $B_1$ (Lemma 2 needs $2B_0+B_1+2\min(A_1,A_2)<\frac14A_1A_2$). If section 7 enlarges $B_1$ later, the blocks of $\Omega_a$ satisfy $S_x$ only with the larger $B_1$, and Lemma 2 may fail for the old $R$.
*Repair:* choose $B_1$ once, at its place in the order of [V], so large that guards with slope $\frac1{16}$ hold with probability near one. This also serves slope 1. $B_1$ depends only on the rate bound $\frac12\le\lambda\le2$, so there is no circle. Choose $D_0$ for slope $\frac1{16}$ as well.
The full order is then: $s,M$; $C_1$; $B_1$ (slope $\frac1{16}$); $R$; $B_0$; $\rho,\gamma$; $\eta$; $p$; $D_0$; $n_0$. It is consistent, and all are absolute, so the definition of a good point is legitimate.

**4. Minor. Section 5, "its block meets $J_x$, or the next window".** The next element after $\Gamma$ may be a chosen block $J_{x''}$, and then a good $x'\in\Gamma$ may have been rejected because its larger block passes *over* $J_{x''}$ and leaves $U$. This case is not covered by the sentence.
*Repair:* then $x''$ and a point of the next window lie within $(R+2)\ell'$ of $x'$. By Lemma 3, used from the point with the smaller slope, $\ell''\ge c_R\ell'$, so $x'$ is within $C_R\ell''$ of $x''$. This is the right zone of $\Gamma$, as claimed. ($U$ cannot be left at $0$ or $1$, since blocks of good points lie in $[0,1]$.)
Also say that Lemma 3 is applied with the smaller of the two slopes as $\beta$ in both cases. For $|\beta'|<|\beta|$ this gives $\ell'\le C_R\ell$.

**5. Minor. Section 9, proof that all of $I_k$ is bad.** "(2) at distance $d_n\ell$" is outside $I_k$ if $d_n\ell>\frac12|I_k|$, and "(2) at distance $p_k$ fails" uses $p_k\le\ell$.
*Repair, covering all $\beta$:* $|\beta|\ell=(f(x)/(n\ell))^{1/2}$ by (1).

* $f$ is Lipschitz with constant $c$, so (2) at distance $\ell$ gives $|\beta|\le2c$, hence $\ell\ge(f/(4nc^2))^{1/3}\ge p_k$ for $k\ge k_0(f)$.
* Within distance $p_k$ of $x$ in $I_k$, $f$ takes two values that differ by at least $cp_k/4$ from each other. (2) there gives $cp_k/8\le|\beta|p_k+\eta|\beta|\ell\le2|\beta|\ell$. So $\ell\le C_f4^kn_k^{-1/3}$, and $d_n\ell\le\frac12|I_k|$ for $n_k$ large.
* So (2) may be used at distance $d_n\ell$ inside $I_k$: $(1-\eta)|\beta|d_n\ell\le cp_k$. For large $n$ this contradicts $|\beta|\ell\ge cp_k/16$.

**6. Minor. Section 9, version in $C^\infty$.** With amplitudes $a_k$ in place of $c$ the period cannot stay $2^{-k}n_k^{-1/3}$: smoothness forces $a_k\ll p_k^j$ for all $j$, so $a_k$ would depend on $n_k$, and at $n_k$ the slope would not be seen at all.
*Repair:* choose $p_k$ first, then $a_k=p_k^k$, then $n_k$ from $p_k=2^{-k}(n_ka_k^2)^{-1/3}$. Then $I_k$ has $4^{-k}/p_k$ local units, fine intervals have length at most $C8^kp_k$, and $\mu_{n_k}(I_k)\ge c\,32^{-k}/p_k\to\infty$ for $p_k$ small. The conclusion stands.
Also start with $k\ge2$. For $k\ge1$ the $I_k$ fill $[0,1]$ and "elsewhere" is empty.

**7. Minor. Theorem 1, second sentence.** "$\operatorname{Var}m\ge cn$ for every non-uniform $f$" needs $n\ge n_0(f)$ and $c=c_f$, since $\operatorname{Var}m=0$ for fixed sample size $1$.

**8. Minor. Remark after section 7.** Two lines are missing for densities on $\mathbb R$: (7) is then meant for almost every $y$, which suffices since $f$ enters only under integrals. Limiting minimizers are taken in the compact class of [V, section 2], and an unbounded bin over $[2,R]$ falls under "Longer" in Lemma 2 with $H_0=0$. With them the proof goes through: after Lemma 2 everything happens within $d_n\ell$ of $G$, where $f$ is bounded by (7), and off $\Xi$ one uses $m\le N$ only.
I would promote the remark to the theorem.

**9. Minor, simplification. Lemma 6(b), item (i) for $T$.** The parenthesis on "the part not containing $i$" is not needed. If a term changes, one of the two data sets has $m_j\ne\hat m_j$, and each data set alone has the law of the sample. So Lemma 6(a) bounds the probability by $2Ce^{-ch_j^{1/4}}$, wherever $i$ is.

**10. Minor. Corollary 5, end intervals.** An end interval of length $w_n$ may contain many whole runs. The estimate is still right, because $\sum_Qw_Q^{5/3}E_Q^{1/3}\le(\sum w_Q^{5/2})^{2/3}(\sum E_Q)^{1/3}\le w_n^{5/3}(\int f'^2)^{1/3}$. Say so.

## Priorities of the author

**Lemma 5.** *Costs.* The bias of a chain is the squared distance to a space of step functions, so an error $o(1)$ in $\varphi$ changes it by $o(1)$ for any number of bins. *Counts.* The upper bound holds for every $f$. A robust crossing at an observation in $G$ lies in a bin that meets $G$, and there [L, (6.1)] holds for every cut from **one** point of $G$. Crossings outside $G$ are counted by $S_{I_a\setminus G}$. Its scaled mean tends to zero by [H, (2)] or [L, Proposition 9]:
the set is deterministic, dyadic leaves of depth $\le j_0$ see a share at most $2^{j_0}\vartheta_n$ of it, and deeper leaves contribute $O(2^{-j_0/4})$.
*Given $\nu_a$.* The density of the data in one half is $\Pr(N_2=\nu-k)/\Pr(N_1+N_2=\nu)\le C\,e^{CB^2/L}$ for $|\nu-nP|\le B\sqrt{N_a}$. Each error variable is a product or sum of variables that live on one half, so Hölder suffices. The limit path is a bridge plus a linear drift bounded by $B$.
(5) of [D] concerns the noise only, so it holds for any bias, and the minimizer and $W-u$ do not see the drift. Hence one limit law for every $\nu$, and uniformity follows along arbitrary sequences of windows and $\nu$. Almost every bridge is allowed, because the exceptional null set of Brownian paths is invariant under drift.

**Lemma 6(b).** $\frac12=\frac16+\frac13$. With $w_{ij}=e^{-c'|i-j|^{1/4}}$, $\sum_i(\sum_jw_{ij}M_j)^2\le(\sup_i\sum_jw_{ij})(\sup_j\sum_iw_{ij})\sum_jM_j^2$. Both suprema are absolute, since at most four pieces have a given number of blocks between them and $j$. The sizes $M_j$ do not enter. The only other term is $+1$ per gap, and there are $o(n)$ gaps.

**Section 5.** The middle part of a gap has no good point, so it lies in one bad run. Two gaps have the centre of a block (or a window) between them, so their runs differ. Correct with issue 4.

**Section 7.** $\Omega_a$ uses the data in $K_a$ nowhere, neither directly nor through $\nu_a$ or $\mathbf 1_{C_a}$. The set of kept windows is measurable with respect to the data outside the cores, all $\nu_b$, all $\mathbf 1_{C_b}$ and the data in cores with $C_b^c$. Given these the cores with $C_b$ are independent, and revealing those that are not kept changes nothing for the others. This $\sigma$-field determines $N$, so the conditional law is the same in both models.
(i): the omitted increments are at most $(\frac{1.1s'}L+1)\frac{L'}{16}$, and $s'\ge\frac{L'}5$ gives $\frac5{16}s'+o_L(1)s'\le\frac{s'}2$. (ii): the same count, $\frac1{16}+\frac5{16}<\frac12$. The step from (10) to one window only needs $\Pr(C_a\mid\mathcal G_a)\le1$. For fixed $n$ the density ratio is right.

**Lemma 1.** I replaced every bias in the proof of [V, Lemma 3] by $b_0$ at a total cost $C_R\eta'$. Then all errors proportional to $a_*$ in step (i) refer to $\varphi=\pm t$, and $R$ does not appear in them. In step (ii) no error $C_R\eta'$ may be used, since the gain is only proportional to $y$. The note uses the exact comparison instead: $b[0,b']\le b[t,b']+t\sup(\varphi-\bar\varphi)^2$, and $(2+2\eta')^2a_*\le16a_*$. If the last inside knot is at $t<0$ the bias falls. So $C_1>204$ is enough and independent of $R$.

## Other attacks

| Attack | Outcome |
|---|---|
| $f$ with zeros, Theorem 1 | Harmless. $f\ge f_0$ on $G$, and $f\asymp f(x)$ within $d_n\ell$ |
| $f'=0$ on a set of positive measure without intervals | Harmless. Long bins are excluded by an interval $D$ within $d_n\ell$ of $x$ alone. Guards see only the rate |
| $m^-$, $m^+$, ties | Every limiting minimizer has the forced knots, so the set of minimizers is a product and the extreme counts add. The rule "extreme count, then lexicographic" acts on each factor. Lemma 5 bounds the count of every minimizer from both sides |
| Closedness of $\mathcal G_n$ | $N\ge\log^4n$ bounds $\lvert\beta\rvert$ above, the distance condition bounds it below, both together bound $f(x)$ below. So the admissible pairs are compact |
| Windows whose neighbourhood is irregular | Guards, truncation at the $\sqrt u$-th block and $n^{-60}$ need only $f\le2f(x)$ |
| $T$ for fixed $n$, order of $x_0,G,\epsilon$ | Fix $G_0$ and a density point $x_0$ of it, then take $G\supset G_0$. $C(x_0)$ does not change. Correct |
| (3) | With $V\le(wE_Q)^{1/2}$ and $q\le Fw$: $n^{1/3}(wqV)^{2/3}\le F^{2/3}(nw^5E_Q)^{1/3}$ |
| Exponent in Corollary 5 | $\frac13-\frac{b}{3+2b}(\frac23+2a)=\frac{1-2ab}{3+2b}$. End intervals: worst case $b=1$, exponent $-\frac15$ |
| Corollary 4, Cantor set | $\Lambda^{1/3}\lvert[0,1]\setminus\mathcal G_n\rvert$ is a negative power of $n$ times logarithms. (C) of [V] fails, since $\sum\sqrt{\lvert G_i\rvert}=\sum(2/\sqrt3)^k=\infty$ |
| Corollary 5 against Corollary 4 | Neither contains the other. $f'=c(x-\frac12)^2$ has $a=\frac12$ and is not in Corollary 5, but in Corollary 4 |
| Is the example of section 9 a counterexample? | No. It shows that the bound $n\mu_n(Q)$ is unbounded relative to $n$, not that the variance is. Theorem 1 holds for it, and $P(I_k)\to0$ |

## Numerical checks

Own programs, one thread, about 20 seconds in all, in the scratch folder.

* **Lemma 1.** Exact shortest paths, $R=8$, about 280 candidate knots, 60 paths per row, errors $e$: sine, random switching, a jump of size $2\eta'$ against the slope at $0$. $T$ was forced from every tested start to every end for $C_1=1,30,300$ and $\eta'=0,\,0.01,\,0.05$. For $\eta'=0.3$ it failed in 20 of 60 cases for each $C_1$.
* **(R), relaxed constants** ($\eta=0.3$, $R=1$, $d_n=3$, $N\ge5$, slope $f'(x)$ only), grid of $1.6\cdot10^6$ cells, $\sum\mu_n(Q)$ over a greedy fine partition:

| $f'$ | $n=10^7$ | $10^9$ | $10^{11}$ |
|---|---:|---:|---:|
| $\sin6\pi x$ (Corollary 5, $a=b=1$) | 2.04 | 0.88 | 0.35 |
| $\pm1$, random sign on each Cantor gap (Corollary 4) | 3.83 | 2.49 | 1.22 |
| $\pm4\delta$, Cantor set of ratio $\frac15$ (Lipschitz, $a=0.57$) | 3.87 | 2.11 | 1.13 |

  The first row falls like $n^{-0.2}$, the exponent $\frac{1-2ab}{3+2b}=-\frac15$. $\sum\mu_n$ stays below the sum in (11), as in (3).
  With $\eta=0.02$, $d_n=\log n$, $N\ge\log^4n$ the sums do **not** yet fall for $n\le10^{12}$. So (R) is an asymptotic condition with no meaning at practical $n$. This does not affect the theorem, but a paper should not suggest otherwise.
* **Section 9.** $c=\frac12$, $k=1,2,3$, $n=10^9,10^{12},10^{15}$: no $n$-good point among 400 per case, for all $\beta$ on a fine logarithmic grid. The best ratio of the two sides of (2), without the factor $\eta$, was at least $0.99$ against $\eta=0.02$.

## Rederived, and taken on trust

**Rederived:** units, (2), (4). (5), (6), (3), monotonicity and subadditivity of $\mu_n$. Lemmas 1 to 4, including both cases of $s$ in Lemma 3 and the three outer cases of [V, Lemma 5] for an interval $D$ around a good point. Sections 4 to 7 completely, given the quoted results. Corollaries 3 to 5. The example of section 9.

**Hypotheses of quoted results, checked:** [V, Lemma 3], [V, Lemma 5], [V, Lemma 6], [V, Lemma 7] (used only through their proofs, which I redid in the new setting). [H, section 1]: the variation enters only through the two bounds named in the note. [L, (6.1)] and Q2: need one point of $G$ per bin and a bin shorter than a fixed $h$. [H, (2)]: deterministic set, supremum outside the probability. [D, (5)]: noise only.

**On trust:** the tube lemma and leaf sums, [H, (2)] and [L, Proposition 9] themselves, Corollary 4 and Theorem 3 of mean-constant.md, existence and positivity of $v$ and (3) of [D], the probability of the shape ([D, Lemma B]), Bernstein, Donsker and Efron–Stein inequalities. The heuristic part and the simulation table of section 9 were read, not repeated.

## For a paper

The cleanest statement is **Theorem 1**: $\liminf\operatorname{Var}(m)/n\ge v\,P\{f'\ne0\}$ for every density in $H^1[0,1]$, with no further condition. Next to it, give the matching limit and the normal law only for a class one can check at sight, such as $f'$ Lipschitz with $|\{|f'|\le s\}|=O(s^a)$, $a>\frac12$, and leave (R) to the proof.

# Second reading

Reread: every passage listed in section 11 of the repaired note, sections 4 and 7 in full, and the setting of [general-densities.md](../notes/general-densities.md) for densities on $\mathbb R$. Issue numbers above refer to the first version.

**Outcome.** All repairs are correct, issues 1 to 10 are closed. **Theorem 1 for every density on $\mathbb R$ is correct.** The remark on continuous densities of bounded variation is correct. Four small points of wording remain (S1 to S4). None changes a statement.

## Verdicts

| Item | Verdict |
|---|---|
| Theorem 1, every density on $\mathbb R$, $m^-$ and $m^+$, both models | **Correct** |
| $\mathcal D$: independent of the version, measurable, $P(\mathcal D)=P\{f'\ne0\}$ for the classes listed | Correct |
| Section 4, construction of $G$, (7) with the essential supremum, $h_n$, (8) | Correct (S1) |
| Section 7, "What is used of $f$" | Correct (S2, S3) |
| Section 3, one $B_1$ and one $D_0$ for slope $\frac1{16}$, and (ii) in section 7 | Correct, no circle |
| Section 5, "Gaps" | Correct, all cases covered |
| Lemma 6(b), item (i) | Correct |
| Corollary 4 with absolute continuity, Corollary 5 with many runs in an end interval | Correct |
| Remark, continuous $f$ of bounded variation, and $x+\mathfrak c(x)$ | Correct |
| Section 9, new example, both versions | **Correct**. The author's order of steps is the right one |

## Theorem 1 as a new claim

**What is minimized if $f\notin L^2$.** $\int H^2-2\int Hf$. A bin with $c\ge1$ observations, length $h$, probability $p$ contributes $\frac c{nh}(\frac cn-2p)$, which is finite for every $f\in L^1$. It is negative only if $p>\frac1{2n}$ (in the Poisson model as well, since heights are $c/(nh)$), and then $h\ge h_0(f,n)>0$ by uniform continuity of the distribution function.
So the infimum is finite for every sample, also at poles. The contribution tends to $+\infty$ as $h\to0$ and to $0$ as $h\to\infty$, so occupied bins do not collapse, two occupied bins stay two, and limits exist in the class with knots in $[-\infty,\infty]$. Conversely every member of that class is a limit of fits with bounded occupied bins and the same count. So $m^\pm$ are well defined and are the extreme counts of limiting minimizers.

**Costs.** On a part $E$ of a bin of height $H_0$ the change is $\frac{W(E)^2}{|E|}-n^2|E|(H_0-\bar f_E)^2$. I rederived this from the reduced loss. The terms with $\int_Ef^2$ never appear, only $P(E)$ does. Checked numerically for a density $\asymp|x|^{-3/4}$ with the pole inside the bin: relative error below $10^{-15}$.
So "Longer" in Lemma 2 is right for a bin that reaches into a pole, an empty region or infinity. An unbounded bin has $H_0=0$, its bounded parts follow the same formula, and its unbounded part does not change, occupied or not.

**Locality.** I went through section 7 line by line. Outside the $d_n\ell$-neighbourhood of $G$ the proof uses only that (a) minimizers exist, (b) $\Pr(\Xi)\le Cn^{-9}$, which is Bernstein's inequality on quantile intervals and needs a continuous $F$, (c) costs are additive over bins, also for the half-line problems between forced knots, and (d) at most $N$ bins are occupied. No bound on $\mathbb Em$ and no tail condition enters.

**$\mathcal D$.** Averages over $[x,x+r]$ and $[x-r,x]$ recover the two numbers in (0): their mean tends to $f(x)$, and their difference divided by $r$ tends to $f'(x)$. Then $\{x:\operatorname{ess\,sup}_{0<|y-x|\le h}|\dots|/|y-x|>c\}$ is measurable by Tonelli. So $\mathcal D$ is a Borel set up to a null set, and Egorov, Lusin and inner regularity give $G$.
If $f$ is differentiable at $x$, (0) holds at $x$ with the same two numbers. So on the set of differentiability $\mathcal D$ is exactly $\{f'\ne0\}$: there $f(x)>0$, as $x$ would otherwise be a minimum. This covers $W^{1,1}_{loc}$, locally bounded variation with jumps and singular parts, and (T). Step densities have $P(\mathcal D)=0$.

**Fixed $n$.** The bound on $\Pr(\Xi)$ holds directly. $\mathcal G'$ determines $N$. The only comparison of models is for the data in $\Lambda_a$, where $nP(\Lambda_a)=O(n^{2/3}\log n)$ and the density ratio is $1+o(1)$. Nothing about the rest of the line is needed.

**Is it meaningful for heavy tails?** Yes. $m\le N$, so $\operatorname{Var}m\le n^2$, or $n^2+n$ in the Poisson model, for every density. The theorem says nothing from above: for heavy tails $\operatorname{Var}m/n$ may be unbounded for all that is proved here. It is empty exactly if $P(\mathcal D)=0$.

**$m^-$ and $m^+$.** As before. Every limiting minimizer has the forced knots, so extreme counts add, also with half-lines as outer pieces.

## The repairs

* *Constants.* $B_1$ depends only on the rate bounds $\frac12,2$ and the slope $\frac1{16}$, and precedes $R$. In (ii) the same $B_1$ occurs in the actual guards, in $\Omega_a$ and, by (i), in $S_x$. $\frac1{16}+\frac5{16}<\frac12$, and $\frac12+\frac5{16}<1$. $D_0$ comes after everything it depends on.
* *Gaps.* If the block of $x'$ passes over $J_{x''}$, then $|x''-x'|\le(R+2)\ell'$. For $|\beta''|\ge|\beta'|$ use Lemma 3 from $x'$, for $|\beta''|<|\beta'|$ already $\ell''\ge0.9\,\ell'$. Both give the right zone.
* *$h_n$.* There are $O(1/h_n)$ incomplete cells, each of length $O_{G,L}(n^{-1/3})$. (8) and "length $L(1+o(1))$ in the units of each of its points in $G$" follow.
* *Section 9.* Step 1: $\ell<p_k$ would give $|\beta|\le2a_k$ from points in $I_k$ alone, hence $\ell\ge\frac12 2^kp_k\ge p_k$. In the $C^\infty$ version my own step used a global Lipschitz constant, which is not available there. The author is right to avoid it. Step 2: $\ell\le Cp_k^{-2}a_k^{-2}/n_k=C8^kp_k$. Step 3 needs $k16^kp_k\log(1/p_k)\to0$, which "very fast" allows.
  $f$ is within $Ca_kp_k$ of a constant on $I_k$ also with the cutoff, by partial integration, since $\chi_k$ has bounded variation. $f\in C^\infty$ at $0$, since the $j$-th derivatives on $I_k$ are $O_j(p_k^{k-j})$. $\mu_{n_k}(I_k')\ge c\,4^{-k}/(8^kp_k)=c\,32^{-k}/p_k$. $f'\ne0$ a.e. holds in both versions.
  *Numerically,* in units of $p_k$, $k=2,\dots,6$, both versions, all $\beta$ on a logarithmic grid: the best ratio of the two sides of (2), without $\eta$, was at least $0.998$, so no point is good.
* *Bounded variation.* $n^{4/3}(wqV)^{2/3}/n=n^{1/3}(wqV)^{2/3}\le F^{2/3}n^{1/3}w^{4/3}V^{2/3}$, and Hölder with exponents $3,\frac32$. For continuous $f$ the variations of disjoint runs add up to at most $\operatorname{Var}(f)$. Oscillation is at most variation, so the cells of [H, section 1] are fine. $\mathcal G_n$ is closed by continuity, and almost every $x$ is good because $f'\ne0$ exists there and $f>0$.
  For $x+\mathfrak c(x)$: $w\le C(\Lambda/n)^{1/3}$ and $\sum w_Q\le C(\Lambda/n)^{(1-\log_32)/3}$, so $\sum\mu_n\to0$ like $n^{-0.04}$ up to logarithms. With relaxed constants I find $\sum\mu_n=15.0,\,9.7,\,7.9$ at $n=10^6,\,10^9,\,10^{11}$, a slow fall as predicted. So $\operatorname{Var}m\sim vn$ although half of the variation of $f$ is singular.

## Remaining points, all minor

**S1. Section 4, "Every point $y\in I_a$ is $n$-good".** If $f$ is only a class of functions, $f(y)$ is not defined at a point $y\notin\mathcal D$. *Repair:* for $y\in I_a$ use the number $f(x_a)+f'(x_a)(y-x_a)$ in (1) and (2). Then the line after it holds for every $y$. Only centres of blocks need it.

**S2. Section 1, good points on $\mathbb R$.** The definition is written for $[0,1]$. For Theorem 1 say once: (2) for almost every $y\in\mathbb R$, no condition on the distance from an end. Also say that Theorem 1 holds under both conventions for a density on $[0,1]$, partitions of $[0,1]$ or of $\mathbb R$, since the proof is local.

**S3. Section 7, "Lemma 3 is not used".** The proof of Lemma 4 quotes it. Add: for blocks of one window all lengths are equal, so the $\lceil\sqrt u\,\rceil$-th neighbour is at distance at least $c\sqrt u$ without Lemma 3.

**S4. Wording.** (a) Section 9, step 2: take the two values of $f$ on one side of $x$ inside $I_k'$, so that the two places are at most $p_k$ apart. (b) Section 1, "With the constants of the proof": my computation used much milder constants ($\eta=0.02$, $R=8$, $d_n=\log n$). With those of the proof it is worse.

## On trust in this pass

As before, and in addition the passage from fits to the compact class in [variance-general-referee-a.md](variance-general-referee-a.md), whose argument I reread and agree with.

## For a paper, updated

**Theorem 1 in the new form is the cleanest statement:** for every density $f$ on $\mathbb R$ that is differentiable almost everywhere on $\{f>0\}$, $\liminf\operatorname{Var}(m^\pm)/n\ge v\,P\{f'\ne0\}$, without any condition on tails, zeros, poles or jumps. State it with $f'$ in the usual sense and put the set $\mathcal D$ into a remark.
