# Ratio one without hypothesis on the paper's grid

**Superseded by [ratio-one-general.md](../ratio-one-general.md).** Kept because a referee report refers to it.

**Status.** Written by an AI agent. Not refereed, no human has read it, nothing is in Lean. Marks: **[P]** proved here, **[Q]** quoted, **[H]** heuristic.
**Result.** Theorem 2 of [sample-to-limit.md](sample-to-limit.md) (STL) holds with the exponent $\frac{17}5$ in place of $\frac{28}5$. For kernel pilots with $b\asymp n^{-1/5}$ this covers all $T\ll G\le n^{22/51-\epsilon}$, and $\frac{22}{51}=0.431>\frac5{12}$. **So the paper's grid size $G\asymp n^{5/12}$ is covered, with a margin $n^{-1/20}$, for $f$ as below.** The normal density of the paper is not covered: it has $f'(0)=0$ and tails.
**Only step 5 of STL changes.** Two changes, both elementary: the near-tie set of one site is counted through a lower envelope, which replaces the union over $(\lambda\ell')^2$ pairs by $4\lambda\ell'$ pieces, and long neighbouring bins are excluded at the scale $A_1w$ instead of $A_1\lambda^{-1/5}$.

Notation of STL: $T=n^{1/3}$, $\lambda=G/T$, $w=\lambda^{-2/5}$, $J=Tw^{-1/2}$, natural units, windows $W_j$ of natural length $2R$, problems A (sample, target $g$) and B (Gaussian path $\tilde Y$, linear target with slope $s=S_j$), the error $\varepsilon$ of (6.1) there.

## 1. What is quoted from STL

All [Q], from STL as it stands (it is being refereed, so any repair there applies here):
* **(Q1)** Lemma 1 and the bound on long bins, Corollary 3 (windows), Lemma 4 (the pilot does not see the window), steps 1, 2 and 6 of section 6.
* **(Q2)** Lemma 2, including the count of visited cells: dyadic cells of natural length $c_0Yw$ that contain a knot number at most $\mathcal K S\{(Yw)^{-1/2}Y^{1/8}+(\log\lambda)^2\}$ on an interval of natural length $S$, $\mathbb E\mathcal K^r\le C_r$, for A and for B. (For B: it is the Gaussian lattice with variances within a factor $1+O(R/T)$ and a target of bounded slope. STL states Lemma 2 for the Gaussian lattice and for all bounded target slopes. Its proof applies.)
* **(Q3)** The bound (6.1): on an event of probability tending to one, $|{\rm cost}_A-{\rm cost}_B|\le\varepsilon$ up to a common constant for all chains that are minimizers of A or B, with $\varepsilon\le C_R\mathcal K\{\omega+\frac{\log n}T+\lambda^{6/5}\frac{(\log n)^2}{T^2}\}$ at price $0$.
* **(Q4)** Given $S_j$ and the inside of the window, after the decoupling of Lemma 4, $\tilde Y$ at the grid points is Gaussian with independent increments of variance between $c/\lambda$ and $C/\lambda$.

## 2. The theorem

$f$ is a density on $[0,1]$, $f\in C^{1,1}$, $\inf f>0$, $\inf|f'|>0$. The pilot is as in STL, section 2, with oscillation $\omega$ of $g'$ on windows, and $\omega\le\omega_n$ with probability tending to one for deterministic $\omega_n$.

**Theorem [P, given (Q1) to (Q4)].** Let $\lambda\to\infty$,
$$\lambda^{17/5}\Bigl(\frac{\log n}T+\omega_n\Bigr)\to0,\qquad\lambda^{1/2}\sup_{[\zeta,1-\zeta]}|g'-f'|\to0\ \text{in probability for each }\zeta>0 .$$
Then $m_g/m_f\to1$ in probability, for all minimizers at once.

*Kernel pilots.* For the reflected Gaussian kernel with deterministic $b\asymp n^{-1/5}$: $\omega_n\le C(\log n)^{1/2}/T$ (STL, section 2), and the slope error is $O_P(n^{-1/5}(\log n)^{1/2})$ on $[\zeta,1-\zeta]$ (bias $O(b)$ as $f'$ is Lipschitz, noise $(nb^3)^{-1/2}$ up to the logarithm of a supremum). The first condition is $\lambda^{17/5}\log n=o(T)$, that is $G\le n^{1/3+5/51-\epsilon}=n^{22/51-\epsilon}$. The second is weaker. At $G=n^{5/12}$, $\lambda^{17/5}/T=n^{17/60-20/60}=n^{-1/20}$.
A dyadic bandwidth from the data with $\hat b/b_n$ tight is covered as in STL.

## 3. Proof: the new step 5

Fix a window, $R$, $A_1\ge1$, and put $\ell'=A_1w$. Let $\varepsilon_0$ be deterministic.

**(a) Knots next to long bins [P].** In one fit, distinct bins longer than $\ell'$ have left ends at distance more than $\ell'$, so these ends lie in distinct dyadic cells of length in $[\ell'/4,\ell'/2]$, which are visited. By (Q2) with $Y\asymp A_1/c_0$ their number is at most $2\mathcal K R\{C w^{-1/2}A_1^{-3/8}+(\log\lambda)^2\}$. So the knots of $K_A$ or $K_B$ next to a bin of their own fit longer than $\ell'$ number at most $C\mathcal KR\,w^{-1/2}\{A_1^{-3/8}+w^{1/2}(\log\lambda)^2\}$.

**(b) The near tie at one site [Q, STL step 5].** Let $p_0\in K_A\triangle K_B$ with both bins at $p_0$ in its own fit at most $\ell'$ long, and let $\varepsilon\le\varepsilon_0$. Let $V$ be the least B-cost of a chain through $p_0$ whose two bins at $p_0$ have length at most $\ell'$, and $V^\neg$ the least B-cost of a chain without $p_0$. Then $|V-V^\neg|\le2\varepsilon_0$. This event depends on $\tilde Y$ and $s$ only.

**(c) The envelope [P].** Condition on $s$ and on $\tilde Y$ at all grid points except $z=\tilde Y(p_0)$. A chain without the knot $p_0$ does not use $z$, so $V^\neg$ is fixed. A chain through $p_0$ splits there, so
$$V(z)=\min_a\Bigl\{\alpha_a+\frac{(z-\tilde Y_a)^2}{l_a}\Bigr\}+\min_c\Bigl\{\gamma_c+\frac{(\tilde Y_c-z)^2}{l_c}\Bigr\},$$
where $a<p_0<c$ run through the grid points within $\ell'$ of $p_0$, $l_a=p_0-a$, $l_c=c-p_0$, and $\alpha_a,\gamma_c$ (best costs to the left of $a$ and to the right of $c$, plus the biases) do not depend on $z$. There are at most $N=\lambda\ell'+1$ terms in each minimum. Two of the quadratics in one minimum cross at most twice. So each minimum is a lower envelope with at most $2N-1$ pieces (Davenport and Schinzel sequences of order two), and $V$ has at most $4N$ pieces. On each piece $V$ is a quadratic with leading coefficient $\frac1{l_a}+\frac1{l_c}\ge\frac2{\ell'}$. On such a piece $\{|V-V^\neg|\le2\varepsilon_0\}$ has length at most $4(\varepsilon_0\ell')^{1/2}$. The conditional density of $z$ is at most $C\lambda^{1/2}$ by (Q4). Hence
$$\Pr\{|V-V^\neg|\le2\varepsilon_0\mid\cdots\}\le C\lambda^{1/2}\cdot\lambda\ell'\cdot(\varepsilon_0\ell')^{1/2}.$$
(STL bounds the length by a union over all $(\lambda\ell')^2$ pairs $(a,c)$. The splitting at $p_0$ is the gain.)

**(d) Sum [P].** There are $2R\lambda$ sites. So the near ties number at most $\mathcal N$ with
$$\mathbb E\,w^{1/2}\mathcal N\le\lambda^{-1/5}\cdot2R\lambda\cdot C\lambda^{1/2}\cdot\lambda\ell'\cdot(\varepsilon_0\ell')^{1/2}=CRA_1^{3/2}\lambda^{17/10}\varepsilon_0^{1/2},$$
since $\lambda\ell'=A_1\lambda^{3/5}$ and $\ell'^{1/2}=A_1^{1/2}\lambda^{-1/5}$. The powers add to $-\frac15+1+\frac12+\frac35-\frac15=\frac{17}{10}$.
Take $\varepsilon_0=k_0C_R\{\omega_n+\frac{\log n}T+\lambda^{6/5}\frac{(\log n)^2}{T^2}\}$. Then $\lambda^{17/5}\varepsilon_0\to0$ by the hypothesis, since the third term gives $\lambda^{23/5}(\log n)^2/T^2=o(1)$ already when $\lambda^{23/10}\log n=o(T)$.

**(e) The exceptional events [P].** $\varepsilon>\varepsilon_0$ has probability at most $\Pr(\mathcal K>k_0)+o(1)$, and the decoupling of Lemma 4 fails with probability $o(1)$. There use $w^{1/2}|N_A-N_B|\le w^{1/2}(N_A+N_B)$, which is bounded in $L^2$ by Lemma 2. By Cauchy and Schwarz this costs $C(\Pr(\mathcal K>k_0)+o(1))^{1/2}$.

**(f) End.** So $\mathbb E\,w^{1/2}|N_A-N_B|\le CR\{A_1^{-3/8}+o(1)\}+CRA_1^{3/2}\lambda^{17/10}\varepsilon_0^{1/2}+C(\Pr(\mathcal K>k_0)+o(1))^{1/2}$. Let $n\to\infty$, then $k_0\to\infty$ (it enters $\varepsilon_0$ only as a factor), then $A_1\to\infty$. The rest is step 6 of STL, unchanged: B with slope $s$ and with slope $\sigma$ have laws within $C|s/\sigma-1|(R\lambda)^{1/2}=o(1)$, so the mean counts of the windows for $f$ and $g$ agree up to $o(1)$ after scaling by $w^{1/2}$, their averages concentrate, and Corollary 3 and GL, Theorem 2(a), give $m_g-m_f=o_P(J)$ and $m_f\ge cJ$. $\square$

## 4. How far up, and the other ideas

* **The best version here** reaches $G\le n^{22/51-\epsilon}$ for $b\asymp n^{-1/5}$. For other bandwidths the limit is the smaller of this and $\lambda^{1/2}(b+(nb^3)^{-1/2})\to0$.
* **Further gain [H].** Only sites near the tube matter: $z$ must be near the fitted curve, and given its two neighbours $z$ has spread $\lambda^{-1/2}$. Heuristically this keeps about $\lambda^{1/2}$ of the $\lambda$ sites per natural unit, which would give $\lambda^{12/5}\varepsilon\to0$, that is $G\le n^{1/3+5/36}$. The difficulty is that the curve depends on $z$. The heuristic near-tie count $\lambda^{7/5}\varepsilon$ (density $1/w^3$ of the gap at zero, $\lambda^{1/5}$ relevant sites) would reach the limit $n^{7/11}$ of STL, which comes from $\varepsilon$ itself. Not proved.
* **Idea 2 of the coordinator** (only plausible pairs) is replaced by (c), which is exact and needs no transition weights.
* **A random price [sketch, not checked].** With a price $\beta p$ drawn uniformly from $[-b,b]$ and used for both fits, (6.2) of STL and the monotonicity in the price give the ratio one under $\lambda\varepsilon\to0$, that is up to $G\le n^{7/11-\epsilon}$, without (H): $\int(N^{\beta-h}-N^{\beta+h})d\beta\le2hM$. This is a statement about a different estimator, and it does not give price zero.
* **Reducing $\varepsilon$.** The term $\log n/T$ is the strong approximation of the Poisson path. I see no way around it: a slope change is an exact path scaling only for the Gaussian path, and scaling a lattice path is singular in total variation.

## 5. Weakest points

1. (c) relies on $V^\neg$ not depending on $z$ and on the split of $V$ at $p_0$. Both hold because the costs see the path at knots only and the conditioning is on all other grid values of $\tilde Y$.
2. (Q2) for problem B, and the transfer of the decoupling of Lemma 4 to the conditioning in (c). These are as in STL, step 6.
3. Everything in STL that is being refereed, above all its Lemma 1.
