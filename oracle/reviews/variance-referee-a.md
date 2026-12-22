# Referee report: variance-clt.md, sections 1 to 5

Scope: formulas (1) and (2), Lemmas A to E, Theorem 1, and $\operatorname{Var}m\le Cn$. Sections 6 to 8 were not refereed here.

**Outcome.** No fatal error. Lemmas A to E are correct, and I rederived each step. Theorem 1 is correct once its statement names the model.
The bound $\operatorname{Var}m\le Cn$ is complete in the Poisson model. For fixed $n$ one step is missing (issue 1). A repair is given below.

## Verdicts

| Item | Verdict |
|---|---|
| (1), exact identity for linear $f$ | Correct |
| (2), gain of a knot | Correct. Agrees with the draft's split formula: $z=\frac{ab}2-d$, so $z(ab-z)=\frac{a^2b^2}4-d^2$ |
| Lemma A | Correct. Needs $C_1>2000$ in step (i) as written |
| Lemma B | Correct. One extra term on the left side (issue 5) |
| Lemma C | Correct, for all limiting minimizers |
| Factorization | Correct |
| Lemma D | Correct |
| Theorem 1 | Correct in the Poisson model for independently resampled data. Statement too loose (issue 2) |
| Lemma E | Correct |
| $\operatorname{Var}m\le Cn$, Poisson | Correct |
| $\operatorname{Var}m\le Cn$, fixed $n$ | Correct after the repair of issue 1 |

## Issues

| # | Where | Severity | Issue |
|---|---|---|---|
| 1 | Section 5, fixed $n$ | **Gap, repaired below** | The proof needs $\operatorname{Var}m_a\le Cn$ for the half sums $m_a=\sum_{i\in\text{half}}m_i'$ in the Poisson model. Only $\operatorname{Var}m\le Cn$ was shown. The dependence range $2r$ alone gives $Cn\log^3n$ |
| 2 | Theorem 1 | Minor | Name the model (Poisson) and the meaning of "change" (far data replaced by an independent copy). For arbitrary far data the statement is false: a mass $B$ in units of $W$ at distance $k$ needs a bin of length about $\sqrt B$, so it reaches $x$ once $B\gg k^2$. For fixed $n$ a factor $O(\sqrt n)$ appears |
| 3 | Section 3, constants | Minor | $B_0,B_1$ and the comparator's step are missing from the order. A valid order is below |
| 4 | Section 2, after (3) | Minor | "Finite by Theorem 1" and "positive by Theorem 2" concern the Brownian problem, but both theorems are for the Poisson path. The transfer is section 8, which uses mean-constant.md. Say so |
| 5 | Lemma B, left side | Minor | A downward exit can overshoot to $S\in(-\varepsilon,0]$. So $\mathbb E(\text{exit time})\le4b^2P_b+4\varepsilon^2$, not $4(b+\varepsilon)^2P_b$. Harmless, since $P_b\ge c\varepsilon\gg\varepsilon^2$. The argument also uses $\varepsilon\le1/(4C_1)$ and $\lambda\le2$ |
| 6 | Lemma B and guards | Minor | $p_0$ must also cover $\lvert W\rvert\le B_0$ in the block and the strip between $R$ and the block's end. The same Donsker step gives this. Say it |
| 7 | Lemma A, wording | Minor | Define the left cost as: cubes up to the first inside knot, squares up to the **highest** inside knot. $E_l$ is that cost minus $(s^2a_0+\frac1{12})$. The comparator should absorb a last step shorter than the step length into the middle bin, otherwise $\gamma^2/D$ is not small |
| 8 | Lemma E | Minor | The draft states a fourth moment for the leaf variable. All moments are needed. They hold, because the tube lemma gives them. Also mention: extend $u$ by constants outside the two knots, and use $F$-time in the leaves, where the rate is constant |
| 9 | Section 5, Efron–Stein display | Minor | $Y_k$ must belong to a fixed window: use the $2k+1$ blocks around $i$. The factor $k^3$ in the note covers this |
| 10 | Section 5, conditioning | Minor | On the exceptional event a bound for the difference is needed. $m\le n$ and $\sum m_i'\le n$ given $N=n$ suffice, with $q$ large |
| 11 | Lemma D | Minor | Each block has its own $\ell,\varepsilon$. In the guards $\lambda$ is only between two positive constants, not near 1. So $B_1$ depends on $f$ |

**Repair of issue 1.** Apply Efron–Stein to $m_a$ itself. Resample block $l$ and let $j_-<l<j_+$ be the nearest blocks decoupling for both data sets.
For $i>j_+$ the window of $i$ either misses $l$, or contains $l$ and hence $j_+$. In the second case $\tau_{j_+}$ is a knot of the window problem for both data sets, because restricting the data only weakens the guards.
So $m_i'$ is unchanged. The same holds for $i<j_-$. Therefore
$$
|m_a-m_a^{(l)}|\le\sum_{i=j_-}^{j_+}\bigl(m_i'+m_i'^{(l)}\bigr),\qquad
\mathbb E(m_a-m_a^{(l)})^2\le CN_0\sum_kk^3e^{-c\sqrt k}\le Cn^{2/3},
$$
using $\|m_i'\|_4\le CN_0^{1/2}$. Summing over $O(n^{1/3})$ blocks gives $\operatorname{Var}m_a\le Cn$. The rest of the section then works as written.

## What I rederived

**Lemma A.**

* *Order of constants.* $s=\frac1{10}$, $C_1$, $B_1$, $R$, then $B_0=C_1+sR+O(1)$, comparator step, $\rho$, $\gamma$, and last $p_0$ and $n_0$. There is no circle: $B_1$ needs only $Ce^{-cB_1}\le\frac14$ for the guards, which
  are independent of the block. Lemma C needs $\frac{A^2}2-2A>2B_0+B_1$ with $A=\frac{R-2}2$. For $C_1=2500$ and moderate $B_1$ this means $R$ slightly above 200.
* *Comparator (4).* Correct. $\kappa_0$ also contains $R$ times (step)$^2$ and $R\gamma/$step, so it is chosen after $R$.
* *No inside knot.* $\frac8{12}$ against $\frac16+2s^2(1+\rho)+2\max_D(s^2D-\frac{D^3}{12})+\kappa_0\approx0.19$. The maximum is $0.0013$, at $D=0.2$. Bins ending in the rings $1\le|t|<1+\rho$ are covered.
* *Inside knot of height at least 1.* The minimum over $D=a_0-1$ of $\frac1{2+D}+\frac{D^3}{12}-s^2(1+D)$ is $0.38$, more than the claimed $0.3$.
* *Step (i).* Write the height at $-a_0$ as $-sa_0$ plus an error of at most $\gamma$. Expanding gives $E_l\ge\frac{y^2}{a'}-2s\gamma-O(1/C_1)$ for $h\ge0$, and more than $s^2-2s\gamma-O(1/C_1)$ for $h<0$. The errors are below $2/C_1$.
  If $h<\frac s2$ then $\frac{y^2}{a'}\ge\frac{s^2}4$. The contradiction needs $\frac{s^2}5=0.002>\frac4{C_1}+4s\gamma+\kappa_0$, hence $C_1>2000$.
* *Step (ii).* Needs only $C_1>60$. Several inside knots are covered by Cauchy–Schwarz up to the highest one and the length $a'-a_*$ of the outer bin. For the knot $(0,\varepsilon)$ the saving is $\frac{2\varepsilon h}{a'}+\frac{\varepsilon^2}{a'}>0$ on each side.
* *Chains that skip the outer region.* Allowed: $-a_0$ and $b_0$ exist because the end knots are in $[-R,-2]$ and $[2,R]$.
* *Ties.* The gain is strict, so the knot is in every minimizer. Both counts at one observation cannot be used together (infinite cost).

The proof never uses that the heights come from a path. It holds for any set of candidate knots that satisfies (a) to (c).

**Lemma B.** At most one observation per short interval, so probability equals expected number, and Mecke applies. Both submartingale inequalities and the generator bound $\frac14$ for $S^2$ are right for $\frac12\le\lambda\le2$.
The bounds depend on $\lambda$ only through this range, so they are uniform in $\varepsilon$ and in a slowly varying rate.

**Lemma C.** If no knot lies in $(2,R)$, one bin contains $[2,R]$. The chord is at most $B_0+B_1+\frac{2A_1A_2}{A_1+A_2}\le B_0+B_1+2\min(A_1,A_2)$. The test knot need not be an observation. The gain is strict, so limiting minimizers are included.

**Lemma D.** Truncated guards of blocks $2\sqrt k+1$ apart use disjoint blocks, also when one block has two copies. For two data sets the guard failure doubles, and $B_1$ absorbs this. Near 0 and 1 the guards are shorter, and the end points are themselves common knots.

**Lemma E.** Energy equals $J$ exactly in $t$-units. At most $k$ leaves at depth 0 and $2E$ at each later depth. Hölder gives $Ck\,2^{i/4}$ for the sum of $K$, so the sum over depths converges. Data-dependent end knots are harmless, because $Y$ is a bound for all pairs in the window.

**Section 5.** The Efron–Stein inequality is the standard one for functions of independent blocks. Large coupling distances need no truncation: Cauchy–Schwarz with $\Pr(D=k)^{1/2}$ handles them. The tie rule respects factorization, since every left part ends at the same knot.
Conditioning on $N=n$ costs a constant factor for data on at most $2/3$ of the interval, because the rest still has Poisson mean at least $cn$.

## Numerical checks

One thread, 9 seconds, code in the scratch folder.

| Check | Result |
|---|---|
| (1), 20,000 random linear densities, samples and partitions | Relative error at most $6\cdot10^{-11}$ |
| (2), 100,000 random cases | Error at most $3\cdot10^{-15}$ |
| Step (i), $2\cdot10^7$ random parameters with $C_1\in[10,10^4]$ | No violation, also not of the bound $s^2/5$ |
| $\Pr(\text{exit at }b)/\varepsilon$, $C_1=2$, $\varepsilon$ from $0.02$ to $0.0025$, $\lambda=\frac12,1,2$ | Stable: 11.9 to 14.8 on the right, 5.5 to 7.5 on the left. Quick exits are practically all of them |

*Lemma A against an adversary.* Exact shortest path over candidate knots that satisfy (a) to (c) only barely: inside heights exactly $C_1|t|$ with $|t|$ down to $10^{-9}$, also $(0,\varepsilon)$, lowest allowed ring heights, outer heights $-s|t|$ and $-s|t|\pm\gamma$ all at once. Several end knots on each side.

| $C_1$ | Other constants | Best chain with $(0,0)$ against best without |
|---:|---|---|
| 1 | $R=6,\rho=10^{-3},\gamma=10^{-6}$ | **Loses**, by $5\cdot10^{-4}$ |
| 2, 3, 5, 10, 30, 100, 2500 | same | Wins every time |
| 2500 | $R=20$, or $\rho$ up to $0.1$ with $\gamma=10^{-3}$, or $\varepsilon=10^{-2},10^{-7}$ | Wins every time |

The smallest margin is about $4sC_1|t|$ for the nearest inside knot, or $4s\varepsilon$ for $(0,\varepsilon)$, as step (ii) predicts. So $C_1>2000$ is needed by the proof, not by the fact.

**Two remarks.** The margin tends to 0 as the competing knot approaches $\tau$. So Lemma A is a statement about exact (limiting) minimizers. Fits within a tolerance may use a knot just beside $\tau$, and the exact factorization is then lost.
And $p_0$ is absurdly small with these constants (the path must fall by $C_1$ within time $\rho$). This does not affect the theorems, but the constants $c,C$ carry no quantitative information.

## Taken on trust

* The tube lemma itself. I checked only that it is quoted correctly. The crossing lemma is not used in sections 1 to 5.
* Donsker's theorem, the support theorem, Mecke's formula, the exponential Poisson inequality.
* The labelled heuristics: size of the extra terms in section 2, and the remark that the one-point Efron–Stein bound gives $n^{4/3}$ (its arithmetic is right).
* Everything quoted from mean-constant.md, and the simulations in sections 10 and 11.

# Second pass

Rechecked after the repairs: the parts listed in the table, nothing else. Sections 6 and 8 go to the other referee. **All items are correct, and no gap remains in them.**
The partial-sum argument follows the repair I proposed in the first pass, so this is a recheck by its author, not an independent reading.

| Item | Verdict |
|---|---|
| Section 5, partial sums, $\operatorname{Var}m_A\le Cn^{2/3}(\lvert A\rvert+2r)$ | **Correct** |
| Section 5, fixed $n$ | **Correct.** Issue 1 is closed |
| Lemma A, constants and comparator | **Correct.** Explicit admissible values below |
| Lemma B, overshoot | **Correct** |
| Lemma E, all moments | **Correct** |
| Theorem 1, restated | **Correct** in the Poisson model. The remark for fixed $n$ needs one clarification |
| Section 7, fixed $n$, steps 1 to 4 | **Correct**, given $\operatorname{Var}(m\mid N=n)\ge cn$ from section 6 |

**Partial sums.** If $l<j_+<i$ and the window of $i$ contains $l$, it contains the whole block $j_+$. So $\tau_{j_+}$ is a knot of that window problem for both data sets, and $m_i'$ sees the same data to its right. The blocks $i=j_\pm$ can change and are included in the sum.
On $\{D=k\}$ at most $2k+1$ terms remain, each of $L^4$ norm $CN_0^{1/2}$. Cauchy–Schwarz with $\Pr(D=k)^{1/2}$ gives the display. A block outside the $r$-neighbourhood of $A$ does not enter $m_A$. This gives the factor $|A|+2r$.

**Fixed $n$.** Each half sees at most $2/3$ of $[0,1]$ for large $n$, so the conditional density of its data is bounded by a constant. $m\ne m_1+m_2$ costs at most $O(\sqrt n\,n^{-q})\cdot Cn^4$. Correct.

**Lemma A.** A stretch of length at least $\delta_0$ splits into steps in $[\delta_0,2\delta_0)$. Each side adds at most
$$
\frac{R\delta_0^2}3+\frac R{\delta_0}\Bigl(4s\gamma+\frac{4\gamma^2}{\delta_0}\Bigr)+\frac{(1+\rho+\delta_0)^3-1}{12}+2s\gamma+\gamma^2
$$
to $s^2a_0+\frac1{12}$. All conditions hold together, for example, with $C_1=2500$, $R=220$, $\delta_0=\rho=10^{-4}$, $\gamma=10^{-11}$: then $\kappa_0<1.3\cdot10^{-4}$, while step (i) allows $0.002-4/C_1=4\cdot10^{-4}$.
Lemma C holds at $R=220$ for $B_1$ up to about 600. So the order of constants is not circular.
Wording: write $E_l=\text{cost}-(s^2a_0+\frac1{12})$ with brackets.

**Lemma B.** On $0<S<b$ the generator of $S^2$ is $\lambda-2C_1S\ge\frac14$. Hence $\mathbb E(\text{time})\le4\,\mathbb E S_{\rm exit}^2\le4b^2P_b+4\varepsilon^2$, and $P_b\ge c\varepsilon$ absorbs the last term. By Markov half of $P_b$ has exit time at most $16b^2$, which is far below 1.
The submartingale condition for $\theta=5C_1$ holds for small $\varepsilon$, since $\lambda(\frac{\theta}2-\frac{\theta^2\varepsilon}6)\ge C_1$.

**Lemma E.** Hölder needs $K\in L^{4p}$ and $E\in L^p$, and both are available. Constant extension of $u$ adds no energy.

**Theorem 1.** With candidates in the inner half of the common region, the truncated guards use common data only. The rest is a guard violation in one of the two data sets.
So for fixed $n$ a union bound over the two marginal laws gives the factor $O(\sqrt n)$. This reads "independent copy" as: a new sample of the far data, given the near data and $n$. Say this in the note (minor).

**Section 7, fixed $n$.**

1. *Joint limit.* The summands $am_i'+bN_{\text{block }i}$, centred, have fourth moments $O(N_0^2)$ and range $2r$. If the limiting variance is zero, the centred combination tends to 0 in $L^2$. Cramér–Wold then gives a joint Gaussian limit, possibly degenerate.
   Convergence in law with converging second moments implies uniformly integrable squares.
2. *Conditioning.* Let $p$ be the probability mass that $m_1$ does not see, and $x=(N_1-\mathbb EN_1)/\sqrt n$. By the local limit theorem the weight tends uniformly to $p^{-1/2}e^{-x^2/(2p)}$, whose mean under $H_1\sim N(0,1-p)$ is 1. The limit given $N=n$ has mean 0 and variance $\operatorname{Var}G_1-\operatorname{Cov}(G_1,H_1)^2$,
   which agrees with the formula in section 8. $H_1$ is never degenerate, and $G_1$ may be.
3. *The rest.* With $|A|\le C\eta n^{1/3}$ and $r=\log^3n$ the new bound gives $C\eta n$ once $n\ge n(\eta)$. The conditioning constant does not depend on $\eta\le\frac14$. Without the sharper bound there would be an extra logarithm, and the limit $\eta\to0$ would fail.
4. *Diagonal limit.* $a_n$ is the mean of the full sum $\sum m_i'$, so it does not depend on $\eta$. The limiting standard deviations satisfy $|\sigma_j-\sigma_k|\le C(j^{-1/2}+k^{-1/2})$, hence converge to some $\sigma$. So $(m-a_n)/\sqrt n\Rightarrow N(0,\sigma^2)$ with mean and variance, and centring at the conditional mean is allowed. $\sigma^2\ge c$ comes from section 6.

**On trust in this pass:** the lower bound of section 6, Stein's bound for dependency graphs as quoted (its powers of $n$ are right), and the local limit theorem.
