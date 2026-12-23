# Referee report A on `score-knots.md`

Scope: section 0, section 2 (Theorem 2, Proposition 3, Theorem 4), section 5 (Theorem 11) of [score-knots.md](../notes/score-knots.md), and the claims in its header. Sections 3, 4 and 6 belong to another referee. From them I use only the statements of Corollaries 6, 8 and 9. The bound (E) is an assumption here. I checked that it is quoted correctly from [mesh-excess.md](../notes/mesh-excess.md), Theorem 2, and that $\varphi$ and $C$ are the same objects there.

## 1. Overall verdict

Theorem 2, Proposition 3, Theorem 4 and Theorem 11 are **correct**. No fatal gap. The proof of Proposition 3 covers clustered points and long gaps, and its numerical margins are right.

One claim in the header is stronger than what is proved: "placements with $o(T)$ nats of information". It is true, and the short missing proof is in 3.1. One sentence about a simulation is wrong for small $r$ (3.4). The rest is presentation.

## 2. Verdicts

| Item | Verdict |
|---|---|
| 0, Lemma A1 as quoted | Correct quotation. I reread its proof on paper. |
| 0, (M1), second moment | Correct, $32=4\cdot8$. For a Poisson number the constant is $16$ and $P(W)\le\frac12$ is not needed. |
| 0, (M1), fourth moment | Correct. |
| 0, (M2) | Correct (maximal function of a finite measure). |
| 0, Poisson comparison | Correct. $\Pr(N=n)\ge1/(e\sqrt n)$. |
| 2.1, (2.1), (2.2) | Correct. |
| 2.2, scaling, monotonicity and convexity of $\varphi_*$, $\varphi_*\ge C$, $\varphi_*\ge\frac1{12r^2}$ | Correct. Convexity needs one more line (4.2). |
| Theorem 2, step 1 (one block) | Correct, also where points collide or $f$ or $f'$ is zero. |
| Theorem 2, step 2 (free ends) | Correct. The constants $4\log(k+1)+2$ and $4b(2\log(k+1)+1)$ are right. |
| Theorem 2, step 3 (sum, order of limits, uniformity in $S$) | Correct. |
| Theorem 2, step 4 (duality) | Correct. |
| Theorem 2, step 5 (Hoeffding, union bound) | Correct. |
| Theorem 2, "sets from an independent sample" | Correct. Needs uniformity in $S$, which the proof gives (3.2). |
| Proposition 3, second claim (Hölder) | Correct. |
| Proposition 3, the intervals $I$ | Correct for every spacing. |
| Proposition 3, the event $A_I$, probability at least $cg$ | Correct. |
| Proposition 3, two events are far apart | Correct. |
| Proposition 3, (a) to (e) and the sum | Correct. All numbers recomputed (section 5). |
| 2.2, table for alternating gaps | Six of its twelve differences recomputed, they agree within the errors. |
| Theorem 4(a) | Correct. It also uses `grid_critical_risk` (3.5). |
| Theorem 4(b) | Correct given (E). $\psi\to0$ is quoted for another definition of $\psi$ (3.3). |
| 2.3, "How large is the gain" | Order $\lambda^{-5}$ correct as quoted. The claim $0.028r^{-5}$ fails for $r<1$ (3.4). |
| Theorem 11(a) | Correct given (E). |
| Theorem 11(b) | Correct given (H). |
| Theorem 11, remarks | Correct. The one on $\lambda_n$ needs a restriction (4.6). |
| Header, class 1 | True, but not proved in the note (3.1). |
| Header, classes 2 and 3 | Agree with Corollary 6 and Theorem 4. |

## 3. Problems with content, all repairable

**3.1 "$o(T)$ nats of information" is not what Theorem 2 says. Medium.** Theorem 2 treats a choice among $e^{o(T)}$ fixed sets. A placement with small mutual information with the sample need not come from a small family. For example, it can be a function of the sample with added noise.

*Repair.* Let $S_n$ be random sets with $|S_n|\le(\lambda+o(1))T$ with probability tending to one, and with mutual information $I(S_n;X)=o(T)$. If $S_n$ is too large, replace it by $\{0,1\}$. This does not raise the information. Fix $\varepsilon>0$ and let $A=\{n^{2/3}L_S<R_*(\lambda)-3\varepsilon\}$. Steps 1 to 5 for one set give, uniformly over all $S$ of the allowed size,
$$\Pr(X\in A_S)\le q_n:=K'\sqrt n\,e^{-cT}.$$
So $A$ has probability at most $q_n$ under the product of the two marginal laws. Let $p$ be its probability under the joint law. By the data processing inequality
$$I(S_n;X)\ \ge\ p\log\frac p{q_n}+(1-p)\log\frac{1-p}{1-q_n}\ \ge\ p\log\frac1{q_n}-\log2 .$$
(If the marginal probability is below $q_n$, the bound is only better.) Hence $p\le(I(S_n;X)+\log2)/\log(1/q_n)\to0$, and $\liminf n^{2/3}\mathbb EL_{S_n}\ge R_*(\lambda)$. $\square$

This contains the case of a choice among $e^{o(T)}$ sets, since the information is at most the entropy. It also gives a better version of the remark at the end of 2.3: along every subsequence a placement as in Theorem 4(b) has at least $cT$ nats of information about the sample.

**3.2 Independent samples. Low.** "Condition on it" needs a bound that holds for all sets at once, and the size of a set from an independent sample is random. Both are covered: the bound in 3.1 is uniform over $|S|\le(\lambda+\delta_n)T$ for each sequence $\delta_n\to0$, and $L_S\ge0$. It is enough that the size condition holds with probability tending to one. One sentence is missing.

**3.3 Two definitions of $\psi$. Low.** Theorem 4 takes $\Psi$ from `grid_critical_count`. There $\psi(\theta)$ is $\limsup_R\Pr(B_R^+)$, see [grid-general.md](../notes/grid-general.md), 3.1. The fact $\psi\to0$ is proved in [grid-law.md](../notes/grid-law.md), section 3, for $\Pr(0\in K_\theta)$, with $K_\theta$ the optimal set on $\mathbb Z$. I found no line that says that the two agree.

*Repair.* With probability tending to one as $R\to\infty$ there are forced sites of grid-law.md in $[-2R,-R]$ and in $[R,2R]$. They belong to $K_\theta$. The least-cost chain between them is $K_\theta$ there, and its bins have at most $4R\le R^2$ cells for $R\ge4$. So it passes the $R^2$-forced sites $d_1,d_2$ of $B_R^+$, and between them it is the least-cost chain. On $B_R^+$ it passes $0$. So $\Pr(B_R^+)\le\Pr(0\in K_\theta)+o(1)$, and the same for $B_R^-$ and $0\notin K_\theta$. Since $\Pr(B_R^+)+\Pr(B_R^-)\to1$, the two definitions agree. $\square$

I also reread the proof of $\psi\to0$ in grid-law.md. It is correct.

**3.4 The excess is not close to $0.028r^{-5}$ in the whole table. Low, no proof uses it.** The table itself gives, with $0.248$ subtracted, $r^5\cdot$excess $=0.009,\ 0.017,\ 0.027,\ 0.029,\ 0.02$ at $r=0.565,\ 0.75,\ 1.05,\ 1.42,\ 1.60$. At $r=0.565$ the formula gives $0.49$ and the table $0.16$. My own run (mesh 96, 30 other paths of length 300) gives:

| $r$ | 0.61 | 0.79 | 1.00 | 1.32 | 1.62 |
|---|---|---|---|---|---|
| excess | 0.130 | 0.060 | 0.026 | 0.0079 | 0.0023 |
| $r^5\cdot$excess | 0.011 | 0.018 | 0.026 | 0.031 | 0.026 |

Beyond $r\approx1.6$ the mesh is too coarse to show the power. So the numbers fit $0.03r^{-5}$ for $1\le r\le1.6$ only. That is too short a range to confirm the exponent. It comes from tolerance.md, not from the table.

**3.5 A missing entry in the table of dependencies. Low.** Theorem 4(a) also uses `grid_critical_risk`. It is in Lean, so nothing is at risk.

## 4. Presentation

1. *$\kappa_*$ at $s=0$.* By the definition $\kappa_*(a,b,0)=+\infty$, because $m\ge1$, also for $a=0$. In $R_*$ take $s>0$. The infimum does not change, because $\kappa_*(0,b,s)=0$ for every $s>0$.
2. *Convexity of $\varphi_*$.* The lengths of two patterns are fixed real numbers, so only a dense set of proportions $\theta$ is reached. For the others take reachable $\theta_k\to\theta$ with $\theta_ks_1+(1-\theta_k)s_2\le\theta s_1+(1-\theta)s_2$ and use that $\varphi_*$ is nonincreasing.
3. *Points at the ends of a block.* $Q_J$ contains its left end, and in step 1 limits may be $0$ or $q$. Say that inner points of a chain are different from the ends. In step 2 leave such points out of the maximum of $W_y^2/y$.
4. *Measurability in step 3.* $x\mapsto\inf_t(\mathbb EV^\circ_{a,b}(t)+\mu|t|)$ is an infimum of functions that are continuous in $(a,b)$. So it is upper semicontinuous in $(a,b)$, and measurable.
5. *Range of $\lambda$ in Theorem 11(a).* The rule needs $\varepsilon_\lambda<1$. The term $o(1)$ depends on $f$. It is a multiple of $J^{-3/2}\varepsilon_\lambda^{-2}\lambda^{-3/2}\int f'^2$, plus the factor $(1-\varepsilon_\lambda)^{-1/2}$.
6. *A sequence $\lambda_n\to\infty$.* This is right for one rule and for the lower bound over single sets, which is uniform by 3.1. For families with $\log|\mathcal F_n|=o(T)$ the allowed speed of $\lambda_n$ depends on the family.
7. *Header, Proposition 3.* Add "for nonuniform $f$". For the uniform density the excess is zero.
8. *Header, the rule.* "For small $\varepsilon$ and large $\lambda$ ... the best constant" is true only for $\varepsilon=\varepsilon_\lambda\to0$. For fixed $\varepsilon$ and under (H) the limit of $\lambda^{1/2}$ times the excess is $c\int f^{1/2}|f'|\rho_\varepsilon^{-1/2}$. This is larger than $cJ^{3/2}$ unless $\rho^*=1$, and at most $(1-\varepsilon)^{-1/2}cJ^{3/2}$. The best order holds for fixed $\varepsilon$.
9. *Header, class 3.* "They can beat every fixed $\rho$" is proved for $\lambda\ge\lambda_0(f)$.

## 5. Proposition 3 in detail

**Uneven spacing.** The proof does not assume any regularity of $t$. Points that are close together only give short gaps. There are at most $r\ell$ gaps, so those shorter than $\frac1{2r}$ cover at most half of $[0,\ell]$. A long gap is cut into intervals of length $g_0$ that cover at least half of it. The estimate $\Pr(A_I)\ge cg_I$ uses only the length of $I$, and $t$ is deterministic. A partition with knots in $t$ has no knot in any $I$. The comparison is with $V_{\rm free}$, not with a grid. The intermediate result is stronger than the claim:
$$\mathbb EV(t)-C\ell\ \ge\ c\sum_{\rm gaps}\min(\text{gap},g_0)^{1/2}\,\text{gap}\;-\;O(1).$$

**A grid search is not needed.** Each minimum in (a) to (e) is that of one convex function of one variable, with an explicit stationary point. For a rigorous bound I used the tangent at a rational point near the minimum, on the whole range $0\le x\le19$, in exact rational arithmetic.

| step | function | stationary point | exact minimum | claimed |
|---|---|---|---|---|
| (a) | $\Delta/(\alpha\beta)\le\frac2{19}+\frac{36}{361}$ | | $0.20499$ | $\le0.21$ |
| (b) | $\frac16+2\theta^2$ | | $0.24667$ | $0.2467$ |
| (c) | $\frac{x^3}{12}+\frac{25}{1+x}$ | $x(1+x)=10$ | $8.3969$ | $>8$ |
| (d) | $\frac1{12}+\frac{x^3}{12}+\frac{\theta^2}{1+x}$ | $x(1+x)=2\theta$, $x=0.3062$ | $0.11635$ | $\ge0.1163$ |
| (d) | upper bound for $\Gamma_-$ | | $0.13032$ | $\le0.1304$ |
| (d) | $x^3/12$ plus squares | | $0.04698$ | $\le0.0471$ |
| (d) | $x\le(12\cdot0.0471)^{1/3}$ | | $0.8268$ | $\le0.84$ |
| (d) | $\frac{x^3}{12}+\frac kx$, $k=0.15^2$ | $x=(4k)^{1/4}=0.5477$ | $0.05477$ | $>0.054$ |
| (e) | $2\cdot0.05/1.9$ | | $0.0526$ | $\ge0.05$ |
| (e) | cube part, $(1.84)^2/4$ | | $0.8464$ | $\le1$ |
| (e) | square part, $\theta^2$ | | $0.04$ | $\le0.1$ |

**The errors $\epsilon$.** The proof needs one choice of constants for which all strict inequalities hold. I inserted explicit errors. With
$$\varrho=10^{-4},\quad\eta=10^{-8},\quad g_0=10^{-12},\quad\varepsilon'=10^{-6}$$
all of them hold in rational arithmetic. The tightest is in (d), $0.0479<0.0547$. With $\varrho=10^{-3}$, $\eta=10^{-6}$ the bound $x\le0.84$ just fails ($0.04942$ against $0.04939$). So "small" is really needed there, and the constant $c_*$ from this proof is tiny. The order of choice $\varrho,\eta,g_0$ is right: (b) needs $g_0\ll\sqrt\eta$, and the event needs $12\sqrt{g_0}\le\frac14$ and $B\varrho<5$.

**The probability of $A_I$.** On one side the path starts at height $y_0\in[\frac14\sqrt g,2\sqrt g]$ above the line. It stays above the line up to $t_1$ and ends in $[1,2]\sqrt{t_1}$ with probability at least $cy_0/\sqrt{t_1}$. The drift factor is bounded, because it depends only on the end point. The part that goes above height $6$ costs at most $K\frac{y_0}6e^{-c/t_1}$. The lower barrier depends on $g$ only through $\frac12\sqrt g\le\frac12\sqrt{g_0}$. So the tube after $t_1$ can be the same for all $g\le g_0$. The cone $\eta+|y|-T_0$ is kept for all time with positive probability, so the bound does not depend on $\ell$.

**Simulations (they prove nothing).**

* *Gain.* 400 paths that satisfy $A_I$, some at the extreme allowed values, $\varrho$ from $0.0025$ to $0.02$, $g$ from $10^{-5}$ to $6\cdot10^{-4}$. The least gain found was $0.43\sqrt g$. The proof claims $0.05\sqrt g$.
* *Uneven patterns.* 150 paths of length 300, mesh $\frac1{64}$, 27 patterns with $0.5\le r\le34$: equal gaps, pairs, clusters of 2 to 16 points with gaps up to 1, dense stretches next to long gaps. The least value of $r^{1/2}\cdot$excess was $0.24$, for equal gaps. The least value of the excess divided by $\frac1\ell\sum{\rm gap}^{3/2}$ was about $0.20$, for clusters. Nothing points to a counterexample.

## 6. Steps I recomputed for the other results

* *Theorem 2, step 1.* If the first step of a chain collapses, the next step pays a variance that $V^\circ$ does not ask for. If a middle step collapses, dropping it leaves a chain in the limit set. The number of different limit points is at most $k$, so the price $\mu|t|$ does not rise. For $b=0$ the increments tend to zero in probability, which is enough.
* *Order of limits.* First $n\to\infty$ for fixed $q,K,\mu$, then $q$, then $K$. All integrands are nonnegative, so Fatou's lemma applies each time. The lower bound for the sum does not contain $S$. So it is uniform over $\mathcal F_n$.
* *Duality.* $R_*(\lambda)+\mu\lambda\le\int D(x,\mu)dx$ is the only direction that is used. $D(x,\mu)\le\frac{f'^2}{12}+f+\mu$ is integrable.
* *Theorem 4(a).* The second moment of $n^{2/3}L$ for single cells is bounded: the bias part is at most $(T/G)^2\int f'^2$, and the variance part has second moment at most $K(G/T)^2$. The mean number of empty cells is $o(T)$ by dominated convergence, given $|\{f=0\}|=0$.
* *Theorem 4(b).* $(f|f'|)^{2/3}r^{-1/2}=\lambda'^{-1/2}f^{1/2}|f'|$ and $(f|f'|)^{2/3}r^{-2}=\lambda'^{-2}f'^2$. The choice $\lambda'=M\lambda$ works for $\lambda\ge1$.
* *Theorem 11.* All exponents, $\varepsilon_\lambda^{-2}\lambda^{-2}=o(\lambda^{-1/2})$, the pointwise limit $cJ^{1/2}f^{1/3}|f'|^{2/3}$ and the dominating function. In the lower bound of (b) the step from $\int_B(f|f'|)^{2/3}\to0$ to $\int_Bf^{1/3}|f'|^{2/3}\to0$ is absolute continuity of two finite measures with the same null sets. The formula for another power $p$ is right.

## 7. Not checked

* The proof of (E), that is Theorem 2 of mesh-excess.md. Theorem 4(b) and the upper bound in Theorem 11(a) depend on it.
* (H). The note says that nobody has a proof.
* The proofs in sections 3, 4 and 6. Theorem 11 uses Corollaries 6, 8 and 9 as stated.
* The Lean proofs. I read the statements of `grid_critical_count`, `grid_critical_risk`, `placed_risk`, `placed_uniform` and of the lemmas on $\varphi$ in `BestPhi.lean`, and did not build them. I did not look for a Lean theorem that states $\varphi(r)\to C$. The proof on paper in grid-general.md is correct.
* The proofs in tolerance.md. I only compared the quotation: $\tau=\delta n^{-2/3}$ gives $(n/\tau)^{1/5}=T\delta^{-1/5}$.
* The columns $t=0.9$ and $r=0.55$ of the first table, and the simulation in section 7.
* Whether $\varphi_*=\varphi$. For alternating gaps and for my patterns equal spacing was best.

Code: `exact.py`, `gain.cpp`, `pat.cpp`, `tab.cpp` in the scratch directory `referee-score-a`. It is not kept in the repository.
