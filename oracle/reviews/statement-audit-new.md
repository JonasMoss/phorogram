# Audit of the statements of the newer Lean theorems

Question: does each statement say what [COUNT-LEAN.md](../COUNT-LEAN.md) claims, are the definitions the intended ones, and is no statement empty, weaker than claimed, or about junk values? This continues [statement-audit.md](statement-audit.md) and uses its notation. The theorems audited there are not repeated. The proofs were not read. The author of this audit is an AI agent. No human has read it.

**Result.**

* No theorem was found to be false, empty or about junk values. No name resolves to a wrong definition. No hypothesis is contradictory.
* All orders of limits and all dependences of constants agree with the documentation.
* In five places the documentation claims more than the statement: `random_menu`, the words "optimal histogram" for the count, `oracle_lower`, the constants that are "the same" in several theorems, and the hypotheses of some corollaries. Two of the missing facts about constants are proved here.
* Three texts are out of date: the head of `PhiFinite/LawMain.lean`, line 328 of COUNT-LEAN.md, and one line of issue 2.

**How each point was checked.** "Lean" means a compiled check in [StatementAuditNew.lean](../lean/StatementAuditNew.lean) unless said otherwise. "Read" means that I read the statement as Lean prints it with full names, with every project definition below it unfolded down to Mathlib. Run the Lean checks with

```sh
lake env lean oracle/lean/StatementAuditNew.lean
```

It needs the libraries PhiFinite, PriceLimit, Threshold, Budget, MenuLower, SampleMenu, MeshExcess, FewKnots, NoUniform, Uniform, Tolerance and CountClt. It has 25 theorems and three examples, no `sorry`, and only the axioms `propext`, `Classical.choice`, `Quot.sound`. Scratch files, not kept, printed the axioms of 65 theorems of these libraries, among them every theorem named in section 1. They are the same three.

## 1. The theorems

Notation, in addition to that of the first audit:

* $O=C\int_0^1(f|f'|)^{2/3}$, $J=\int_0^1f^{1/3}|f'|^{2/3}$, $Q=\int_{\{f>0\}}|f'|^{2/3}f^{-1/6}\in[0,\infty]$, $S=\int_0^1|f'|^{2/3}$.
* $\varphi(r)$ is the infimum over $m\ge1$ of the mean least cost per unit length of $m$ cells of length $1/r$. $P(s)$ is the infimum over $m\ge1$ and cell lengths $d>0$ of the mean least cost per unit length with price $s$ per bin.
* $G^*(t)=\int_0^1(f|f'|)^{2/3}P(t/f)$ and $G(\lambda)=\sup_{t\ge0}(G^*(t)-\lambda t)$. $\ell(\delta)=\inf\{l>0:G(l)\le O+\delta\}$.
* A *density of knots* is $\rho\ge0$ a.e. with $\int_0^1\rho=1$. $R_\lambda(\rho)\in[0,\infty]$ is the constant `placeRisk`, $\int_0^1$ of the cost of cells of length $1/(\lambda\rho)$, and $\infty$ if $\rho=0$ on a set of positive measure where $f|f'|\ne0$. For $\rho\ge c>0$ it is the limit of $n^{2/3}\,\mathbb EL$ on the $\lfloor\lambda T\rfloor$ quantiles of $\rho$.
* *whp*: for each $\delta>0$ and all large $n$ there is a measurable event of probability at least $1-\delta$ on which the claim holds. *Surely*: there is a constant $A$ such that for all large $n$ the claim holds on a measurable event of probability at least $1-A/n^2$.

$f$ is a density in $H^1[0,1]$ unless said otherwise, and "nonuniform" means $f(x)\ne1$ for some $x\in[0,1]$. All rows were read. The last column names the additional check in Lean. Where it is empty, there was only the reading.

### Fine meshes and long menus

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `lawC_pos`, `phi_limit` | $\sqrt r(\varphi(r)-C)\to$ `lawC` $>0$ as $r\to\infty$ over $\mathbb R$ | matches | `lawC` is defined with `limUnder`. `phi_limit` proves that the limit exists. | `lawC_unique`, `lawC_between` |
| `local_law` | For every $\varepsilon>0$ there are a penalty $e\in(0,1]$, $\delta_0$ and an even $N$ such that for $\delta\le\delta_0$ and all $m\ge m_0(\delta)$: $\sqrt{1/(2\delta)}\,(\varphi(\frac1{2\delta})-\varphi(\frac1\delta))$ is within $\varepsilon$ of $2\sqrt{1/2}\,\gamma_2$ times the mean kink sum per unit length on $m$ windows of $N$ cells. Each window is coarse with probability $\theta$ (odd points forbidden), and the mean is also over $\theta\in[0,1]$ | matches, wording | The kinks are those of a chain with a penalty that depends on $e$. Problem 8. | |
| `kinks_agree` | For $e\in(0,1]$ and $\varepsilon>0$: on fine meshes $\delta,\delta'$ with rational ratio the mean kink sums differ by at most $\varepsilon$, for all sets of odd points, if the length is large depending on both meshes | matches | A step. Not described in COUNT-LEAN.md. | |
| `menu_score_lower` | $f$ nonuniform, $\varepsilon>0$: for all large $\lambda$ and all densities $\rho$, $R_\lambda(\rho)\ge O+(\texttt{lawC}\,J^{3/2}-\varepsilon)\lambda^{-1/2}$ | matches, wording | One $\lambda_0(f,\varepsilon)$ for all $\rho$. Problem 5. | `score_lower_real`, `score_gain_pos` |
| `menu_score_attains` | $\sqrt\lambda(R_\lambda(\rho_\lambda)-O)\to\texttt{lawC}\,J^{3/2}$ for $\rho_\lambda=(1-\lambda^{-1/2})\rho_s+\lambda^{-1/2}$, and $\rho_\lambda\ge\lambda^{-1/2}$ | matches | | |
| `menu_score_unique` | For a fixed density $\rho\ne\rho_s$ there is $\varepsilon>0$ with $R_\lambda(\rho)\ge O+(\texttt{lawC}\,J^{3/2}+\varepsilon)\lambda^{-1/2}$ for large $\lambda$ | matches | $\varepsilon$ depends on $\rho$ and $f$. | |
| `menu_sample_sharp` | For every rule as in `sample_menu_order`: the risk times $n^{2/3}$ has a limit $R(\lambda)$ for each $\lambda>1$, the loss is integrable for large $n$, $\sqrt\lambda(R(\lambda)-O)\to\texttt{lawC}\,J^{3/2}$, and $R(\lambda)-\varepsilon\lambda^{-1/2}\le R_\lambda(\rho)$ for all $\rho$ and large $\lambda$ | matches | First $n\to\infty$, then $\lambda\to\infty$. Problem 5. | `sharp_menu` |
| `mesh_excess_order` | There are $0<c_1\le c_2$ with $c_1r^{-1/2}\le\varphi(r)-C\le c_2r^{-1/2}$ for all real $r\ge1$ | matches | | `lawC_between` |
| `menu_order` | There are $0<c_1$, $c_2$ such that for every nonuniform $f$, $\varepsilon>0$ and large $\lambda$ the two bounds of COUNT-LEAN.md hold | matches, small gap | Does not say that $c_1,c_2$ are those of `mesh_excess_order`. Problem 4. | `menu_order_same` |
| `menu_lower` | There is $c>0$ such that for all $f$, $\varepsilon>0$, large $\lambda$ and then large $n$, every finite $M\subset[0,1]$ with $\lvert M\rvert\le\lambda T$ has $n^{2/3}\,\mathbb E L(M\cup\{0,1\})\ge O+(cJ^{3/2}-\varepsilon)\lambda^{-1/2}$ | matches | $c$ is chosen before $f$. The threshold for $n$ does not depend on $M$. The points 0 and 1 are free. | integrable: `MenuLower.menu_integrable` |

### Menus from the sample

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `sample_menu_order` | There are $c>0$, $K$ and one family $B_\lambda$ of rules (measurable choice of the spline, exact best fit on the quantiles, measurable loss) such that for all nonuniform $f$, $\varepsilon>0$, large $\lambda$ and then large $n$: the loss is integrable, $n^{2/3}\,\mathbb EL(B_\lambda)\le O+(KJ^{3/2}+\varepsilon)\lambda^{-1/2}$, and the bound of `menu_lower` holds with $c$ | matches | $c$, $K$ and the rules do not depend on $f$. | `SampleMenu.exists_menuRule` |
| `random_menu` | Placements $R_n(X)$ and $r$, all at least one $c>0$. If a random variable $q_n\ge0$ with $\mathbb Eq_n\to0$ controls $\int\lvert R_n(X)-r\rvert$, then $n^{2/3}\,\mathbb EL\to R_\lambda(r)$ | weaker than claimed | Problem 1. | `random_menu_l1` |

### Budgets, prices and few bins

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `budget_tendsto` | For $\lambda>0$: $n^{2/3}\,\mathbb EL_{\lfloor\lambda T\rfloor}\to G(\lambda)$, and surely within $\varepsilon$ | matches | $L_0$ is a junk 0. This concerns finitely many $n$. | `budget_genuine`, `budgetG_attained` |
| `priced_tendsto` | For $t\ge0$: the mean least value of $nL(B)+t\lvert B\rvert$, divided by $T$, tends to $G^*(t)$, and surely | matches | | `priced_genuine` |
| `priceP_zero`, `priceP_order` | $P(0)=C$. $P(s)-C\ge cs^{5/6}$ for $0<s\le1$ and $\le Ks^{5/6}$ for $s>0$ | matches | | |
| `budget_order` | There are $0<c$, $K$ such that for all nonuniform $f$ with $Q<\infty$: $G(\lambda)-O\le KQ^6\lambda^{-5}$ for $\lambda>0$ and $\ge cQ^6\lambda^{-5}$ for large $\lambda$ | matches | $c,K$ do not depend on $f$. | |
| `budget_slow`, `exists_budgetQ_top` | If $Q=\infty$ then $\lambda^5(G(\lambda)-O)\to\infty$. Such $f$ exists | matches | | |
| `budget_small` | There is $K_f$ with $0\le G(\lambda)-S^3/(12\lambda^2)\le K_f$ for all $\lambda>0$ | matches | | |
| `bins_place`, `bins_place_all` | If $t>0$ maximizes $G^*(t)-\lambda t$, then surely all partitions with at most $(\lambda+\delta)T$ bins and $n^{2/3}L\le G(\lambda)+\delta$ have $T\int_u^v(f'^2/f)^{1/3}P'(t/f)\pm\varepsilon T$ left ends in $[u,v)$ | matches | $\delta$ depends on $\varepsilon,u,v$. One event for all partitions. | `maximizers_exist`, `shape_genuine` |
| `exists_priceLaw` | There is $c>0$ with $s^{-5/6}(P(s)-C)\to c$ as $s\downarrow0$ | matches | | unique: `few_bins_same` |
| `few_bins` | There is $c>0$ such that for all nonuniform $f$ with $Q<\infty$: $\lambda^5(G(\lambda)-O)\to\frac{5^5}{6^6}c^6Q^6$, the density of the bins for any choice of maximizers tends to $\lvert f'\rvert^{2/3}f^{-1/6}/Q$ in $L^1$, and $\delta^{1/5}\ell(\delta)\to5\cdot6^{-6/5}(cQ)^{6/5}$ | matches, small gap | Does not say that $c$ is the limit in `exists_priceLaw`. Problem 4. "Nonuniform" is missing in the text. Problem 6. | `few_bins_same`, `maximizers_exist`, `shape_genuine`, example $\frac12+x$ |
| `few_knots` | If $K_n\to\infty$ and $K_n/T\to0$: $K_n^2\,\mathbb EL_{K_n}\to S^3/12$, and the same for the infimum of the mean over fixed meshes of $K_n$ cells | matches | | `budget_genuine`, `menus_genuine` |
| `few_menu` | The same $K_n$, placement $\rho\ge c>0$: $K_n^2\,\mathbb EL\to\frac1{12}\int f'^2/\rho^2$ | matches, wording | The bound $\rho\ge c$ is not in the text. Problem 6. | `menus_genuine` |
| `few_placements`, `few_whp` | $S^3/12$ is the greatest lower bound of these limits, and whp $K_n^2L_{K_n}$ is within $\varepsilon$ of $S^3/12$ | matches | | |

### Threshold and tolerance

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `threshold_iff` | $f$ nonuniform, $K_n$ any sequence: (for every $\delta>0$ whp some partition has at most $K_n$ bins and $L\le(1+\delta)L_*$) if and only if $K_n/T\to\infty$ | matches | The ratio $L_{K_n}/L_*$ is not in the statement. It is equivalent. | `threshold_ratio` |
| `bins_not_enough_sure`, `bins_not_enough_ae` | For every $\lambda$ there is $\eta>0$: all partitions with at most $\lambda T$ bins have $L\ge(1+\eta)L_*$, surely, and almost surely for all large $n$ | matches | One event for all partitions. | |
| `bin_threshold` | Both parts, and whp the least limiting count is at least $cn^{2/3}$ | matches | | |
| `needed_sure` | $f$ nonuniform, $\delta>0$: surely the least number of bins within $\delta n^{-2/3}$ is within $\varepsilon T$ of $\ell(\delta)T$ | matches | All bins are counted, also empty ones. | `leastBins_eq` |
| `needL_spec` | $\ell(\delta)>0$ is the only solution $l>0$ of $G(l)=O+\delta$ | matches | So the infimum is not over an empty set. | |
| `needL_order` | With absolute $c,K>0$: $\ell(\delta)\le KQ^{6/5}\delta^{-1/5}$ for all $\delta>0$ and $\ge cQ^{6/5}\delta^{-1/5}$ for small $\delta$, if $Q<\infty$ | matches | Needs $f$ nonuniform. | |
| `needed_small` | $f$ nonuniform. For every $M$ there is $c>0$ such that for all $\tau_n>0$ with $\tau_nn^{2/3}\to0$, whp the number is at least $c\min\{(n/\tau_n)^{1/5},n^{2/3}\}$, and at least $cn^{2/3}$ if $\tau_n\le Mn^{-7/3}$ | matches | $c$ is chosen before $\tau$. | `tolerances_exist` |
| `needed_small_order` | Also $f>0$: $c$ depends on $f$, $K$ on $f$ and $\delta$, both before $\tau$ | matches | | `tolerances_exist` |

### Uniform sharpness

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `uniform_holder` | For each fitted rule and $\alpha,\eta,\varepsilon>0$, $L$ there is $N$ such that for $n\ge N$ and all $f$ in the class: the loss is integrable and $\mathbb EL(B_n)\le(1+\varepsilon)\,\mathbb EL_*$ | matches | $N$ before $f$. $f'$ is the one-sided derivative at 0 and 1. | `lin_holder`, two examples |
| `uniform_compact` | The same for sets that are sequentially compact in $H^1[0,1]$ | matches | In a metric space this is compactness. | `singleton_compact`, example |
| `uniform_along`, `uniform_sharp`, `uniform_rule` | The ratio of the risks along $f_k\to f$ tends to 1. The same as above for bounded $\int f'^2$ and uniformly approximable slopes. One rule with everything | matches | | |
| `oracle_lower` | For $\Gamma$ and $\eta>0$ there are $c>0$, $N_0$ with $\mathbb EL_*\ge cn^{-2/3}$ for $n\ge N_0$ and all $f$ with $\int f'^2\le\Gamma$, $\sup f\ge1+\eta$ | weaker than claimed | Problem 3. | |
| `no_uniform_lipschitz`, `no_uniform_mean` | There is $c>0$; for $L>0$ there are $\eta>0$, $N$; for $n\ge N$ and every map $B$ to partitions there is $f$ in the class with $\mathbb EL_*>0$ and risk at least $(1+c)\,\mathbb EL_*$ | matches | $B$ need not be measurable: the bound is for the integral of every measurable majorant of the loss. $f$ depends on $n$ and $B$. | |

### The normal limit of the count

Here $m$ is the least or the greatest count that occurs within every $\tau>0$ of $L_*$ (`loCount`, `hiCount`).

| Theorem | Statement | Verdict | Remark | Lean check |
|---|---|---|---|---|
| `variance_upper` | `Sloped` $f$: $\operatorname{Var}m\le A_fn$ for all $n$ | matches | | `count_genuine` |
| `count_normal`, `count_normal_cdf` | `Sloped` $f$: $cn\le\operatorname{Var}m\le An$ for large $n$ with $0<c$, and $(m-\mathbb Em)/\sqrt{\operatorname{Var}m}\Rightarrow N(0,1)$ | matches in Lean, wording | "optimal histogram". Problem 2. | `lin_sloped`, `count_genuine` |
| `count_normal_kinked`, `kinked_of_pieces`, `count_normal_tent` | The same for `Kinked` $f$ | matches in Lean, wording | Problem 2. | |
| `count_normal_bumpy`, `bumpy_of_deriv`, `count_normal_cos` | The same for `Bumpy` $f$: positive, Lipschitz, a finite set $Z$ of critical points with $\lvert f'\rvert\approx\lvert x-z\rvert^\alpha$, and steep in the sense of `Kinked` away from $Z$ | matches in Lean, wording | Problems 2 and 6. | |
| `count_clt`, `count_clt_pieces`, `count_clt_normal`, `count_clt_peak` | There is $v>0$ such that for all $f$ in the class $\operatorname{Var}m/n\to v$, and in the last two $(m-\mathbb Em)/\sqrt{vn}\Rightarrow N(0,1)$ | matches in Lean, wording | $v$ is chosen before $f$. | `same_v` |
| `count_clt_smooth` | The same for $f>0$ with two derivatives and $f''\ne0$ where $f'=0$ | matches, small gap | "the same number as above" is not in the statement. Problem 4. | `same_v` |
| `count_clt_analytic` | One $v$ for the class of `count_clt_peak` (variance) and for positive nonuniform analytic $f$ (variance and normal limit) | matches | This statement does tie $v$ to the other theorems. | |

## 2. Problems

In order of severity. None of them makes a theorem false or empty. Nothing was changed.

### Problem 1. `random_menu` has more hypotheses than the documentation says (medium)

*Place.* COUNT-LEAN.md, line 306. The theorem is in `oracle/lean/SampleMenu/Random.lean`, line 22.

*Text.* "the limit risk for every placement that depends on the sample and converges in $L^1$".

*What is missing.* (a) All placements $R_n(X)$, for every $n$ and $X$, and the limit $r$ are bounded below by one constant $c>0$. (b) The loss on the random menu is measurable for large $n$. (c) Convergence means: there are integrable $q_n\ge0$ with $\mathbb Eq_n\to0$ such that $\int|R_n(X)-r|$ is small uniformly on $\{q_n\le\kappa\}$ for small $\kappa$. If $\int|R_n(X)-r|$ is integrable with mean tending to 0, one can take it as $q_n$ (Lean: `random_menu_l1`). Without (a) the statement is not proved. I do not know whether it is true then.

*Corrected text.* "**random_menu**: the limit risk for every placement $\hat\rho_n$ that depends on the sample, is bounded below by one constant $c>0$ for all samples, has a measurable loss, and satisfies $\mathbb E\int|\hat\rho_n-r|\to0$."

### Problem 2. "Optimal histogram" in the normal limit of the count (medium, wording)

*Place.* COUNT-LEAN.md, line 310: "$m$ is the least or the greatest number of occupied bins of an optimal histogram". Docstrings with "optimal number of bins": `oracle/lean/CountClt.lean` line 39, and in `oracle/lean/CountClt`: `Normal.lean` 385, `PiecesNormal.lean` 10 and 42, `PiecesApprox.lean` 324, `LimitFinal.lean` 11 and 97, `PeakLimit.lean` 388, `AnalyticLimit.lean` 41.

*What is wrong.* This is problem 2 of the first audit again. With free knots the infimum is often not attained, so the number is often not defined in this way. The Lean statements are fine: `loCount` and `hiCount` are the least and the greatest count that occurs within every $\tau>0$ of the infimum.

*Corrected text.* "$m$ is the least or the greatest number of occupied bins that occurs among histograms with loss arbitrarily close to $L_*$". In the docstrings: "the least and the greatest number of occupied bins that occurs arbitrarily close to the least loss". Line 310 also has "all optimal partitions" and "every optimal partition" for the steps `block_cut` and `forced_knot`. I did not audit those two statements.

### Problem 3. `oracle_lower` holds for large $n$ only (small)

*Place.* COUNT-LEAN.md, line 302. The theorem is in `oracle/lean/Uniform/Lower.lean`, line 320.

*Text.* "$\mathbb EL_*\ge cn^{-2/3}$ with a constant that depends on a bound for $\int f'^2$ and on $\eta$ only." The statement has $n\ge N_0(\Gamma,\eta)$.

*Corrected text.* "**oracle_lower**: $\mathbb EL_*\ge cn^{-2/3}$ for all $n\ge N_0$, where $c>0$ and $N_0$ depend on a bound for $\int f'^2$ and on $\eta$ only."

### Problem 4. "The same constant" is not in three statements (small)

*Place and text.*

* COUNT-LEAN.md, line 310, `count_clt_smooth`: "there is one $v>0$, the same number as above". `oracle/lean/CountClt/PeakLimit.lean`, line 391, has its own "there is $v$".
* COUNT-LEAN.md, line 322, `menu_order`: "with the same constants". `oracle/lean/MeshExcess/Order.lean`, line 30, has its own $c_1,c_2$.
* COUNT-LEAN.md, line 308, `few_bins`: the constant is meant to be the $c$ of `PriceLaw`. `oracle/lean/PriceLimit/FewBins.lean`, line 24, has its own $c$.

*All three claims are true.* Lean: `same_v` (all classes contain $\frac12+x$ and a limit is unique), `menu_order_same`, `few_bins_same`.

*Fix.* Cite these three theorems in the text, or put the constant into the statements: `PhiOrder c₁ c₂ ∧` in `menu_order` and `PriceLaw c ∧` in `few_bins`. `count_clt_analytic` already shows how to do it for $v$.

### Problem 5. The lower bounds over all $\rho$ concern the limit constant (small, wording)

*Place.* COUNT-LEAN.md, lines 318, 320 and 322: "no $\rho$ has a smaller excess of the limiting risk".

*What is meant in Lean.* $R_\lambda(\rho)$ for all densities $\rho\ge0$. That $R_\lambda(\rho)$ is the limit of the risk is proved only for $\rho\ge c>0$ (`placed_critical_risk`, `oracle/lean/GridGeneral/PlacedLimit.lean`, line 160). So for a $\rho$ that is not bounded below, "limiting risk" is the name of a constant and not a proved limit. The bound for the risk of every menu is `menu_lower`, and its $c$ is not `lawC`. No theorem audited here says that the best menu of any form has the constant `lawC` $J^{3/2}$.

*Corrected text*, to add on line 318 after "excess of the limiting risk over free knots": "(the constant `placeRisk`, which is proved to be the limit of the risk for $\rho$ bounded below)". On line 320 after "the best density of allowed knots for $f$" add: "For arbitrary menus only `menu_lower` is proved, with a constant that is not computed."

### Problem 6. Missing hypotheses in the documentation (small)

* COUNT-LEAN.md, line 308. The three results need $f$ nonuniform. *Corrected text:* "Let $f$ be not uniform and $Q=\int|f'|^{2/3}f^{-1/6}<\infty$."
* COUNT-LEAN.md, line 314. *Corrected text:* "**few_menu**: a menu with density $\rho\ge c>0$ has the limit $\frac1{12}\int f'^2/\rho^2$."
* COUNT-LEAN.md, line 310, `count_normal_bumpy`: "and for critical points where $|f'|$ has the size $|x-x_0|^\alpha$". *Corrected text:* "and more generally for Lipschitz $f>0$ with finitely many critical points where $|f'|$ has the size $|x-x_0|^\alpha$, $\alpha>0$, on both sides, if $f$ satisfies the condition of `count_normal_kinked` away from them".

### Problem 7. Texts that are out of date (small)

* `oracle/lean/PhiFinite/LawMain.lean`, lines 10 to 12: "They are hypotheses here and are not proved in Lean." Both are proved now. *Corrected text:* "They are hypotheses in this file. They are proved as `local_law` in `SumsMain.lean` and as `kinks_agree` in `SlopesKinks.lean`."
* COUNT-LEAN.md, line 328: "The variance and the count on the line are not proved in Lean." The variance on $[0,1]$ is proved for the classes in line 310. *Corrected text:* "The variance of the count for a general $f\in H^1[0,1]$, and the limit of the count for densities on the line, are not proved in Lean." I did not check the second half against all libraries.
* Issue 2, "Tolerance curve ... Written for the linear density only." `needed_small` has the lower bound for every nonuniform $f\in H^1[0,1]$ and `needed_small_order` has the order for $f>0$. *Corrected text:* "Proved in Lean for every $f>0$ in $H^1[0,1]$ that is not uniform (`needed_small_order`). The lower bound needs no $f>0$ (`needed_small`)."

### Problem 8. `local_law` in the documentation (small)

*Place.* COUNT-LEAN.md, line 320, the last sentence. The definition is `LocalLaw`, `oracle/lean/PhiFinite/LawMain.lean`, line 23.

The text has "the mean sum of the kinks per unit length, to first order". In Lean the chain is not the cheapest chain of the model. Its cost has two extra terms (`finCost`, `oracle/lean/PhiFinite/Defs.lean`, line 31): $e/k$ for a bin of $k$ cells, and a term with factor $\sqrt e$ at ends next to large steps of the path. The order is: $\varepsilon$, then $e$, $N$ and $\delta_0$, then $\delta\le\delta_0$, then a large number of windows. So `local_law` does not speak about the cheapest chain without the penalty. The new `plain_kinks_ge` does, and I did not audit it.

*Corrected text*, to add at the end: "The kinks are those of the cheapest chain with a small penalty on short bins, and the penalty is chosen after the error."

### Smaller remarks

* `mixOf` uses the positive part of the spline and is the uniform density if the weight is zero for all $x$. COUNT-LEAN.md, line 306, does not say this. The result is not affected.
* The statements of `budget_tendsto`, `priced_tendsto` and `few_knots` do not say that the losses are integrable. They are, for all $n\ge1$ (Lean: `budget_genuine`, `priced_genuine`, `menus_genuine`).
* `binDens` uses the derivative of $P$. $P$ is concave on $[0,\infty)$, so the derivative exists outside a countable set of prices, and $f'=0$ a.e. on the matching level sets of $f$. So the formula is genuine for a.e. $x$ (read), and its integral is $\lambda$ (Lean: `shape_genuine`).
* The statements with $\sqrt{\operatorname{Var}m}$ in the denominator can divide by 0 for finitely many $n$ only, since $\operatorname{Var}m\ge cn$ for large $n$.

## 3. Names

A program listed every definition of the project below the 64 statements of the first run, and all other definitions with the same last name.

| Name in the statement | Resolves to | Others with this last name |
|---|---|---|
| `phi` | `GridGeneral.phi` | `Tube.phi`, `H1Counts.phi` |
| `Sure` | `AlmostSure.Sure` | `PriceLimit.Sure`, not used in the statements |
| `top` | `GeneralPilot.top` | `PhiFinite.top`, not used in the statements |
| `weight` | `SampleMenu.weight` | `MeshExcess`, `ChainStep`, `NoUniform` |
| `cand`, `psum`, `hat` | `GeneralPilot.cand`, `MeshExcess.psum`, `GeneralPilot.hat` | in `SharpCount.Mesh`, `PhiFinite`, `NoUniform`, `PriceLimit` |

All are the intended ones. `few_bins` exists twice, `PriceLimit.few_bins` and `SampleMenu.few_bins` (`Crude.lean`, line 95). They are different theorems, so a citation should have the namespace. `oracle_lower` also exists twice, in `Uniform` and `SharpRisk`. `deriv` is Mathlib's. The exponents $\frac13,\frac23,\frac56$ are real numbers, not quotients of natural numbers. All twelve libraries can be imported together.

## 4. Junk values

| Possible junk | Where | Why it is harmless | Checked |
|---|---|---|---|
| `limUnder` | `lawC` | the limit exists | Lean, `phi_limit`, `lawC_unique` |
| `sSup` of an unbounded set | $G(\lambda)$ | bounded and attained for $\lambda>0$ | Lean, `budgetG_attained` |
| `sInf` of an empty set | $\ell(\delta)$ | nonempty for nonuniform $f$ | Lean, `needL_spec` |
| infimum over no partition | $L_0=0$ | only for $K_n=0$, finitely many $n$ | Lean, `threshold_ratio` covers it |
| integral of a non-integrable function | mean losses, means of counts | integrable, and the counts are in $L^2$ | Lean, `budget_genuine`, `priced_genuine`, `menus_genuine`, `count_genuine` |
| the $L^1$ distance in `few_bins` | shape of the bins | integrable for every maximizer $t>0$ | Lean, `shape_genuine` |
| `ENNReal.ofReal` of a negative number | lower bounds for $R_\lambda(\rho)$ | the argument is positive for large $\lambda$, and at least $O$ for $\varepsilon\le\texttt{lawC}\,J^{3/2}$ | Lean, `score_gain_pos`, `score_lower_real` |
| `toReal` of $\infty$ | $Q$ | $Q<\infty$ is a hypothesis, and then $Q>0$ | Lean, `few_bins_same` |

## 5. Vacuity

The hypotheses can be satisfied. Lean: `lin_sloped`, `lin_h1`, `lin_Q`, `lin_holder` for $f=\frac12+x$, `singleton_compact`, `tolerances_exist`, `maximizers_exist`, `sharp_menu`, and the examples with `uniform_rule`. The libraries themselves have the tent and $1-\frac12\cos2\pi x$. For the uniform density `menu_lower` is trivially true, since then $O=J=0$ and the bound is negative. COUNT-LEAN.md does not claim more.

## 6. What was not checked

* The proofs. Lean checks them.
* That $C$, $\varphi$, $P$, `lawC` and $v$ are the constants of the Brownian problem. Lean defines them with sums of independent normal variables on a lattice, or as limits.
* The numerical values in the text ($0.84$ and $0.35$ to $0.40$).
* The steps named in COUNT-LEAN.md that are not in the tables, such as `block_cut`, `window_clt`, `forced_knot` and `efron_stein`.
* The paper proofs in `oracle/notes`.
* The libraries Intrinsic and LinearTime.
* The files `PhiFinite/Const*.lean`, with the new sentences on the value of $c$ in COUNT-LEAN.md, line 320, and `NoUniform/Ball*.lean`. They were added during this audit.

The texts and line numbers above are those of commit `f2f2855`.
