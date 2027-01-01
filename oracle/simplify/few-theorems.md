# How few theorems are needed?

*Written by an AI agent. No human has read this. The derivations were made for this note. Unless a row says that Lean has the step, they are **Paper**. A second AI agent checked every argument in [The derivations](#the-derivations) on 31 December 2026 and compared the statements that they use with Lean. It found no wrong conclusion and filled three gaps: where many bins go, which numbers of equal bins count in the hindsight gain, and what happens off the subsequence for CART with a floor. It did not check the rows marked *Independent* or the lists after the derivations. What was added later, [prices in place of budgets](#prices-in-place-of-budgets) and [the lemma from Theorem C](#few-edges-one-computation), was [checked by another AI agent](../reviews/rewritten-entries.md#the-two-derivations) on 1 January 2027. The entries now follow the note where it says so. The rest is a proposal for the survey. The entries keep the exact statements and their status. A mark is repeated here only where it decides something.*

## The answer

The entries, and the part on AIC in the [survey](../survey.md#equal-bins-aic-and-hindsight), have 54 numbered statements: theorems, corollaries and one lemma. The other theorems of the survey repeat statements of the entries and are not counted. [Matching the oracle](../entries/attainment.md) has no numbers and is treated by section. **Nine statements give 24 of the 54.** Of these, 13 are on the list and 11 follow. Another 5 follow in part. The other 25 do not follow from the list, as far as I can derive.

The list had ten. Three general theorems, all in Lean, shorten it: [A, B and C in the entry on the loss](../entries/oracle-loss.md#one-formula).

| Old statement | What is left of it | What now follows |
|:--|:--|:--|
| 3, a limited number of bins | The limit at a price per bin, and the law of $P$ near $0$ | The limit for a budget, by B. The best sharing of the bins, by [duality](../lean/EdgePlaces/Conj.lean). Many bins, by C |
| 4, a limited number of runs | The same with $U$, and the two results on few runs | The limit for a budget, by B. That it decreases. Many runs, by C |
| 5, allowed edges | The limit for allowed edges, and the law of $\varphi$ | The lemma on the best places, and the best long lists, by C |

What is left of 3 and 5, with the prices for runs, is the new statement 3. The few runs stay as 4. There is no number 5 any more. The other numbers are unchanged, because other texts cite them.

*What the three theorems do not do.* They contain no limit theorem for samples. A is a change of units, and it shortens nothing on the list. B and C are about functions and need inputs. So the three limits in the new statement 3 still have three proofs, and so have the laws of its curves, apart from the common proof for $P$ and $U$. A table like the one under Theorem A could print 2, 3 and 10 as one display. That would save numbers, not proofs.

So the hoped-for "most" is true for one part of the work only. What the best histogram loses, with or without a limit on bins, edges, runs or nats, comes from four statements (2, 3, 4 and 6). That a rule attains such a loss comes from one more (1). The number of bins, equal bins, corrected AIC, greedy splitting and the lower bounds for CART are separate theorems with separate proofs.

Everywhere $f$ is a fixed density, $n\to\infty$, and the [common symbols](../README.md#symbols) are used: $\theta=(f'^2/f)^{1/3}$, $J=\int\theta f$, and $I_p=\int\theta f^{1/(1+p)}$. *Not uniform* means not constant on $[0,1]$. $L_{\mathcal P}$ is the least loss $\int(H_P-f)^2$ for the sample over the partitions $P\in\mathcal P$, and $L_*$ is the least over all.

### 1. One pilot serves every list of partitions

*(a) Let $\mathcal P$ be any list of partitions of $[0,1]$, $f,g\in L^2[0,1]$, and let $H_P$ with $P\in\mathcal P$ be within $\tau\ge0$ of the least $\int(H_Q-g)^2$ over $Q\in\mathcal P$. Then on every sample*
$$\sqrt{L(H_P)}\le\sqrt{L_{\mathcal P}}+2\sqrt{2\textstyle\int(g-f)^2+\tfrac12\tau}.$$
*(b) There is one estimate $g_n$, computed from the sample, with $n^{2/3}\,\mathbb E\int(g_n-f)^2\to0$ for every density $f$ of bounded variation on $[0,1]$. The same holds on $\mathbb R$.*

**Lean**: (a) [`Near.attain`](../lean/ClassRule/Basic.lean). (b) [`onePilot`](../lean/JumpRisk/Tree/Main.lean), [`lineOnePilot`](../lean/JumpRisk/LineTree/Main.lean). Together they are in Lean for countable lists that may change with $n$, and $f\in H^1[0,1]$: [`class_data_driven`](../lean/ClassRule/Trees.lean).

### 2. The loss after and before seeing the data

*There is a universal $C>0$ such that $n^{2/3}\,\mathbb E L_*\to CJ$ for every density of bounded variation on $[0,1]$ or on $\mathbb R$, where $f'$ is the derivative almost everywhere. For every density in $H^1[0,1]$ the limit also holds almost surely. If the partition is fixed before the data, but $f$ is known, then $n^{2/3}\inf_P\mathbb E L(H_P)\to C_{\rm fix}J$ for every density in $H^1[0,1]$, with $C_{\rm fix}=\frac32\,6^{-1/3}>C$.*

**Lean**: [`oracleLimit`](../lean/JumpRisk/Oracle/Main.lean), [`lineOracleLimit`](../lean/JumpRisk/Line/Main.lean), [`oracle_loss_ae`](../lean/AlmostSure/OracleLoss.lean), [`fixed_tendsto`](../lean/Information/BestFixed.lean).

### 3. A price per bin or per run, and allowed edges

A run is a longest group of neighbouring bins of equal width. In the [local model](../entries/oracle-loss.md#why), let $P(s)$ be the least cost per unit of length when each bin costs $s\ge0$ extra, $U(s)$ when each *run* costs $s$, and $\varphi(r)$ with $r$ equally spaced allowed edges per unit. So $P(0)=U(0)=C$.

*Let $f\in H^1[0,1]$ and $t\ge0$.*

* *The infimum over all partitions of $n^{2/3}\bigl(L+\frac tn\cdot\text{number of bins}\bigr)$ tends to $\int_0^1\theta f\,P(t/f)$, in mean and in probability. With runs in place of bins it tends to $\int_0^1\theta f\,U(t/f)$ in the same way. Both limits are differentiable in $t>0$.*
* *Let $\nu>0$, and let $\rho$ have $\int\rho=1$ and be bounded below by a positive number. Allow about $\nu n^{1/3}$ edges, placed with density $\rho$. Then $n^{2/3}$ times the mean of the least loss tends to $\int_0^1\theta f\,\varphi(\nu\rho/\theta)$.*
* *There are universal $c_P,c_U,c_\varphi>0$ with $s^{-5/6}(P(s)-C)\to c_P$ and $s^{-5/6}(U(s)-C)\to c_U$ as $s\downarrow0$, and $\sqrt r\,(\varphi(r)-C)\to c_\varphi$ as $r\to\infty$. Moreover $\frac12c_P<c_U<c_P$.*

**Lean**: [`priced_tendsto`](../lean/Budget/PriceLimit.lean), [`priced_sample_l1`](../lean/PseudoRegular/StageD.lean), [`priceG_deriv`](../lean/Budget/LimitDeriv.lean), [`runG_deriv`](../lean/PseudoRegular/RunDeriv.lean), [`placed_critical_risk`](../lean/GridGeneral/PlacedLimit.lean), [`exists_priceLaw`](../lean/PriceLimit/Law.lean), [`cU_law`](../lean/PseudoRegular/StageH.lean), [`cU_strict`](../lean/PseudoRegular/StageH.lean), [`phi_limit`](../lean/PhiFinite/LawFinal.lean), [`lawC_pos`](../lean/PhiFinite/LawFinal.lean). These are three limits and three laws, one for each curve, not one theorem.

### 4. Few runs

*Let $f\in H^1[0,1]$ not be uniform, and let $L^{(k)}$ be the least loss with at most $k\ge1$ runs.*

* *If $k_n\ge1$ and $k_n=o(n^{1/3})$, then $n^{2/3}L^{(k_n)}-T_{k_n}\to0$ in mean and almost surely, where $T_k=C_{\rm fix}\inf\sum_B(\int_Bf'^2)^{1/3}(\int_Bf)^{2/3}$ over partitions of $[0,1]$ into at most $k$ intervals $B$.*
* *Let $B_{\rm run}(\nu)=\sup_{t\ge0}(\int_0^1\theta f\,U(t/f)-\nu t)$. Then $B_{\rm run}(\nu)=C_{\rm fix}J-(1+o(1))\sqrt{6^{-1/3}J_1\,\nu\log\frac1\nu}$ as $\nu\downarrow0$, with $J_1=\int f^{5/3}|f'|^{2/3}$.*

**Lean**: [`subcritical_oracle`](../lean/PseudoRegular/StageB.lean), [`small_budget_saving`](../lean/PseudoRegular/StageG.lean).

### 6. A limited number of nats

$D(\nu)$ and $D_{\rm list}(\nu)$ are the least limiting values of $n^{2/3}\,\mathbb E L$ when the partition is described with at most $\nu n^{1/3}$ nats, or taken from a list of at most $e^{\nu n^{1/3}}$ partitions ([definition](../entries/freedom.md#1-nats)).

*Let $f\in H^1[0,1]$ not be uniform. Both curves start at $C_{\rm fix}J$, do not increase, and tend to $CJ$. As $\nu\downarrow0$ both are $C_{\rm fix}J-(1+o(1))\sqrt{\frac89C_{\rm fix}J_1\nu}$. If $I_5<\infty$, both excesses over $CJ$ lie between $c$ and $c'$ times $I_5^6(\log\nu/\nu)^5$ for all large $\nu$, where $c,c'>0$ are universal.*

**Lean**: [`theorem_one`](../lean/Information/Main.lean), [`sharp_rate`](../lean/Information/SharpRate.lean), [`high_information`](../lean/HaarRisk/HighInformation.lean).

### 7. How many bins of each size

*There is a universal $\kappa>0$ such that for every density $f\in H^1[0,1]$, almost surely, the following holds for every sequence of partitions with loss within $\tau_n=o(n^{-7/3})$ of $L_*$. Let $m_k$ be the number of bins with $k$ observations and $m=\sum_{k\ge1}m_k$. Then*
$$\sum_{k\ge1}\Bigl|\frac{m_k}{n^{2/3}}-\kappa\,p_k\int_0^1(f|f'|)^{1/3}\Bigr|\to0,\qquad p_k=\frac{e^{-k}k^{k-1}}{k!}.$$

**Paper**, not refereed, as one display. Lean has it in two parts, [`oracle_count_ae`](../lean/AlmostSure/FinalMain.lean) for $m$ and [`oracle_contents_ae`](../lean/AlmostSure/FinalMain.lean) for $m_k/m$ if $f$ is not uniform. Let $c$ be the limit of $m/n^{2/3}$. The sum is at most $\frac m{n^{2/3}}\sum|\frac{m_k}m-p_k|+|\frac m{n^{2/3}}-c|$, since $\sum p_k=1$. If $f$ is uniform then $c=0$. The other direction adds over $k$, then divides by $m/n^{2/3}$, whose limit is positive if $f$ is not uniform.

### 8. How random the number is

*There is a universal $v>0$ with this property. Let $f$ be definable in an o-minimal structure in which every definable function is analytic off finitely many points. Let its flat pieces have probabilities $p_1,\dots,p_K$, and let $q=1-\sum p_k$. Let $m^-$ and $m^+$ be the least and greatest number of occupied bins of a best partition. Then, jointly in law and with the first two moments,*
$$\frac{m^--\mathbb E m^-}{\sqrt n}\to\sqrt{vq}\,Z,\qquad\frac{m^+-m^-}{\sqrt n}\to\sum_{k=1}^K\sqrt{p_k}\,R_k,$$
*where $Z$ is standard normal, $R_k$ has density $xe^{-x^2/2}$ on $x>0$, and all are independent.*

**Lean** for the joint law ([`gapLaw_tame`](../lean/TameBins/GapAll.lean)) and for the moments of $m^-$ and $m^+$ ([`normalLimit_tame`](../lean/TameBins/NormalAudit.lean)). The moments of the gap are **Paper**, not refereed: $(m^+-\mathbb Em^+)/\sqrt n$ and $(m^--\mathbb Em^-)/\sqrt n$ have uniformly integrable squares. So has their difference, the centred gap. The gap itself is tight, so its mean divided by $\sqrt n$ is bounded, and its square is uniformly integrable too.

### 9. Trees whose bins have about one width

*Let $f\in H^1[0,1]$, $a,c,\varepsilon>0$, $\lambda\ge0$ and $C'$ be given. There are $K$ and $N$ such that the following holds for all $n\ge N$ and all $h$ with $cn^{-1/3}\le h\le1$. Take any rule that says which cuts of a bin are allowed. It may depend on the sample. Suppose that*

* *allowed cuts lie inside the bin,*
* *every bin of every tree of allowed cuts has width at least $h$ or at least four observations, and*
* *on samples where the share of observations in every interval is within $\varepsilon h$ of its probability, every tree that cannot be cut further has bins of width between $ah$ and $C'h$.*

*Let $G$ be such a full tree, and $P$ a pruning of $G$ whose score minus $\lambda$ per bin is at least that of $G$. Then the mean loss of $P$ is at most $Kh^2$. For each rule, one integrable bound holds for all $G$ and $P$ at once, with least squares and with likelihood.*

**Lean**: [`rule_rate`](../lean/Greedy/GrownFit.lean). It is Theorem 1 of the entry on [fitted trees](../entries/fitted-trees.md#one-rate-for-every-rule). Four upper bounds there are its cases.

### 10. The taut string

*Let $f\in H^1[0,1]$ be piecewise monotone, $n^{2/3}\varepsilon_n\to\infty$ and $\varepsilon_n=O(n^{-1/2})$. The taut string histogram with radius $\varepsilon_n$ has $n^{2/3}$ times its mean loss tending to $GJ$, where $G=4^{2/3}\operatorname{Var}Z$ and $Z$ is the point where $W(t)-t^2$ is largest, for a two-sided Brownian motion $W$. And $0.6635<G<0.6645$.*

**Lean**: [`taut_string_risk`](../lean/TautString/Risk.lean), [`tautG_digits`](../lean/TautRange/Digits.lean).

## Every numbered theorem

**On the list** means that it is part of the statement with that number. **Follows** means that the derivation below is complete. **In part** says what is missing. **Independent** means that I have no derivation, not that none exists.

| Theorem | Verdict | Derivation, or what it needs | Mark of the step |
|:--|:--|:--|:--|
| **[The best partition](../entries/oracle-loss.md)** | | | |
| Lemma, best places | Follows from Theorem C | [Below](#few-edges-one-computation), with $\psi=r^{-p}$ | Lean directly, [`best_edges`](../lean/EdgePlaces/Power.lean) |
| 1, least loss | On the list, 2 | The mean on $[0,1]$ is the case $H^1[0,1]$ of bounded variation | |
| 2, bins needed | Follows from 2 and 3 | [Below](#bins-needed) | In Lean by another route |
| 3, the whole curve | Follows from 3 | [Below](#prices-in-place-of-budgets), by Theorem B. For the almost sure limit one needs the stronger form of 3 in Lean | Lean, [`budget_tendsto`](../lean/Budget/LimitBudget.lean), which uses the same step |
| 4, many bins | Follows from 3 | [Below](#few-edges-one-computation), with $p=5$ | Lean, [`bins_end`](../lean/EdgePlaces/EndBudgets.lean) |
| 5, allowed edges | On the list, 3 | | |
| 6, many allowed edges | On the list, 3 | | |
| 7, best places for them | Follows from 3 | [Below](#few-edges-one-computation), with $p=\frac12$ | Lean, [`menus_least`](../lean/EdgePlaces/EndMenus.lean) |
| 8, edges from the data | Independent | One bound for all edge sets at once. With 3 it gives the mean in 2 back for $H^1[0,1]$, [below](#the-oracle-limit-from-grids) | |
| **[Number of fitted bins](../entries/bin-number.md)** | | | |
| 1, factor four | Independent | | |
| 2, perfect correction | Independent | Parts 1 and 4 of an earlier version are now one, [below](#two-parts-of-one-theorem) | Paper |
| 3, spline (corollary) | Follows from 1 and 2 | The list is the fits for $k=1,2,\dots$. By 1 the root risks differ by $o(n^{-1/3})$, and by 2 the least root risk is at least a constant times $n^{-1/3}$ | Lean corollary of [`list_attains`](../lean/BinNumber/Lists.lean) |
| 4, two halves | Independent | | |
| 5, hold-out | Independent | | |
| 6, hindsight is poor | Independent | For close pairs it follows from part 3 of Theorem 2: hindsight loses about $3^{-1/3}I_2(n^2w)^{-2/3}$, equal bins $O(n^{-2/3})$, and the ratio is at least a constant times $(nw)^{-2/3}\to\infty$ | Paper |
| **[What it looks like](../entries/best-partition.md)** | | | |
| 1, number of bins | On the list, 7 | | |
| 2, contents | On the list, 7 | | |
| 3, one formula | Independent | For its densities in $H^1[0,1]$ it contains 7 for exact best partitions. It has no tolerance and does not cover all of $H^1$ | |
| 4, normal law | On the list, 8 | For $m^+$ add the two limits in 8 and use $\mathbb ER_k=\sqrt{\pi/2}$. The entry has it for a wider class than 8 | |
| 5, the gap | On the list, 8 | | |
| 6, grids | Independent | | |
| 7, fewer bins | Independent | Same power of $n$ and $\tau$ as Theorem 4 on the loss, but another order of limits, [below](#what-would-make-two-theorems-one) | |
| **[Freedom](../entries/freedom.md)** | | | |
| 1, threshold in nats | In part from 6 | Both "if" parts: $D<C_{\rm fix}J$ at every $\nu>0$, and $D\to CJ$. The "only if" parts need more, since $D$ says nothing about a budget that is small only for some $n$ | Paper |
| 2, curve in nats | On the list, 6 | | |
| 3, few runs | On the list, 4 | | |
| 4, threshold in runs (corollary) | Follows from 2, 3 and 4 | [Below](#threshold-in-runs) | Lean, from the same facts |
| 5, curve in runs | Follows from 3 and 4 | [Below](#prices-in-place-of-budgets), by Theorem B. 4 gives the value at $\nu\downarrow0$ | In probability Lean, [`runs_case`](../lean/PseudoRegular/BudgetCases.lean). The rest as derived here: Paper |
| 6, two ends in runs | On the list, 4 | The many-runs end follows from 3, [below](#few-edges-one-computation) | Lean, [`runs_end`](../lean/EdgePlaces/EndBudgets.lean) |
| 7, exchange rate (corollary) | Follows from 3, 4 and 6 | Arithmetic, in the [entry](../entries/freedom.md#one-exchange-rate) | Lean, [`exchange_small`, `exchange_large`](../lean/PseudoRegular/Exchange.lean) |
| 8, one constant per set of fractions | Independent | | |
| 9, price of $q$ fractions | Independent | The lower bound follows from a count of trees, [`counting_bound`](../lean/CountGap/Final.lean) | |
| 10, floor for pruning | Independent | For a depth bound that does not depend on the sample it is the case of zero nats of [`geometry`](../lean/HaarRisk.lean) | Paper |
| **[Fitted trees](../entries/fitted-trees.md)** | | | |
| 1, one rate for every rule | On the list, 9 | Its four cases are the upper bounds in 2 to 4 below, and balance | Lean corollaries |
| 2, all cuts | In part from 9 | Part 2 from 9 and [a bias bound](#cart-with-a-floor). Part 3 is independent. Part 1 follows from 2 and 3 | Upper bound: Lean corollary. Rest: Paper |
| 3, cuts at every real number | In part from 9 | First row, in the same way. Three rows are independent | As above |
| 4, a high price | In part from 9 | Row 1. Row 2 is a case of [`price_rate`](../lean/AllowedBins/Main.lean). Rows 3 and 4, on tiny widths, are independent | Lean corollaries |
| **[Greedy](../entries/greedy.md)** | | | |
| 1, rate from one bin | In part from 2 | The lower bound, since greedy loses at least $L_*$ | Lean corollary |
| 2, equal shares | Independent | No sample in it | |
| 3, when no cut helps | Independent | For linear $f$ part 2 implies part 1: a set that gains has a single cut that gains | Paper |
| 4, several starts | Independent | | |
| 5, random candidates | Independent | | |
| **[Equal bins](../entries/regular.md)** | | | |
| 2, every density in $H^1$ | Independent | | |
| 1, the value | Independent of the list | It follows from the formula in Theorem 2, and so does the range $[0,2/\sqrt3]$, [below](#the-hindsight-gain-of-equal-bins). That some $f$ fill the range does not | Paper |
| 3, hindsight can be found | Independent | It is about the exact minimizer, not the loss | |
| 4, shares | Independent | One statement for squared error, [the general theorem](../entries/regular.md#one-number-describes-a-rule). AIC has the same argument for another loss | Lean, [`share_law`](../lean/RegularSecond/Share/Main.lean), in probability. The estimate of $m_0$, the shares in the mean and AIC have their own proofs |
| **[Taut string](../entries/taut-string.md)** | | | |
| 1, the constant | On the list, 10 | The version on the line is a separate proof | |
| 2, its size | On the list, 10 | | |
| 3, a formula for it | Independent | Used to prove 2 | |
| 4, compared (corollary) | Follows from 2 and 10 | $G<0.81\,C_{\rm fix}$ and $G>2.04\,C$, with the Lean bound $C<0.32509$ | Lean corollary |
| 5, not the best | Follows from 1, 3 and 10 | [Below](#a-rule-with-few-bins). The entry names this rule after the one in Lean | Paper. Lean by the other rule |
| 6, local minimax | Independent | The last sentence is $0.34>1.04\cdot0.32509$ | |
| **[Width and price](../entries/width-and-price.md)** | | | |
| 1, width of order $n^{-1/3}$ | Independent | | |
| 2, the jump | Independent | | |
| **[Survey](../survey.md#equal-bins-aic-and-hindsight)** | | | |
| 6.1, AIC and likelihood | Independent | | |
| 6.2, squared error | Independent | | |

**If the list could be longer.** The next three would be Theorem 1 on equal bins, which gives most of Theorem 2 there, the two theorems on width and price, and `price_rate`.

**Matching the oracle, by section.** Section 1 is (a). For free partitions Lean has the slightly better [`PilotNear.attain`](../lean/GeneralPilot/Compact.lean). Section 2 is (a) and (b) with the spline as pilot. Any rule there of the form "nearest histogram to a pilot" follows from (a), (b) and 2, once its pilot has the risk in (b). This covers the rules for tails and jumps, the average of trees and the likelihood weights. What each adds is a pilot, not a theorem on histograms. The slope rule, the penalized rule and the budget rule in section 6 are not of this form. The results on counts and on uniformity in sections 4 and 7 are independent, except that the lower bounds use 2.

## The derivations

All are **Paper**, and an AI agent that did not write them checked each one.

### Prices in place of budgets

**Paper**, [AI-refereed](../reviews/rewritten-entries.md#the-two-derivations). Lean has the results themselves, see the table above.

*Theorem 3 on the loss and Theorem 5 on freedom, from 3 and 4.* Let $G(t)=\int\theta f\,P(t/f)$, or the same with $U$. On each path the least cost is an infimum of functions that are affine in $s$ and do not decrease. Means and limits keep this, so $P$ is concave, and it does not decrease. So is $U$, and $U\le P\le C_{\rm fix}(1+s)^{2/3}$, by equal bins in the local model. Hence $G(t)\le C_{\rm fix}(J+t^{2/3}I_2)$, and $G$ is continuous at $0$ by dominated convergence. By 3 it has no corner. For every $l>0$, $G(t)-lt$ is bounded above, since $G(t)=O(1+t^{2/3})$. So [Theorem B](../entries/oracle-loss.md#from-a-price-to-a-budget) applies. If $K_n/n^{1/3}\to\nu>0$, the scaled least loss with at most $K_n$ bins, or runs, tends to $\sup_t(G(t)-\nu t)$ in probability.

*In mean.* For large $n$ these losses are at most that of about $cn^{1/3}$ equal bins, with a small $c>0$. The bias of the latter is at most $\int f'^2$ times the squared width. The noise is $\sum_I(N_I-\mathbb EN_I)^2/(n^2|I|)$, and by Minkowski's inequality and the fourth moment of a binomial number its $L^2$ norm is $O(n^{-2/3})$. So the scaled losses are bounded in $L^2$, and convergence in probability gives convergence in mean. Theorem 3 on the loss also has almost sure convergence. That does not follow from 3 as stated here. It needs the stronger form in Lean, where the priced limit holds outside events of probability $O(n^{-2})$. Theorem B keeps that form.

*The best sharing.* If $f$ is not uniform, the best price is positive, because $(G(t)-G(0))/t\to\infty$ as $t\downarrow0$ by the law of $P$ or $U$. Then [`leastLoss_conj`](../lean/EdgePlaces/Conj.lean) is the second formula for $B(\nu)$ (Lean, [`bins_leastLoss`](../lean/EdgePlaces/EndBudgets.lean)). If $f$ is uniform, both sides are zero.

*Runs.* Let $f$ not be uniform. $B_{\rm run}$ is strictly decreasing: if $\nu'<\nu$ and $t>0$ is the best price for $\nu$, then $B_{\rm run}(\nu')\ge G(t)-\nu't>G(t)-\nu t=B_{\rm run}(\nu)$. It starts at $C_{\rm fix}J$ by 4. It tends to $CJ$ as in the [next derivation](#bins-needed), with $U$ for $P$. If $k_n/n^{1/3}\to\infty$, the scaled loss lies between that of the oracle and, for each $\nu$, one that tends to $B_{\rm run}(\nu)$. Let $\nu\to\infty$. $\square$

### Bins needed

*Theorem 2 on the loss, from 2 and 3.* $B(\nu)$ is the limit with at most $\nu n^{1/3}$ bins, [above](#prices-in-place-of-budgets). First $B(\nu)>CJ$ for every $\nu$ if $f$ is not uniform. Put $B^*(t)=\int\theta f\,P(t/f)$. By the law of $P$ and Fatou's lemma, $\liminf_{t\downarrow0}t^{-5/6}(B^*(t)-CJ)\ge c_P\int\theta f^{1/6}>0$. So $B^*(t)-\nu t>CJ$ for small $t$. Also $B(\nu)\to CJ$ as $\nu\to\infty$: $B^*$ is concave, finite and continuous at $0$, since $P(s)\le C_{\rm fix}(1+s)^{2/3}$ (equal bins in the local model) and $I_2<\infty$.

If $K_n/n^{1/3}\to\infty$, then for each $\nu$ and large $n$, $L_*\le L_{K_n}\le L_{\lfloor\nu n^{1/3}\rfloor}$. The scaled limits are $CJ$ and $B(\nu)$. Let $\nu\to\infty$. If not, some $\nu$ has $K_n\le\nu n^{1/3}$ along a subsequence. There $n^{2/3}L_{K_n}$ is at least a quantity with the limit $B(\nu)>CJ$, and $n^{2/3}L_*\to CJ$ in probability. So the ratio does not tend to one. $\square$

### Few edges, one computation

This is Theorem C of the [entry](../entries/oracle-loss.md#where-the-edges-go) (Lean, [`ends_limit`](../lean/EdgePlaces/Ends.lean)). The statement is there, and the [proof](../notes/placement.md#4-proofs-for-a-general-curve) is in the notes. It gives:

* **The lemma on the best places** (this way **Paper**, [AI-refereed](../reviews/rewritten-entries.md#the-two-derivations)), for $f$ not uniform and $I_p<\infty$, with $\psi=r^{-p}$, $C=0$ and $c=1$. The least value at the budget $\nu$ is $\nu^{-p}$ times that at the budget $1$, so the limit in Theorem C is the value itself. Inserting $\rho_p$ shows that it attains $\nu^{-p}I_p^{1+p}$. If two densities did, their mean would have a smaller value, since $r^{-p}$ is strictly convex and both are positive almost everywhere where $\theta>0$. Where $\theta=0$ both are zero, since moving that part of the budget lowers the value. This saves a statement, not a proof: the proof of Theorem C uses the same inequality as the direct proof of the lemma.
* **Allowed edges** (Lean, [`menus_least`](../lean/EdgePlaces/EndMenus.lean) and [`menus_least_placed`](../lean/EdgePlaces/EndMenus.lean)), $\psi=\varphi$ and $p=\frac12$. This gives the least value in Theorem 7 and shows that the mixture there attains it. The conditions hold by 3, $\varphi(r)\le r+\frac1{12r^2}$ ([`phi_le`](../lean/GridGeneral/BestPhi.lean)) and $\varphi(r)>\varphi(2r)$ ([`phi_double`](../lean/GridGeneral/BestStrict.lean)). Doubling $r$ until it is in $[R,2R)$, with $R$ large, shows that $\varphi$ is bounded away from $C$ on $r\le R$. A fixed $\rho$ has at least the constant $c_\varphi\int\theta f(\rho/\theta)^{-1/2}$ by Fatou's lemma, and the lemma says that only $\rho_{1/2}$ makes it least.
* **Bins** (Lean, [`bins_end`](../lean/EdgePlaces/EndBudgets.lean)), $\psi=E$ and $p=5$. The conditions hold by the law of $P$: $\sup_s(c_Ps^{5/6}-rs)=\frac{5^5}{6^6}c_P^6r^{-5}$. For $r\le1$ use $E(r)\le r+\frac1{12r^2}$ ([`curve_bounds`](../lean/SmallClaims/Curve.lean)). The infimum is $B(\nu)$ ([`bins_leastLoss`](../lean/EdgePlaces/EndBudgets.lean)). This is the limit in Theorem 4. The rest of Theorem 4 is in Lean by another route ([`few_bins`](../lean/PriceLimit/FewBins.lean)). The number of bins for a given loss is its inverse function. The places are the derivative: the bins have density $\theta P'(t/f)$. $P$ is concave, so $P'(s)\sim\frac56c_Ps^{-1/6}$, which gives $\rho_5$ at each point where $\theta>0$. The total is $\nu$, so convergence in $L^1$ follows by Scheffé's lemma.
* **Runs** (Lean, [`runs_end`](../lean/EdgePlaces/EndBudgets.lean)). The same with $U$ and $c_U$ for $P$ and $c_P$. The curve is $\sup_s(U(s)-rs)$, and its least value is the curve for runs ([`runs_leastLoss`](../lean/EdgePlaces/EndBudgets.lean)). For bins and runs this is one lemma: if $P$ is concave and increasing, the least value of $\int\theta f\sup_s(P(s)-rs)$ is $\int\theta f\,P(t/f)-\nu t$ at the price $t$ whose density of edges $\theta P'(t/f)$ has total $\nu$ ([`leastLoss_conj`](../lean/EdgePlaces/Conj.lean)).

No human has read this. The examples in [Lean](../lean/EdgePlacesCheck.lean) are $\frac12+x$.

"Very few bins" in the entry has the value of the case $p=2$, but it is a joint limit in $n$ and $K$ and does not follow.

### From prices to budgets

This is Theorem B of the [entry](../entries/oracle-loss.md#from-a-price-to-a-budget) (Lean, [`budget_of_prices`](../lean/Budget/Duality.lean)). The statement and its cases are there. The [proof](../notes/bin-budget.md#for-any-loss-and-any-count) and an example that shows why $G$ must have no corner are in the notes. Above it is used for [bins and runs](#prices-in-place-of-budgets).

### Threshold in runs

*Corollary 4 on freedom, from 2, 3 and 4.* Let $F_k$ be the least mean loss with at most $k$ runs fixed before the data, so $\mathbb EL^{(k)}\le F_k$.

*If.* Let $k_n=o(n^{1/3})$. For a fixed $k$, $\limsup n^{2/3}F_k\le T_k$: put equal bins of the best width in each region $B$ and add bias and noise. It is enough to look at subsequences on which $k_n$ is constant or tends to infinity. In the first case $\mathbb EL^{(k_n)}$ and $F_{k_n}$ have the same limit $T_k$. In the second $n^{2/3}F_{k_n}\le T_k+o(1)$ for each $k$, and $T_k\downarrow C_{\rm fix}J$ (Lean, [`growing_cap_oracle`](../lean/PseudoRegular/StageB.lean)), while $n^{2/3}\mathbb EL^{(k_n)}\to C_{\rm fix}J$.

*Only if.* Otherwise $k_n\ge\nu n^{1/3}$ along a subsequence for some $\nu>0$. There $n^{2/3}\mathbb EL^{(k_n)}\le B_{\rm run}(\nu)+o(1)$, and, by the [first derivation](#prices-in-place-of-budgets), $B_{\rm run}(\nu)<C_{\rm fix}J\le\liminf n^{2/3}F_{k_n}$ by 2. $\square$

### The oracle limit from grids

*The mean in 2 for $f\in H^1[0,1]$, from 3 and Theorem 8 on the loss.* Let $S$ be the grid with about $\nu n^{1/3}$ equal cells. By 3 the scaled mean of $L_S$ tends to $\int\theta f\varphi(\nu/\theta)$, which tends to $CJ$ as $\nu\to\infty$ by dominated convergence. Let $\nu=\nu_n\to\infty$ so slowly that both limits hold together. The cells are then $o(n^{-1/3})$ wide, so Theorem 8 gives $0\le\mathbb E(L_S-L_*)=o(n^{-2/3})$. $\square$ This part of 2 is also the case $t=0$ of 3. It gives neither jumps nor almost sure limits.

### Two parts of one theorem

*[`perfect_matches`](../lean/CountCurve/Main.lean) is a case of [`perfect_dense`](../lean/ScanCount/Main.lean), part 1 of Theorem 2 on the [number of fitted bins](../entries/bin-number.md#2-when-does-the-perfect-correction-match-hindsight).* The first asks for $\liminf n^{1/3}w>0$ and $nw\tau\to0$. Both ask that $f$ is smooth and $w\to0$. If $n^{1/3}w\ge l>0$, then $nw\ge ln^{2/3}$, so $nw/\log n\to\infty$. If $nw\tau\to0$, then $n^{2/3}\tau\le nw\tau/l\to0$. These are all the hypotheses of [`perfect_dense`](../lean/ScanCount/Main.lean). $\square$

### CART with a floor

*Part 2 of Theorem 2 on fitted trees.* The upper bound is 9, with $h=\max(w,k/n)$. *Lower bound.* Since $f$ is $C^1$ and not constant, $|f'|\ge b>0$ on some interval $A$. With probability tending to one every bin has width at least $c_1h$, because the share of observations in every interval is within $o(n^{-1/3})$ of its probability. A bin of width $u$ inside $A$ has bias at least $b^2u^3/12$. If the bins inside $A$ cover half of it, the loss is at least a constant times $h^2$. If not, one of the at most two bins that stick out covers a fourth of $A$, and the loss is at least a constant. $\square$

*Part 1 from parts 2 and 3.* Let the risk be $O(n^{-2/3})$. If $n^{1/3}h$ is unbounded, it tends to infinity along a subsequence. Off the subsequence change the floors to $h=1$ and apply part 2. If $n^{1/3}h$ is not bounded below, it tends to zero along a subsequence. Off the subsequence change the floors to $w=0$, $k=1$ and apply part 3. $\square$

### The hindsight gain of equal bins

*Theorem 1 on [equal bins](../entries/regular.md#what-hindsight-gains), and the range in Theorem 2, from the formula in Theorem 2. First under (S).* Let $h=\frac1m$. On each bin compare $f'$ with its mean. By (S) the difference has $L^2$ norm $O(h^{1/2})$ on $[0,1]$. So the bias of $m$ equal bins is $\frac{h^2}{12}\int f'^2+O(h^{5/2})$, and the noise is $\frac mn+O(\frac1n)$. For $m$ of order $m_0$ both errors are $O(\sqrt{m_0}/n)=o(\gamma_n)$. The main part exceeds its minimum by an amount of order $(m-m_0)^2/(nm_0)$. For all other $m$ the mean loss is above $R^*$ by at least a constant times $R^*$, far more than $t\gamma_n$: the bias is too large if $m/m_0$ is small, also for bounded $m$ since $f$ is not constant, and the noise if $m/m_0$ is large. Hence $N_n(t)=m_0^{3/4+o(1)}$ for each fixed $t>0$, and the bracket in the formula tends to $1-t$. $N_n$ increases in $t$, so the bracket is at most $1+o(1)$ for small $t$. For large $t$ it is negative, since $N_n(t)\le m_0^{1+o(1)}$ as long as $t\gamma_n\le R^*$, and beyond that $t$ is far larger than the root. So the supremum tends to one.

*In general.* $t=0$ gives at least $0$, since $N_n(0)\ge1$ (the best $m$ exists because the noise grows with $m$). The bound $N_n(t)\le m_0^{1+o(1)}$ gives at most $2/\sqrt3+o(1)$. $\square$

### A rule with few bins

*Theorem 5 on the taut string.* Let $\mathcal P_n$ be the partitions with at most $\max(1,\nu n^{1/3})$ bins and rational edges. The list is countable, and almost surely its least loss is that of all partitions with as many bins: move each edge slightly, to the side that keeps the counts. By 1 the rule that is nearest to the pilot, up to $n^{-3}$, has root risk at most $\sqrt{\mathbb EL_{\mathcal P_n}}+o(n^{-1/3})$. By 3 its scaled risk tends to $B(\nu)$, and $B(\nu)\to CJ$. Since $G>2.04\,C$, the claim holds for all large $\nu$. $\square$ So the special [budget rule](../entries/attainment.md#6-other-ways-to-attain-the-risk) is not needed for this. What it adds is that it uses no pilot.

## What would make two theorems one

One row each. These are gaps between statements that exist, not proposals for new research. "Lean" says whether the files have the step, as far as I can see from the statements.

| Theorems | Missing generalization | Does Lean have the step? |
|:--|:--|:--|
| Bins and runs (3) | One theorem for a budget on any charge that adds up over neighbouring bins, with its own price curve. Only "at most so many" and $P$ or $U$ differ | Half of it. From a limit at every price to a limit at every budget: yes, for any count, by [Theorem B](../entries/oracle-loss.md#from-a-price-to-a-budget). The limit at a fixed price is still proved twice, once for $P$ and once for $U$. The laws of $P$ and $U$ near $0$ are proved together, with a switch for bins or runs ([StageH.lean](../lean/PseudoRegular/StageH.lean)) |
| Theorems 1 and 2 on freedom (nats) | A lower bound at each fixed $\nu$ that holds for all large $n$, not only for the limit value $D(\nu)$ | Partly. [`finite_rate_gap`](../lean/HaarRisk/FiniteRate.lean) and `high_information` say it near $CJ$. Near $C_{\rm fix}J$ I found it only for budgets $o(n^{1/3})$ |
| Theorem 4 on the loss and Theorem 7 on [what it looks like](../entries/best-partition.md#6-fewer-bins-at-almost-no-cost) | Both say $\mathbb E(L_K-L_*)\asymp n/K^5$. One has the constant but lets $n\to\infty$ first, the other lets $K$ grow with $n$ and has orders only. Missing: the constant for all $n^{1/3}\ll K\ll n^{2/3}$ | No |
| Theorems 1 to 3 on what it looks like | Theorem 3 for a class that contains $H^1[0,1]$, or with a tolerance | No. The proofs for $H^1$ and for tame densities are separate |
| Theorems 4 and 5 there | Theorem 5 for all tame densities | Nearly. Only the condition [`GapEnds`](../lean/TameBins/Defs.lean) on the ends is extra. Its comment says that the proof needs it |
| Oracle limits on $\mathbb R$ for $H^1$ and for bounded variation | One class: $f'$ is a square integrable function plus a finite measure. Neither class contains the other on $\mathbb R$. $J$ is finite for the sum, by Hölder's inequality | No limit theorem for it. On $[0,1]$ there is nothing to do for the mean. Almost sure limits with jumps are missing |
| Parts 1 to 3 of Theorem 2 on fitted bins, and the cases of Theorem 5 | One theorem for $w\to0$ and $n^2w\to\infty$. Missing are the widths between about $n^{-7/5}$ and $\log n/n$, and $n^2w$ that grows slower than every power | Only the last step for the middle, conditional |
| Statement 9 and [`price_rate`](../lean/AllowedBins/Main.lean) | A rate for bins of any width at least $a\log n/n$ with a high price, which at $h\asymp n^{-1/3}$ allows any price | No. The two proofs share little |
| Theorems 6.1 and 6.2 of the survey, and the table of rules on equal bins | One theorem: a rule whose score noise has correlation $-\varrho$ with the loss noise loses $\varrho\,\Gamma$ more than $R^*$. At $u=1$ the constant for squared error is also $\frac12$ | For squared error yes, in probability: [`share_law`](../lean/RegularSecond/Share/Main.lean). The means in Theorem 6.1 need a bound on rare samples as well. Likelihood is separate |

### Which conditions on $f$ are needed?

"Needed" means that a counterexample is in the entries. Otherwise I can only say what the proof used.

| Condition | Where | Verdict |
|:--|:--|:--|
| $f\in H^1[0,1]$ for the loss | 1 to 6 | Not needed for 1 and the mean in 2: bounded variation is enough. For few runs $\int f'^2$ is in the formula. For the others it is what the proofs use |
| $I_5<\infty$ | Many bins, runs or nats | Needed. Otherwise the excess is of larger order ([`budget_slow`](../lean/Budget/Main.lean), [`high_information_slow`](../lean/HaarRisk/HighInformation.lean)) |
| $\rho$ bounded below | Allowed edges (3) | Used by the proof. The best $\rho$ for the formula need not satisfy it, and the theorems mix in a little of the uniform density |
| $f>0$ | Order of the count on grids | Some condition at zeros is needed (Paper, AI-refereed, in the [entry](../entries/best-partition.md#5-edges-on-a-grid)) |
| $f>0$ | Fewer bins at almost no cost | Used only for the upper bound: in Lean [`needed_small`](../lean/Tolerance/Small.lean), the lower bound, does without it |
| $f$ bounded below | CART with a floor on counts, balance in counts | Used to turn counts into widths. Statement 9 does without it |
| $f$ positive and $C^1$, not constant | Lower bounds for CART | Used by the proof. Not constant is needed |
| Tame, for the variance and the gap | Theorems 4 and 5 on what it looks like | Some condition is needed ([`noVarianceLimit`](../lean/TwoNormal/NoLimit.lean), [`smoothLargeGap`](../lean/CantorBins/SmoothMain.lean)). Lean uses a list of properties ([`Shape`](../lean/TameBins/Defs.lean)), and definability is one way to get them |
| Exponential function definable | Theorem 3 there | The property behind it, [`LogShape`](../lean/TameBins/Defs.lean), is needed for the part on contents, by the comment in Lean. For the count I do not know |
| Finitely many regular pieces | Theorem 1 on greedy | Used by the proof, which needs only that $f$ is Lipschitz and that in every bin some cut removes a fixed share of the bias ([`OneCut`](../lean/Greedy/RateDescent.lean)). *Not uniform* is not needed, and the entry no longer asks for it |
| Piecewise monotone | Taut string | Used by the proof. I know no counterexample. $H^1$ cannot be replaced by $J<\infty$ ([`steep_end`](../lean/StringEnds/Examples.lean)) |
| (S) | Equal bins | Close to necessary ([`sharp_unit`](../lean/RegularSecond/Counter/Unit.lean)) |
| $C^2$ with $f'\ne0$ | The jump at the critical price | Not needed as stated: flat pieces and Hölder slopes are allowed ([`price_jump_pieces`](../lean/Penalised/FastFlatExample.lean)). Points where $f'=0$ alone are open |

## Words with two meanings, things with two names

Only what a reader of the survey would trip over. The first five rows are settled in the entries, as the last column says. Lean and the notes keep the old words and letters. The rest is open.

| What | Where | Suggestion |
|:--|:--|:--|
| *Tame* | Definable in an o-minimal structure ([what it looks like](../entries/best-partition.md)), finitely many pieces with powers at the ends ([greedy](../entries/greedy.md)), monotone tails with a moment ([Lean, on the line](../lean/LineCount/Basic.lean)). The first allows jumps and poles, the second does not | It is kept for the first. Greedy says "finitely many regular pieces" |
| *Menu* | Allowed edges ([loss](../entries/oracle-loss.md)), a list of partitions (nats), a set of fractions (trees) | Now *allowed edges*, *list of partitions*, *set of fractions* |
| *Price per bin* in least squares | Proportional to the height in the [setting](../entries/width-and-price.md#setting) of width and price, the same for each bin in section 5 there and for [fitted trees](../entries/fitted-trees.md). The two have different critical prices | Now each theorem says which one |
| $\psi$ | Loss per natural length ([one formula](../entries/oracle-loss.md#one-formula)), share of used places ([grids](../entries/best-partition.md#5-edges-on-a-grid)) | Now $\chi$ on grids |
| $R$ | Loss with allowed edges, curve for runs, curve for width and price, risk of equal bins ($R^*$) | Now $B_{\rm edge}$, $B_{\rm run}$, $R(\delta,\lambda)$ and $R^*$, in the [common table](../README.md#symbols) |
| *Not uniform* | In Lean: $f\ne1$ somewhere, not equal to $1$ everywhere, or $f\ne f(0)$ somewhere. The same for a continuous density | One definition in the survey file |
| $\int(f\lvert f'\rvert)^{2/3}$ | [`Information.J`](../lean/Information/Achieve.lean), [`roughness`](../lean/TautString/Basic.lean). Times $C$: [`limitRisk`](../lean/FrequencyRule/Basic.lean), [`freeConst`](../lean/ScoreWeight/Defs.lean), [`oracleC`](../lean/Tolerance/Budget.lean) | One name in the survey file |
| $C_{\rm fix}$ | [`classicalK`](../lean/Information/Classical.lean), [`regularK`](../lean/PseudoRegular/Regional.lean). Times $J$: [`baseline`](../lean/Information/Achieve.lean), [`limitingC`](../lean/PseudoRegular/Constants.lean) | The same |
| $I_5$ and $I_{1/2}$ | [`budgetQ`](../lean/Budget/Defs.lean) and [`scoreJ`](../lean/ScoreWeight/Defs.lean), and [`edgeInt`](../lean/EdgePlaces/Power.lean) for every $p$ | `edgeInt` |
| `rate` | $(f\lvert f'\rvert)^{1/3}$ in [counts of bins](../lean/TameBins/Defs.lean), $(f\lvert f'\rvert)^{2/3}$ in [losses on the line](../lean/LineThreshold/Basic.lean) | Do not cite it by name |

## What a survey can leave out

Nothing here is wrong or worthless. It stays in the entries.

* **Consequences.** The threshold in runs, the exchange rate, and the comparisons of the taut string need one sentence each. The threshold in bins follows too, but is the most quotable form of 3. Keep it, without a proof.
* **Steps of proofs.** The formula for $G$ with $\mathbb E\max(W(t)-t^2)$. Theorem 8 on the loss, reduced to "fine edges may depend on the data". Equal shares of greedy cuts.
* **Cases.** Two halves and hold-out, since the spline rule is stronger and simpler. The last two rows for cuts at every real number. Cases 2 and 3 of random candidate cuts.
* **Rules that attain what 1 already attains.** The slope, the penalty, the average of trees and the likelihood weights: one line and a link. The spline is the easiest to describe.
* **The formula for the number of bins with heavy tails.** The table of examples in the entry says enough.

Do not leave out the independent results only because they are not on the list. The factor four, the value of the hindsight gain, the cost of AIC, the floor for pruning, the failure of CART with small bins, and the jump at the critical price each say something that no other theorem says.
