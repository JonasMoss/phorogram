# Work for a second person or model, in parallel

This page is self-contained. It lists what is finished, what is paused and should be left alone, and tasks that nobody works on. Branch: `claude/optimistic-brown-l8xkws`. Please work on a new branch that starts from it, in new files, and do not edit the files of the paused packages.

## 1. The setting

$X_1,\dots,X_n$ are iid from a density $f\in H^1[0,1]$ ($f$ absolutely continuous, $\int f'^2<\infty$, zeros allowed). A histogram $H$ has any finite set of knots and the empirical bin masses. The oracle minimizes $\|H-f\|_2^2$ over all knots, with knowledge of $f$ and the sample. $T=n^{1/3}$, $L_*$ is the infimum of the loss. It is often not attained, so $m$ is the number of occupied bins of any histogram within $o(n^{-7/3})$ of $L_*$. On a grid minimizers exist.

**Proved in Lean** ([inventory](../COUNT-LEAN.md), no `sorry`, standard axioms only, no human has read the proofs):

* $n^{2/3}\,\mathbb E L_*\to C\int(f|f'|)^{2/3}$, on $[0,1]$ and for $H^1(\mathbb R)$. $C\approx0.219$ by simulation.
* $m/n^{2/3}\to\kappa\int(f|f'|)^{1/3}$ in probability and in mean. $\kappa\approx0.52$ by simulation.
* The share of bins with $k$ observations tends to $e^{-k}k^{k-1}/k!$, if $f$ is not uniform.
* $L_{K_n}/L_*\to1$ in probability if and only if $K_n/n^{1/3}\to\infty$, where $L_K$ is the least loss with at most $K$ bins (`threshold_iff`). Yet histograms close enough to $L_*$ have at least $cn^{2/3}$ occupied bins.
* `data_driven_count`: one histogram computed from the sample, fitted to a linear spline chosen by cross-validation, has all three properties for every such $f$.
* Grids with $G$ cells: the sharp risk as soon as $G/T\to\infty$. For $G/T\to\lambda$ the risk tends to $\int(f|f'|)^{2/3}\varphi(\lambda\rho/\theta)$, $\theta=(f'^2/f)^{1/3}$, also for allowed knots with density $\rho\ge c>0$ (`placed_critical_risk`).
* For $T\le G\le n^{3/4}$ and $f>0$ on $[0,1]$, not uniform: the least and the largest count both have order $n^{4/15}G^{1/5}$ in mean (`grid_count_order`). The lower bound holds for every nonuniform $f$, with no condition on the zeros (`grid_lower_mean`). The upper bound allows zeros of power type with exponent below 2 (`grid_count_order_zero`). For $f=\frac12+x$ the least count has this order up to $G=n^{8/9}$ (`fine_grid_order`).

Here $\varphi(r)$ is the least cost per unit length of $\sum(L^3/12+(\Delta W)^2/L)$ over partitions with ends in the mesh $\frac1r\mathbb Z$, $W$ a Brownian motion, and $C$ is the same without the mesh. $\varphi(r)\to C$ (`phi_tendsto` in [StatementAudit](../lean/StatementAudit.lean), and `placed_limit_words` there is the limit above in this form). *Lean defines $C$, $\kappa$ and $\varphi$ with sums of independent normal variables on lattices. That these are the constants of the Brownian problem is proved on paper only.*

The statements were audited by a second agent: [statement-audit](../reviews/statement-audit.md).

## 2. In progress, please leave alone

| Work | Files |
|---|---|
| Lean, stage 5 of `PhiLaw` (Corollary 10, [plan](phi-law-finite.md) section 10, [referee](../reviews/phi-law-stage5-referee.md): ready). Statements in [phi-law-stage5.lean](wip/phi-law-stage5.lean). Decide again after stage 5 | `oracle/lean/PhiFinite`: part A `Kink*`, part B `Twin*`, part C `Short*`, `End*`, part D `Run*`, `Corollary*` |
| Cleanup of names, duplicates and long lines in the older Lean libraries | `oracle/lean`, not `PhiFinite`, `MeshExcess`, `SharpRisk`, `SharpCount` |

Finished: the simulations for `PhiLaw` ([result.txt](../sim/philaw/result.txt)): Lemma 9 is supported, and the local law holds knot by knot at long bins. The gap in $D(r)$ comes from knots with short bins, stages 1 to 4 for `PhiLaw` (`flat_clusters_rare`, check with `oracle/lean/PhiFiniteCheck.lean`) in `oracle/lean/PhiFinite`, three readings of the paper proof of `PhiLaw` ([phi-law-finite.md](phi-law-finite.md), [referee](../reviews/phi-law-referee.md)): stages 1 to 4 are ready for Lean, stages 5 to 10 have no exact statements yet, the same constant for the variance for densities with smooth peaks (`count_clt_smooth` in `oracle/lean/CountClt/PeakLimit.lean`), the normal limit of the count for densities with smooth peaks (`count_normal_bumpy` in `oracle/lean/CountClt/PiecesApprox.lean`), one constant for the variance of the count (`count_clt_normal` in `oracle/lean/CountClt/LimitFinal.lean`), the exact constants for few bins without hypothesis (`few_bins` in `oracle/lean/PriceLimit/FewBins.lean`), the normal limit of the count for monotone densities (`count_normal` in `oracle/lean/CountClt/Normal.lean`), the order of the number of bins within a tolerance (`oracle/lean/Tolerance/Small.lean`, `Order.lean`), no histogram rule is uniformly sharp on the Lipschitz class (`oracle/lean/NoUniform`), the best menu from the same sample (`oracle/lean/SampleMenu`), exact constants for few bins and for tolerances, given the limit of $s^{-5/6}(P(s)-C)$ (`oracle/lean/PriceLaw`), one rule is uniformly sharp on Hölder classes and on compact sets (`oracle/lean/Uniform`), the forced knot, the ballot lemmas and the passage from the Poisson model for the normal limit (`oracle/lean/CountClt`), the number of bins within $\delta n^{-2/3}$ of the oracle (`oracle/lean/Tolerance`), few knots (`oracle/lean/FewKnots`), one rule from the sample almost surely (`oracle/lean/SplineSure`), the exact loss with at most $\lambda n^{1/3}$ bins (`oracle/lean/Budget`), the lower bound for all menus (`oracle/lean/MenuLower`), the almost sure theorems (`oracle/lean/AlmostSure`), the lower bound on grids for densities with zeros (`oracle/lean/GridH1`), and the order $r^{-1/2}$ of $\varphi(r)-C$ with its consequence for long menus (`oracle/lean/MeshExcess`, `mesh_excess_order`, `menu_order`).

## 3. Open tasks, in order of preference

The plan for the next five tasks is [next-plan.md](next-plan.md). Its section E corrects question (a) of Task 1 below.

**Task 1. A stress test inside $H^1$ (theory, then a simulation).** The theorems hold for each fixed $f$. They are not uniform over balls in $H^1$. Take $f_n=f_0+$ bumps of random sign, width $w=bn^{-1/3}$, height $h$ with $nh^2w/f_0=\tau$ fixed. $\int f_n'^2$ stays bounded, the signs cannot be learned, and every estimate of $f_n$ has an error of order $n^{-2/3}$, like the oracle.
Questions: (a) Is there $c>0$ such that every histogram computed from the sample has $\sup_{f\in\mathcal F}\mathbb E\|\hat H-f\|^2/\mathbb EL_*(f)\ge1+c$ for all large $n$, where $\mathcal F$ is a ball in $H^1[0,1]$? (b) What is the order of the largest ratio, and is it bounded? (c) The local Gaussian model for the worst $\tau$ and $b$. A clean statement of (a) would show that "sharp for each $f$" cannot be made uniform. Background: section 2 of [placement.md](placement.md). Nothing is proved here.

**Tasks 2 and 3: done.** $\varphi(r)>C$ and the existence and uniqueness of the best placement are verified in Lean (`sharpC_lt_phi`, `best_placement`).

**Task 3b: refereed.** Two reports on [score-knots.md](score-knots.md), all repairs made. Three parts written afterwards have no second reader: Theorem 11(c), Lemma 5.1(c) and the lower bounds on the line at the end of Theorem 13. The plan for Lean is [menu-plan.md](menu-plan.md).

**Task 4. A referee report on the statements.** Lean checks proofs, not whether the statements say what we want. Read `oracle/lean/SharpCountCheck.lean`, `data_driven_count` in `oracle/lean/SharpCount/SharpMean.lean` and all definitions below them (`H1Density`, `FreePartition`, `occupied`, `sizeCount`, `histLoss`, `sharpC`, `countC`), and compare with section 1 above. Report anything that is weaker, vacuous or different.

**Task 5. A complete simulation of score-weighted knots.** `oracle/sim/placement/rule.py` tests the placement only: the histogram is fitted to the true $f$. Missing is the full procedure, where the same pilot gives the weights $|\hat g'/\hat g|^{2/3}(X_i)$ and is the target of the fit. Compare with uniform grids and quantiles at the same $G$, and with the oracle at the same $n$.

**Task 6. Fluctuations of the count.** The order of $\operatorname{Var}m$ and a normal limit for general $f$. This is open. In progress, see section 2. See [unit-interval-plan.md](unit-interval-plan.md).

## 4. Practical

* Lean: run `lake exe cache get` once, then `lake build <package>`, for example `lake build SharpCount GridGeneral`. The check files `oracle/lean/*Check.lean` print the axioms: `lake env lean oracle/lean/SharpCountCheck.lean`.
* Mark each claim as proved in Lean, proved on paper, or heuristic. New notes go in `oracle/notes`.
* More background: [handoff.md](handoff.md), [grid-general.md](grid-general.md), and the open issues of the repository.
