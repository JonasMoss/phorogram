# Two Cantor densities in Lean: plan

*By an AI agent, 25 December 2026. Work in progress. Statements: [Interface.lean](../lean/CantorBins/Interface.lean). Written proofs: [cantor-densities.md](cantor-densities.md) for the first two goals, [section 3 of this report](../reviews/free-cuts-theorem8.md) for the third.*

The limit theorems for tame densities need some regularity. These densities show it. All live on $[0,1]$, are within $\eta$ of $1$, and are constant on no interval.

| Goal | Density | Claim |
|---|---|---|
| `SlowSlope` | strictly increasing, $C^1$, $P\{f'(X)=0\}\ge1-\eta$ | along some $n_j$ the counts are normal with variance $vn$, not $vP\{f'(X)\ne0\}\,n$ |
| `TwoLimits` | the same, a special one | along other $n'_j$ the variance is $\bigl(qv+(1-q)(2-\frac\pi2)\bigr)n$, $q=P\{f'(X)\ne0\}$ |
| `SmoothLargeGap` | $C^\infty$, $f=1$ on a closed set of measure at least $1-\eta$ | $m^+-m^-\ge j\sqrt{n_j}$ with probability tending to one |

## 1. A shorter proof of stability

For a list $c$ of contents let $L_c(g)$ be the infimum of $\int H^2-2\int Hg$ over the histograms with contents $c$. For fixed $n$ there are finitely many lists, and $|L_c(f)-L_c(g)|\le2\|f-g\|_\infty$, since $\int H=1$. The best lists for $g$ are those with the least $L_c(g)$. **So for each sample there is $\delta>0$ such that $\|f-g\|_\infty\le\delta$ implies that every best list for $f$ is best for $g$** (`Stable`). No limits of partitions are needed.

If the best histogram for $g$ is unique, then $m^+(f)=m^-(f)=m(g)$ for all $f$ this close. As $\delta$ depends on the sample only, for each $n$ and $\epsilon$ one $\delta$ works with probability at least $1-\epsilon$.

## 2. `SlowSlope`

**No generic perturbation is needed.** By `Rigid.unique_best` the best histogram for a positive, strictly monotone $g\in C^2[0,1]$ is unique with probability tending to one. So all stages can be piecewise polynomials, which are in the class `Shape`.

* *Stage $K$.* $g_K$ is strictly increasing, positive, $C^2$ and piecewise polynomial. There are finitely many disjoint *slow* intervals, on which $g_K'$ equals a constant $\beta_K>0$. Off them $g_K$ will never be changed again.
* *$n_K$.* $g_K$ has no flat interval. So by `normalLimit_classic` and `unique_best` there is $n_K$ for which the laws are close to their limits and uniqueness fails with probability at most $\frac1K$. Then choose $\delta_K$ by section 1 and by `CloseLaws`, with $n_K\delta_K$ much smaller than $n_K^{-2}$.
* *Stage $K+1$.* Divide each slow interval into $J$ equal cells. In each cell replace the slope $\beta_K$ by one profile, symmetric about the middle of the cell: it starts at $\beta_K$ with derivative $0$, falls to $\beta_{K+1}\ll\beta_K$, stays there on a middle part of relative length $1-\eta_K$, and returns in the same way, with a bump in between so that the increase over the cell does not change. The symmetry keeps the integral. $\|g_{K+1}-g_K\|_\infty\le C\beta_K/J$ is as small as we like through $J$, and $\|g_{K+1}'-g_K'\|_\infty\le C\beta_K/\eta_K$ does not contain $J$.
* *Limit.* Choose $\beta_K\le2^{-K}\eta\,\eta_K/C$ and $\sum\eta_K$ small. Then $g_K\to f$ in $C^1$. On the intersection of the slow sets $f'=\lim g_K'=0$. Off it $f'=g_K'>0$ from some stage on. $f$ agrees with $g_K$ at the ends of the cells of stage $K$, so it is strictly increasing. All later changes together stay below $\delta_K$.

## 3. `TwoLimits`

Between $g_K$ and $g_{K+1}$ put $\hat g_{K+1}$, the same with middle slope exactly $0$, and choose $n'_{K+1}$ for it, before $\beta_{K+1}$. It has $J$ flat intervals in each slow interval, so its laws are close to the mixed normal law if $J$ and then $n'$ are large (`normalLimit` with its Rayleigh terms, and the central limit theorem). $f$ is strictly increasing. So its best histograms have no free cuts, by the balance. They have best lists of $\hat g_{K+1}$, by section 1. What is left is:

> **Lemma.** Let $\hat g$ be a nondecreasing density of the class. If a best list for $\hat g$ is best for strictly increasing densities arbitrarily close to $\hat g$, then its length is $m^+(\hat g)-o(\sqrt n)$ in $L^2$.

A best histogram of $\hat g$ that is a limit of best histograms of strictly increasing densities has a knot at every meeting inside a flat interval. And up to $o(\sqrt n)$ the meetings in a flat interval do not depend on the choice of the best histogram.

## 4. `SmoothLargeGap`

**Done:** `smoothLargeGap` in [SmoothMain.lean](../lean/CantorBins/SmoothMain.lean). The final proof is shorter than the plan below and is written in [smooth-gap-lean.md](smooth-gap-lean.md).

By the gap law `Last.gapLaw` stage $K$, with many short flat intervals of probabilities $p_k$, has $m^+-m^-\approx\sqrt n\sum\sqrt{p_k}R_k$, and $\sum\sqrt{p_k}\ge\sum p_k/\max\sqrt{p_k}$ is as large as we like. So Lemmas C, D and E of the written proof are not needed. What remains is that later changes of $f$, inside new small gaps and with integral $0$ in each, do not destroy this at the old sample sizes: Lemmas A and B there. The stages must be in `Shape` and `GapEnds`.
