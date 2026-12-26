# Two Cantor densities in Lean

*By an AI agent, 25 December 2026. **Done:** all three theorems are proved in Lean, without `sorry`, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. Statements: [Interface.lean](../lean/CantorBins/Interface.lean). Check with `lake env lean oracle/lean/CantorBinsCheck.lean`. The text of this note has not been refereed. The first written proof of Theorem A is in [cantor-densities.md](cantor-densities.md). The one here is shorter.*

The limit theorems for tame densities need some regularity. These densities show it. $m^-\le m^+$ are the least and the greatest number of occupied bins of a best histogram, with bins that partition $[0,1]$. $v$ is the constant of the normal limit.

> **Theorem A** (`cantor`, with `slow_slope` and `two_limits`). For every $0<\eta<\frac12$ there is a strictly increasing density $f\in C^1[0,1]$ with $|f-1|\le\eta$ and $q:=P\{f'(X)\ne0\}\le\eta$, such that for both $m=m^\pm$, with second moments,
>
> * along some $n_1<n_2<\cdots$: $(m-\mathbb Em)/\sqrt n\Rightarrow N(0,v)$, and $\Pr(m^-=m^+)\to1$,
> * along some $n_1'<n_2'<\cdots$: $(m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\;qv+(1-q)(2-\tfrac\pi2)\bigr)$.

> **Theorem B** (`smoothLargeGap`). For every $0<\eta<\frac12$ there is a density $f\in C^\infty[0,1]$ with $|f-1|\le\eta$ that is constant on no interval, with $f=1$ on a set of measure at least $1-\eta$, and $n_1<n_2<\cdots$ with $\Pr(m^+-m^-\ge j\sqrt{n_j})\to1$.

For tame $f$ that is constant on no interval the theorems give the variance $qv$, and $m^+-m^-=o(\sqrt n)$. Theorem A does not say that its two variances are different. For this one needs $v\ne2-\frac\pi2$, which is likely and not proved. But the first variance is $v$ and not $qv$, and $q\le\eta$ is as small as we like.

The proof of Theorem B is in [smooth-gap-lean.md](smooth-gap-lean.md). The rest of this note is about Theorem A.

## 1. Two facts for fixed $n$

**Stability** (`stable`). For a list $c$ of contents let $L_c(g)$ be the infimum of $\int H^2-2\int Hg$ over the histograms with contents $c$. For fixed $n$ there are finitely many lists, and $|L_c(f)-L_c(g)|\le2\|f-g\|_\infty$, since $\int H=1$. The best lists for $g$ are those with the least $L_c(g)$. So for each sample there is $\delta>0$ such that $\|f-g\|_\infty\le\delta$ implies that every best list for $f$ is best for $g$.

**Close laws** (`close_laws`). If $\|f-g\|_\infty\le\delta$ on $[0,1]$, the probability of an event for $n$ observations changes by at most $n\delta$.

So a property of the counts at a fixed $n$, which holds with high probability for $g$, passes to all densities close enough to $g$. How close depends on $n$.

## 2. Two requirements

**A positive slope** (`smooth_near`). Let $g$ be a density on $[0,1]$ with $g'>0$, with finitely many analytic pieces and $g'\in C^1$. By the normal limit for the class `Shape` and by `Rigid.unique_best` there is $n\ge K$ at which the laws of $m^\pm$ are within $\frac1K$ of $N(0,v)$, and $m^-=m^+$ with probability at least $1-\frac1K$. By section 1 this holds for all strictly increasing $f$ close enough to $g$. *No generic perturbation of $g$ is needed*, since `unique_best` holds for each such $g$.

**A staircase** (`staircase`). *For each $\epsilon>0$ there is $\rho>0$ with this property. Let $g$ be a bounded density on $[0,1]$ of the class `Shape` whose flat intervals have probabilities $p_k\le\rho$, and $q=P\{g'(X)\ne0\}$. For all large $n$ there is $\delta>0$ such that both counts of every strictly increasing $f$ with $\|f-g\|_\infty\le\delta$ are within $\epsilon$ of $N(0,qv+(1-q)(2-\frac\pi2))$.*

*Proof.*
1. A strictly increasing density has no free cuts: a best histogram meets the data at its knots only (`no_meet`). Let $f_j\to g$ be such densities with best histograms with the same contents. A subsequence has a limit. It is best for $g$, and it is *full*: inside of its occupied bins it does not meet the data, except at an observation (`full_limit`).
2. On a flat interval all best histograms meet the data at the same places up to $o(\sqrt n)$, and almost surely a line with a slope that is not zero meets the grid of integers at no more than two observations. So a full best histogram has at least $m^+(g)-\epsilon\sqrt n$ bins (`flat_full`, `stair_count`). The error is small in $L^2$ too (`stair_error`).
3. So both counts of $f$ behave as $m^+(g)$ (`near_law`). The normal limit for $g$ has the limit law $N(0,qv)$ plus $\sum\sqrt{p_k}(R_k-\sqrt{\pi/2})$, with independent Rayleigh variables. If all $p_k$ are small this is nearly normal with variance $qv+(1-q)(2-\frac\pi2)$, by a product estimate for characteristic functions (`clt`). $\square$

## 3. The construction

**One formula for the next slope.** Let $h>0$ be the slope of the present stage and $\beta>0$ a level. The new slope is
$$h(x)\Bigl(1+a\,\chi\bigl(\tfrac{h(x)}\beta\bigr)\,u(Jx)\Bigr).$$
Here $\chi=1$ on $(-\infty,1]$ and $\chi=0$ on $[2,\infty)$, and $u$ has period $1$ and mean $0$. $u=-1$ on all but a share $\eta_K$ of each period, and there it has one high bump (`wave`: a constant times the square of the positive part of $\cos2\pi t-\kappa$, minus $1$).

* With $a=1$ the new slope $t$ is zero at most places where $h\le\beta$. This is a **staircase** with many short steps.
* With $a=1-\rho$ it is $\rho h$ there. This is the **next stage**, and it is close to the staircase if $\rho$ is small.
* Slopes of at least $2\beta$ do not change.

No cells and no list of intervals are needed, and no symmetry: **fast waves cancel.** By partial integration $\int_0^xg(t)u(Jt)\,dt\to0$ uniformly in $x$ for $J\to\infty$, for each $g\in C^1$ (`wave_cancel`). So the density changes as little as we like, if $J$ is large. The slope changes by at most $2\beta\|u\|_\infty$, for every $J$.

**Order of the choices** (`next_stage`).
$$h_K\to n_K\to\delta_K\to\beta_K\to J\to t_K\to n_K'\to\delta_K'\to\rho\to h_{K+1}$$
Each uses earlier ones only. $n_K$ is from the first requirement for $h_K$, and $n_K'$ from the second one for $t_K$. In particular $J$ is chosen so that the steps are short enough for `staircase`. All later densities stay within $\delta_K$ and $\delta_K'$. (In Lean $\beta_K$ is chosen at the end of the stage before.)

**The limit** (`tower`). The slopes converge uniformly to some $h\ge0$, so $f\in C^1$. Where $h_K\ge2\beta_K$ for some $K$, the slope does not change any more, so $f'>0$. Where $h_K\le\beta_K$ for all $K$, $f'=0$, as $\beta_K\to0$. A step takes only a set of small measure out of $\{h_K\le\beta_K\}$, so $f'=0$ outside of a set of small measure. Each interval contains a top of a bump of some stage, where the slope stays positive. So $f$ is strictly increasing.

$f$ meets both requirements for every $K$. The probabilities $P\{t_K\ne0\}$ tend to $P\{f'\ne0\}$, so the variances along $n_K'$ converge to the one in the theorem. $\blacksquare$

## 4. Files

All in [oracle/lean/CantorBins](../lean/CantorBins), about 6,300 lines.

| Files | Content |
|---|---|
| [Interface](../lean/CantorBins/Interface.lean), [Tools](../lean/CantorBins/Tools.lean) | statements, section 1 |
| `Stair*`, last file [StairMain](../lean/CantorBins/StairMain.lean) | the staircase in section 2 |
| `Slow*`, last file [SlowTower](../lean/CantorBins/SlowTower.lean) | section 3 |
| [TwoMain](../lean/CantorBins/TwoMain.lean) | Theorem A |
| `Smooth*`, last file [SmoothMain](../lean/CantorBins/SmoothMain.lean) | Theorem B |
