# Two Cantor densities in Lean

*By an AI agent, 25 December 2026. **Done:** all three theorems are proved in Lean, without `sorry`, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. Statements: [Interface.lean](../lean/CantorBins/Interface.lean). Check with `lake env lean oracle/lean/CantorBinsCheck.lean`. The text of this note has not been refereed. A longer first proof of Theorem A, [refereed](../reviews/cantor-referee.md) by an AI agent, is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/cantor-densities.md) of a deleted note. It also gives $|f'|\le\eta$ (**Paper**). Sections 5 to 7 are not in Lean.*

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

## 5. Generic uniqueness

Two lemmas of the first proof that other notes use (**Paper**, AI-refereed). $n$ is fixed. Partitions are those of the closed class of [step-counts.md](step-counts.md), section 1. $A$ is the integral of the histogram $H$. A *contact* is a point inside an occupied bin at which $A$ equals the empirical distribution function.

**Lemma 1 (no contact on a monotone stretch).** Let $P$ be a minimizer for a density $f$ and let $x$ be a contact inside a bin $B$, in a gap between observations. Then the averages $\bar f_1,\bar f_2$ of $f$ over the two parts of $B$ are equal. So there is no such contact if $f$ is strictly monotone.

*Proof.* A knot at the contact does not change $H$. Move this knot by $z$. By the split identity ((I3), first form in (2.1) of [borel-law.md](borel-law.md)) the change of the loss is linear in the shift to first order, with a factor $\bar f_2-\bar f_1$, and the shift may have either sign. So the factor is $0$ at a minimizer. $\square$

**Lemma 2 (generic uniqueness).** Let $g$ be a density and $\varphi_1,\varphi_2,\dots$ bounded functions with mean zero. For $\theta$ in a cube $\prod[-\epsilon_i,\epsilon_i]$ with $\sum\epsilon_i\|\varphi_i\|_\infty$ small let $g_\theta=g+\sum\theta_i\varphi_i$. Then for almost every $\theta$, almost surely in the sample, all minimizers $H$ for $g_\theta$ have the same numbers $\int H\varphi_i$, $i\ge1$.

*Proof.* Fix the sample. $\Phi(\theta)=\min_H(\int H^2-2\int Hg_\theta)$ is a minimum of affine functions of $\theta$, so it is concave. In each coordinate it is differentiable except at countably many points. Where it is, the derivative in $\theta_i$ is $-2\int H\varphi_i$ for every minimizer $H$. Use Fubini's theorem for the product of $\theta$ and Lebesgue measure on $[0,1]^n$. The law of the sample depends on $\theta$ but is absolutely continuous. $\Phi$ is an infimum over partitions with rational knots, so it is jointly measurable. One null set of $\theta$ serves all $n$. $\square$

**Consequence.** If all $g_\theta$ are strictly increasing and the $\varphi_i$ are dense in $L^2$ among the functions of mean zero, then for almost every $\theta$ the best partition is almost surely unique: $H$ is unique by Lemma 2, and there are no contacts. A contact exactly at an observation has probability zero for almost every $\theta$, see the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/cantor-densities.md).

## 6. Simulation: which constants can occur

Local model: many plateaus with $M$ expected observations each. The step between neighbours is $\delta$ (relative), and $t=M\delta^2$ says how visible it is. *Stairs*: every step goes up. *Up and down*: the steps alternate. A Cantor-type set can look like either at some sample size, since the steps can be put in its gaps. The density on the plateaus is then not quite constant, but the sample does not see it.
$\operatorname{Var}m/n$, standard errors in brackets. Code: [profiles.cpp](../sim/countlaw/profiles.cpp).

| $t$ | Stairs, $M=100$, 30 plateaus | Up and down, $M=100$ | Up and down, $M=40$ |
|---:|---:|---:|---:|
| 0.3 | | | 1.34 (0.03) for 60 plateaus, 1.71 (0.05) for 100 |
| 1 | 0.41 (0.01) | 1.22 (0.04) for 100 | 1.13 (0.02), 1.40 (0.03), 1.44 (0.05) for 30, 60, 100 |
| 3 | 0.40 (0.01) | 0.65 (0.01) for 30 | |
| 10 | 0.39 (0.01) | 0.38 (0.01) for 100 | |
| 100 | 0.40 (0.01) | 0.40 (0.01) for 30 | |
| 1000 | 0.40 (0.01) | 0.39 (0.01) for 30 | |

* **Clearly visible steps** give what separate flat pieces give: $0.39$ for $M=100$, with limit $2-\frac\pi2=0.429$ as $M\to\infty$.
* **Stairs** show no clear dependence on $t$. $v$ and $2-\frac\pi2$ are too close to be told apart here. In the same program a straight slope gave $0.43$ to $0.45$ $(0.01)$ with 50 to 200 observations per block, against $v\approx0.375$ from other simulations with larger blocks. So constants from this program should not be trusted to better than about $0.07$.
* **Steps up and down that are just barely visible give three to four times as much.** This agrees with the square waves in [variance-all.md](variance-all.md), section 10. The oracle can follow the steps or ignore them over a long stretch, and the two choices have different counts. For $t\le1$ the value still grows with the number of plateaus, so the entries for $t=0.3$ are probably too small.

So the variance ratio of one density can plausibly move between about $0.4$ and more than $1$ as $n$ grows. This does not need $v\ne2-\frac\pi2$. It is not proved: Theorem A uses that $f$ is monotone (Lemma 1).

## 7. What to expect in general (heuristic)

* **Normal limit.** If $f$ is constant on no interval, every interval becomes visible sooner or later. So the stretches that act as one block should have probabilities tending to $0$, and $(m-\mathbb Em)/\operatorname{sd}(m)\Rightarrow N(0,1)$ should hold for every such $f\in H^1[0,1]$. Missing is the bound for the variance on a set of small probability, as in [variance-all.md](variance-all.md), section 12.
* **The constant.** $\operatorname{Var}m/n$ is an average over the sample of a number that depends on what $f$ looks like at the scale of a block. A straight line gives $v$, whatever its slope. If $f'(x)\ne0$ one sees a straight line for large $n$. Where $f'=0$ one may see anything, and different things for different $n$.
* **$f'\ne0$ almost everywhere is not necessary for $v$.** Put $2^j$ equal rises of height $\asymp2^{-j}/j^2$ into the gaps of generation $j$, with gaps of length $\asymp2^{-j}/j^{3/2}$. Then $f\in C^1$ and $f'=0$ on a set of positive probability. At a block length $2^{-J}$ the rises of all generations after $J$ add up to a slope of order $\frac1J$, while one generation has $\frac1{J^2}$. So near most points $f$ looks straight at every large $n$, and $\operatorname{Var}m\sim vn$ is to be expected.
