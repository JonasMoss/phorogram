# One density, two normal limits with different variances

*By an AI agent, 26 December 2026. No human has checked this note.*

**Status.**

* *In Lean* the theorem is proved: `twoVariances` in [Main.lean](../lean/TwoNormal/Main.lean), only without $|f'|\le\eta$. Section 7 has the table.
* *Paper:* the bound $|f'|\le\eta$. Sections 2 to 5 give the idea of each step, under the names used in Lean. A full written proof by the same route, read by nobody, is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/variance-constant.md).
* *Refereed by two AI agents* ([first report](../reviews/variance-constant-referee.md), [second report](../reviews/variance-constant-second-referee.md)): earlier versions with a longer proof. The theorem (with $C^1$ in place of $C^\infty$ and $\sigma^2=\operatorname{Var}L_\alpha$) and Theorem 1 were found correct, after small repairs. Numbers of steps, lemmas and equations in the reports are those of the old text.

Notation as in [cantor-lean.md](cantor-lean.md) and [variance-general.md](variance-general.md) = [V]. $m^-\le m^+$ are the least and the greatest number of occupied bins of a best histogram with bins that partition $[0,1]$. $v$ is the constant for densities with $f'\ne0$, and $2-\frac\pi2$ the one for flat pieces.

## 1. The theorem

> **Theorem** (`TwoVariances`). There is a number $\sigma^2>2-\frac\pi2$ with this property. For every $0<\eta<\frac12$ there is a density $f\in C^\infty[0,1]$ with $|f-1|\le\eta$, $|f'|\le\eta$ and $q:=P\{f'(X)\ne0\}\le\eta$, constant on no interval, such that for both $m=m^\pm$, with second moments,
>
> * along some $n_1'<n_2'<\cdots$: $\ (m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\ qv+(1-q)(2-\frac\pi2)\bigr)$,
> * along some $n_1<n_2<\cdots$: $\ (m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\ qv+(1-q)\,\sigma^2\bigr)$.
>
> Along both sequences $m^+-m^-=o(\sqrt n)$ in $L^2$.

$\sigma^2$ is the same for all $\eta$. The density, $q$ and the two sequences depend on $\eta$.

**So $\operatorname{Var}m/n$ has no limit** (`noVarianceLimit`)**.** The two variances differ by $(1-q)(\sigma^2-2+\frac\pi2)$, and $v$ cancels. Theorem A of [cantor-lean.md](cantor-lean.md) needs $v\ne2-\frac\pi2$ for this. That inequality stays open. The price is that $f$ is not monotone. An analytic density cannot do this: it is constant or has $f'\ne0$ up to finitely many points, and then each count has one limit law (Lean: `hasNormalLimit`).

**The idea.** Put one narrow bump of mean zero into the middle of a flat piece, just barely visible for this $n$. The oracle either ignores it or puts a knot next to it. In the second case the curve is tied to the data there and meets them more often. This happens mostly when the count is already large, so the variance grows.

**The profile.** Let $E(t)=e^{-\log^2t}$ for $t>0$ and $E(0)=0$. Each derivative of $E$ is $E$ times a polynomial in $\log t$ and $\frac1t$, so $E\in C^\infty[0,\infty)$, and all derivatives are $0$ at $0$. Let
$$
\beta(t)=c_0\,\sin(2\pi t)\,E(t)E(1-t)\ \text{ on }[0,1],\quad0\text{ elsewhere},\qquad\int\beta^2=1 .
$$
So $\beta\in C^\infty(\mathbb R)$, it is odd about $\frac12$, $\int\beta=0$, and $\int|\beta|\le1$. ($c_0\approx7.83$.) Let $\beta_0=\int_0^{1/2}\beta>0$.

**The limit on a flat piece.** Let $x=\frac12|G|$ with a standard normal $G$, and let $\tau\ge0$ be a random variable that is independent of $x$. Given $x$ and $\tau$ let $L_\tau$ be the sum of two independent variables, both with the tail
$$
\Pr(\,\cdot>l)=e^{-l^2-2lx'},\qquad x'=0\text{ if }4x^2<\tau\ (\textit{pinned}),\qquad x'=x\text{ if not}.\tag{T}
$$
$L_\tau$ is the number of bins, divided by the root of the number of observations. $x$ is the size of the deviation of the data in the middle, and the two variables belong to the two halves. $\tau$ is what a knot near the bump gains, and $4x^2$ what it costs.

> **Theorem 1** (`pin_variance_mixture`). $\operatorname{Var}L_0=2-\frac\pi2$, and $\operatorname{Var}L_\tau>2-\frac\pi2$ if $\Pr(\tau>0)>0$.

In the proof $\sigma^2=\operatorname{Var}L_\tau$, where $\tau$ is a limit in law of the gain at a bump, along a sequence of sample sizes (Proposition 10).

**What $\sigma^2$ should be.** For a path $W$ on $\mathbb R$ and $\alpha>0$ let
$$
Q_\alpha(W)=\inf_{x_0<\dots<x_r,\ r\ge0}\Bigl\{\sum_{i=1}^r\Bigl[\frac{(W(x_i)-W(x_{i-1}))^2}{x_i-x_{i-1}}+\alpha^2\int_{x_{i-1}}^{x_i}(\beta-\bar\beta_i)^2\Bigr]+\alpha^2\int_{\mathbb R\setminus[x_0,x_r]}\beta^2\Bigr\},\tag{1}
$$
with $\bar\beta_i$ the mean over $[x_{i-1},x_i]$, and let $L_\alpha$ be $L_\tau$ for $\tau=\alpha^2-Q_\alpha(W)$ with a Brownian motion $W$. For the bump $\alpha\beta$ of section 4 $\sigma^2$ should be $\operatorname{Var}L_\alpha$, and the simulations in section 6 use this: $\sigma^2\approx0.53$ for $\alpha=1$, against $2-\frac\pi2\approx0.429$. This identification is not proved here, and nothing below uses it (the version of this file in commit 604c838 has an argument).

## 2. Theorem 1

$\tau$ may be taken constant, since $\operatorname{Var}L_\tau\ge\mathbb E\operatorname{Var}(L_\tau\mid\tau)$. For $\tau=0$ a direct integration gives $\Pr(L_0>z)=e^{-z^2/2}$, a Rayleigh variable. For $\tau>0$ let $a=\frac12\sqrt\tau$. Pinning raises the mean by some $2w(a)$ and the second moment by some $2u(a)$, so with $m_0=\sqrt{\pi/2}$
$$\operatorname{Var}L_\tau-\operatorname{Var}L_0=2w\Bigl(\frac uw-2m_0-2w\Bigr).$$
For $a=\infty$ the difference is $0$ again: then $L_\tau$ is a sum of two independent variables with tail $e^{-l^2}$, each with variance $1-\frac\pi4$. Since $u/w$ decreases in $a$ and $w$ increases, the bracket is positive for $0<a<\infty$.

## 3. From a density to its neighbours

A *shape* is a smooth density $g$ on $[0,1]$ with values in $[\frac14,\frac74]$, such that finitely many points cut $[0,1]$ into pieces on which $g$ is constant, or strictly monotone and convex or concave. The maximal constant pieces are its *flats*, the others its *slopes*. $\mathcal T(g,\rho)$ (`Tilted`) are the densities $g+r$ with $|r|\le\rho$, where $r$ is constant on each slope and a tiny tilt $\kappa+\delta(x+e(x))$ on each flat, $0<\delta\le\rho$, $|e|\le\rho$.

A *contact* of a best list of knots is a place inside an occupied bin where the fitted polygon meets the data. There the density has the same mean over both parts of the bin (`meet_mean`). So two contacts of one bin, or a contact and an end, cannot lie in one tilted flat or one slope together with a third such place (`spot_cut`).

* **Lemma 2** (`near_full`). *For almost every sample there is $\rho>0$ such that each best list for $f\in\mathcal T(g,\rho)$ has the same number of bins as some best list for $g$ with at most $C_g$ contacts.* By compactness: if not, lists for $f_j$ converge to one for $g$. Any seven of its contacts have a cut between flats and slopes among them, or three of them contradict the equal means.
* **Proposition 3** (`nearLaw`). *If all best lists for $g$ with at most $C_g$ contacts have about $V$ bins, then $m^\pm$ under every $f$ close enough to $g$ has the law of $V$ under $g$, in mean square.* $n$ is fixed here, and samples from $f$ and $g$ can be coupled.

## 4. One stage

$h$ is a shape with values in $[\frac12,\frac32]$, with flats $J_k$ of probabilities $p_k$, all small.

**The first kind of stage, no bumps** (`firstStage`). Here $V=m^+(h)$: a list with few contacts becomes one without contacts if each of them is made a knot, and a list without contacts uses nearly all free cuts ([cantor-lean.md](cantor-lean.md), section 2). By the normal limit for shapes the law is close to $N(0,qv+(1-q)(2-\frac\pi2))$, since many small Rayleigh terms add up to a normal one.

**The second kind of stage.** Let $\theta=\frac1{\log n}$. Into the middle $\mu$ of each flat, where $h=c$, put a bump of height of order $c/\sqrt{n\theta}$ and width $\theta/c$. All its derivatives tend to $0$. It sits in a *zone* $Z$ around $\mu$ which is much longer than the bump, but holds a share of the flat that tends to $0$.

1. *The slopes do not notice the bumps* (**Lemma 5**, `outerCount`). Outside of the flats the number of bins is, up to $o(\sqrt n)$, one function $R$ of the data there, for all densities that agree with $h$ outside of the flats and give them the same probability. The reason is that on a slope all best lists share many forced knots.
2. *The decision* (**Proposition 6**, `Decide.decision`). Let $T$ be the deviation of the data at $Z$ from the chord over the flat, divided by the root of the number of observations on it. Let $\tau_n\in[0,\alpha^2]$ be the greatest gain from knots near the bump. A knot in $Z$ forces the curve to go through the data there, and this costs $4T^2$. So the best lists have a knot in $Z$ if $4T^2<\tau_n$, and none if $4T^2>\tau_n$, up to small errors. Ties are rare (`Ties.noTie`).
3. *The curve* (**Proposition 7**, `flatLines`). With a knot in $Z$ the knots on the flat are near the two chords over its halves. With none they are near the chord over the whole flat.
4. *The count* (**Proposition 8**, `flatCount`). So the number of bins on the flat is, up to $o(\sqrt n)$, the number $S$ of crossings of the data with these chords.
5. *Crossings of a line* (**Lemma 9**, `halfMoments`). For $k$ uniform observations on $[0,1]$ let $M$ be the number of meetings with the line $t\mapsto dt$, $d\ge k$. Then, exactly,
$$\Pr(M\ge l)=\Bigl(\frac kd\Bigr)^l\prod_{i<l}\Bigl(1-\frac ik\Bigr)$$
   (`tail_closed`), by the ballot theorem and induction. If $(d-k)/\sqrt k\to D$, of either sign, then $\Pr(M\ge x\sqrt k)\to e^{-x^2/2-x|D|}$. This is the tail (T).
6. *The moments* (**Proposition 10**, `pinMoments`). Along a sequence $n_i$ the law of $\tau_n$ converges to that of some $\tau$ with $\Pr(\tau>0)>0$. In the limit $\tau$ is independent of $T\sim N(0,\frac14)$, since $\tau_n$ depends only on the few observations in the zone. So $S/\sqrt m$ has the mean $\mathbb EL_\tau$ and the variance $\sigma^2=\operatorname{Var}L_\tau$ in the limit, where $m$ is the number of observations on the flat.
7. *The sum* (**Lemma 11**, `lawLimit`; **Proposition 12**, `secondStage`). Given the data on the slopes and the numbers of observations on the flats, the $S_k$ are independent. Their centred sum has a limit that does not depend on what is given. So $R+\sum_kS_k$ is close to $N(0,qv+(1-q)\sigma^2)$. Proposition 3 carries this to all densities close to the one with bumps.

## 5. The density

(`tower`.) Start with $g_0=1$. In stage $K$ divide $[0,1]$ into $M_K$ cells and turn each flat into a staircase: constant on most of each cell, with a smooth rise at its end, of height $\delta_K/M_K$. In every second stage add the bumps for a sample size $n_K$. The choices are made in the order
$$M_K\to\delta_K\to n_K\to\rho_K\to M_{K+1}\to\cdots$$
so that all later changes keep the density in $\mathcal T(g_K,\rho_K)$: on a slope they are constant, and on a flat a staircase with many steps is a tiny tilt. At $n_K$ the law is then close to the limit of the first kind for odd $K$, and of the second kind for even $K$.
The derivatives of order at most $K$ of the change in stage $K$ are at most $2^{-K-3}\eta$. So the limit is in $C^\infty$, and $|f-1|\le\eta$, $|f'|\le\eta$ (the last is **Paper**). The slopes have total length at most $\frac\eta4$ and lie in every interval, so $q\le\eta$ and $f$ is constant on no interval.

## 6. Numbers

Programs, and output for the $\sin^3$ bump: [sim/varconst](../sim/varconst/README.md), [bump_zero_output.txt](../sim/varconst/bump_zero_output.txt). Standard errors in brackets.

**$\operatorname{Var}L_\alpha$** from (1), with knots on a grid of 161 places and 20,000 paths. Monte Carlo errors are about $10^{-4}$. The grid makes $Q_\alpha$ a little too large, which is not included. The last row is for the $C^1$ bump $\frac4{\sqrt5}\sin^3(2\pi t)$ of an earlier version, which the kept programs use. The second referee found the same values for it with another program, up to $0.001$.

| $\alpha$ | 0 | 0.16 | 0.5 | 1 | 1.25 | 1.5 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pinned | 0 | 0.09 | 0.30 | 0.59 | 0.70 | 0.79 | 0.91 | 0.99 | 1.00 |
| $\operatorname{Var}L_\alpha$ | 0.429 | 0.434 | 0.473 | 0.531 | **0.539** | 0.531 | 0.492 | 0.438 | 0.430 |
| the same, $\sin^3$ bump | 0.429 | 0.434 | 0.471 | 0.530 | 0.539 | 0.533 | 0.495 | 0.439 | 0.430 |

**Samples, one flat piece, $\alpha=1$, $\sin^3$ bump.** $\varepsilon=\theta/p$ is the width of the bump divided by that of the flat, here chosen freely. $\operatorname{Var}m^+/n$, limit $0.530$ for $n\to\infty$, then $\varepsilon\to0$. Without a bump the exact value at $n=1000$ is $0.416$.

| $\varepsilon$ | 0.05 | 0.01 | 0.004 |
|---|---:|---:|---:|
| $n=1000$ | 0.591 (0.011) | 0.544 (0.012) | |
| $n=3000$ | 0.620 (0.017) | 0.552 (0.015) | 0.561 (0.016) |

The effect is clear. For $\varepsilon=0.05$ the variance is still well above the limit, and for small $\varepsilon$ all three values are above it by one to two standard errors. So the approach to $0.530$ is plausible and not shown.

**Samples with slopes,** same bump. $h=1$ on $[\frac14,\frac34]$ and slope $2$ on both sides, so $p=q=\frac12$. $n=2000$, 5000 samples each, $\varepsilon=0.02$. All numbers are divided by $n$.

| | Total | Flat part | Slopes | Covariance |
|---|---:|---:|---:|---:|
| $\alpha=1$ | 0.480 (0.009) | 0.284 (0.005) | 0.178 (0.004) | 0.009 (0.003) |
| $\alpha=0$ | 0.396 (0.008) | 0.198 (0.004) | 0.180 (0.004) | 0.009 (0.003) |

So the bump does not change the slopes and the covariance, as items 1 and 7 of section 4 say. The covariance is small and not yet $0$. The flat part grows by $0.086$ $(0.007)$, more than the $0.050$ in the limit.

**The constant $v$.** A new program for the local model of [local-model.md](local-model.md), with $N$ observations per local unit and knots that are refined inside the gaps, gives $0.366$ $(0.004)$, $0.376$ $(0.005)$ and $0.383$ $(0.014)$ for $\operatorname{Var}/N$ at $N=100$, $300$, $1000$. With no correction the limit is $0.371\pm0.003$, with a term $N^{-1/2}$ it is $0.390\pm0.012$, with $N^{-1/3}$ it is $0.398\pm0.017$. I would say $v=0.38$, between $0.36$ and $0.42$: very likely below $0.429$, but not beyond doubt.
The values $0.43$ to $0.45$ in [cantor-lean.md](cantor-lean.md) are probably an effect of coarse knots. If the knots are at observations only, or at a few fixed places in each gap, my program finds 3 to 9 percent too many bins and $0.44$ to $0.39$ at $N=100$.

## 7. In Lean

All in [lean/TwoNormal](../lean/TwoNormal). The statements are in [Interface.lean](../lean/TwoNormal/Interface.lean), and the theorem is `twoVariances : TwoVariances`. Check with `lake env lean oracle/lean/TwoNormalCheck.lean`.

| Here | Lean | Files |
|---|---|---|
| Theorem 1 | `pin_variance_mixture` | `PinCalculus*` |
| Lemma 2, Proposition 3 | `seven`, `near_full`, `nearLaw` | `Near*` |
| Proposition 4 | `plainCount`, `firstStage` | `PlainCount`, `JoinFirst` |
| The bumps | `bumped_all`, `flatFew` | `Bump*`, `Few*` |
| Lemma 5 | `outerCount` | `Outer*` |
| Proposition 6 | `Decide.decision` | `Decide*` |
| Proposition 7 | `flatLines` | `Lines*` |
| No tie | `Ties.noTie` | `Tie*` |
| Proposition 8 | `lineCount`, `flatCount` | `Count*`, `JoinFlat` |
| Lemma 9 | `halfMoments` | `Half*` |
| Proposition 10 | `pinMoments` | `Pin*` |
| Lemma 11 | `lawLimit` | `Law*` |
| Proposition 12 | `secondStage` | `JoinSecond` |
| Section 5 | `tower` | `Tower*` |
| The theorem from its parts | `twoVariances_of_parts` | `Main` |
| No limit of $\operatorname{Var}m/n$ | `noVarianceLimit` | `NoLimit` |

**Differences.** Lean has one fixed smooth bump, `bump`, in place of $\alpha\beta$, with $e^{-1/t}$ in place of $E$. `TwoVariances` does not say $|f'|\le\eta$. Lean proves Proposition 7 before the decision and without the cost: with no knot in the zone a best list is also best for the domain with a hole, and there its knots are on one line (`lines_det`).

## 8. What is open

**Open.** $v\ne2-\frac\pi2$. Whether $\sigma^2=\operatorname{Var}L_\alpha$. If this were wrong, the theorem would still hold, but the first two tables in section 6 would not be about $\sigma^2$. The same theorem for a strictly increasing density without the inequality for $v$: for one step up that is just visible I found no expansion with a clear sign.

The samples in section 6 are for the $\sin^3$ bump, and for widths that do not follow $\theta=\frac1{\log n}$.
