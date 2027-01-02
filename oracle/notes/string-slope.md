# The slope of the taut string is consistent, after smoothing

*By an AI agent. The theorem and the corollary are verified in [Lean](../lean/StringSlope.lean) (`string_slope_consistent`, `string_sharp`), and sections 2 to 4 have the idea of that proof. A longer first proof on paper, for $k/\log^2n\to\infty$, is in the [old version](https://github.com/JonasMoss/phorogram/blob/cfc6952c/oracle/notes/string-slope.md).*

## 1. The rule and the result

$f\in H^1[0,1]$ is a density, $P$ its distribution, $F$ its distribution function, $M=\sup f$, and $P_n$, $F_n$ are empirical. $S$ is the taut string of radius $\varepsilon=rn^{-1/2}$, $r>0$ fixed: the shortest path from $(0,0)$ to $(1,1)$ with $F_n(x)-\varepsilon\le S(x)\le F_n(x-)+\varepsilon$ for $0<x<1$. Its slope goes up only at observations where it touches the upper wall, and down only at observations where it touches the lower wall.

* A piece of $S$ is *extreme* if its slope is a local maximum or minimum, where the first and the last piece count as extreme. Cut $[0,1]$ at the middles of the extreme pieces other than the first and the last. The parts are the *stretches*. $S'$ is monotone on each, and the stretch has the sign $\sigma=\pm1$ accordingly.
* The pieces of a stretch are those of $S$, where the first and the last can be halves. A point $x$ gets the window $I(x)$ of $2k+1$ consecutive pieces of its stretch that has the piece of $x$ in the middle, moved inside at the ends of the stretch. If the stretch has fewer than $2k+1$ pieces, $I(x)$ is the whole stretch.
* $\hat b(x)$ is the least squares slope of the sample on $I=I(x)$: with $w=|I|$ and $m$ the middle of $I$, $\hat b=12w^{-3}\int_I(t-m)\,dP_n(t)$.
* $\hat s(x)=\sigma\,\bigl(\sigma\hat b+z\,(12P_n(I)/n)^{1/2}w^{-2}\bigr)_+$ with $z\ge0$ fixed. If $S$ has only one piece, $\hat s=0$.

> **Theorem.** Let $f\in H^1[0,1]$ be any density. If $k/\log n\to\infty$ and $k^2\,(\log n/n)^{1/2}\to0$, then $\int_0^1(\hat s-f')^2\to0$ in probability.

$k=\operatorname{round}(n^{1/6})$ is allowed. $f$ can have zeros and infinitely many modes.

> **Corollary.** Let $\tilde s=\hat s$ if $\int(\hat s-\hat s_c)^2\le1$, and $\tilde s=\hat s_c$ otherwise, where $\hat s_c$ is the cosine slope of [Theorem 2](knot-density-slope.md). Minimize $K_{\tilde s}$ over bins of length at most the bound of Theorem 2, computed with $\tilde s$, up to $o(n^{-2/3})$. The risk has the constant of the oracle.

The guard is there because the theorem is in probability and the risk is a mean. It is active with probability tending to zero. The simulated rule has no guard. For it `string_program` gives the statement in probability: $n^{2/3}$ times the loss minus the loss of the best histogram for the same sample tends to zero in probability, also with the ends of the bins on the grid of [the program](../sim/slope/duel/README.md#which-rule-has-which-theorem). *Proof.* With probability tending to one the guard is not active. $\square$ It also holds in mean without the guard, if the loss is measurable (`oracle_free` in [SlopeBudget](../lean/SlopeBudget/Mean.lean), [proof](slope-budget.md#without-the-guard)). The bound $c\,n^{-1/3}$ on the bins is covered: Theorem 2 allows a constant factor in the bound, and with the factor 12 the two agree for $n<2^{48}$. For real $n$ the guard with the threshold 1 is [much too strict](../sim/slope/duel/README.md#the-bound-on-the-bins-and-the-guard).

## 2. The idea of the proof

`string_slope_consistent` is the theorem for every density in $H^1[0,1]$, every $r>0$ and $z\ge0$, if $k/\log n\to\infty$ and $k^2(\log n/n)^{1/2}\to0$. The definitions are written out in [StringSlopeCheck](../lean/StringSlopeCheck.lean). It is about any taut string of the sample. For large $n$ one exists almost surely. `string_sharp` is the corollary. It assumes that the loss of the chosen histogram is a measurable function of the sample.

Notation: $I=I(x)$ is the window, $w=|I|$, and the slope splits as $\hat b=b_I+\nu_I$ with $b_I=12w^{-3}\int_I(t-m)f(t)\,dt$. Where $\sigma f'\ge0$, $|\hat s-f'|\le|\hat b-f'|$ plus the added term, since $t\mapsto t_+$ is a contraction. Elsewhere the bound is $|f'|$ larger. So three things must be small: the noise $\nu_I$ with the added term, the bias $b_I-f'$, and $f'$ where $\sigma$ has the wrong sign.

All bounds are pointwise in $x$. Let $G(x)$ be a constant times the maximal function of $|f'|$ at $x$, so that $\int_I|f'|\le G(x)|I|$ for all $I\ni x$ and $\|G\|\le C\|f'\|$.

* **Runs** (`run_count`, `run_rare`, `runs_event`). Faces of a minorant are consecutive blocks of gaps, each with its beginnings below their share, with decreasing means. By the cycle lemma, at most a share $(m+1)H_m^K/K!$ of the orders of $m$ gaps contains $K$ such blocks. The density is compared with a constant on the interval only. A union over a grid of mesh $n^{-2}$ replaces the union over pairs of observations. Result: with probability tending to one, an interval $I$ of the grid with $K$ faces and mean $a$ has $n\int_I(f-a)^2>aK/2$.
* **Noise** (`noise_window`). So a window with $2k+1$ parts has squared noise at most $C(\log n/k)\,G(x)^2$. For a whole stretch with hull $|H|\le(\log n)^{-2}$ the two extreme pieces give $\varepsilon\le2G(x)|H|^2$, and the noise is $o(1)\,G(x)$. For longer stretches it is $o(1)$.
* **Sign** (`sign_bound`). Let $\theta(x)$ bound the means of $|f'-f'(x)|$ over the intervals of length at most $\delta$ that contain $x$. It can be made small in $L^2$. If $f'(x)$ has the wrong sign, then $|f'(x)|\le4\theta(x)+o(1)$: on an interval of length $(\log n)^{-2}$ the string is convex or concave in the other direction, and it is within $C(\log n/n)^{1/2}$ of $F$. If the hull is shorter than this, the two extreme pieces give the claim.
* **Bias** (`long_bound`, `window_int`, `point_bound`). See section 3. The short pieces with long windows are all within $2k$ places of a piece that contains one of finitely many fixed points.

## 3. The bias

Here $L=\log n$, and $\sup|F-S|\le C(L/n)^{1/2}$ with probability tending to one. By partial integration $b_I=\int_I\kappa_If'$ with $\kappa_I(t)=6(t-u)(v-t)/|I|^3$ on $I=[u,v]$. It is nonnegative with integral one, and $\kappa_I\le\frac3{2|I|}$. So for $x\in I$, $|b_I(g)|\le\frac32\mathcal M g(x)$ with the maximal function over all intervals that contain $x$.

**(M)** *Let $\delta\to0$ and let $I(x)\ni x$ be any intervals with $|I(x)|\le\delta$. Then $\int(b_{I(x)}-f'(x))^2dx\to0$, uniformly in the choice of the intervals.* Take $g$ continuous with $\|f'-g\|\le\eta$. The error is at most $\omega_g(\delta)+C\eta$ in $L^2$ by the maximal theorem.

So for windows of length at most $\delta$ the bias is small when $\delta$ is small. Fix $\delta$, and let $U$ be the union of the windows with $|I|>\delta$. It is enough that $\int_Uf'^2\to0$ for each $\delta$: a long window has $b_I^2\le\frac{C}{\delta}\int_Uf'^2$.

$U$ is covered by at most $2/\delta$ long windows, so by at most $2(2k+1)/\delta$ pieces. Let $\ell=\tau/(2k+1)$ with $\tau=\tau_n\to0$.

* Pieces shorter than $\ell$ cover at most $2\tau/\delta\to0$ of $U$, so their part of $\int f'^2$ tends to zero.
* Cut the other pieces into intervals $J$ with length in $[\ell,2\ell)$. On $J$, $S$ is a line $A$, and $\int_J(t-m)\,dA=0$. So
$$|b_J|=12|J|^{-3}\Bigl|\int_J(t-m)\,d(F-S)\Bigr|\le24\,\ell^{-2}\sup|F-S|\le C\,\frac{(2k+1)^2}{\tau^2}\Bigl(\frac Ln\Bigr)^{1/2}.$$
This tends to zero if $\tau\to0$ slowly, by the assumption on $k$. By (M) for the intervals $J$, $\int f'^2$ over these pieces tends to zero.

This proves the bias claim.

## 4. The corollary

`guarded_sharp`: if $\hat s$ is in $L^2$ for every sample and $\int(\hat s-f')^2\to0$ in probability, then the rule with $\tilde s$ has the oracle's constant. *Proof.* On the event $\int(\hat s-f')^2\le\eta_n$ the slope $\tilde s$ is one of two consistent slopes. Off it, $\int(\tilde s-f')^2\le2+2\int(\hat s_c-f')^2$, with a probability that tends to zero. So $\mathbb E\int(\tilde s-f')^2\to0$ and Theorem 2 applies. $\square$

**One measurable rule.** `adaptive_string` removes the assumption of `string_sharp` that the loss is measurable: for given $r$, $z$, $k_n$ and a constant factor $c\ge1$ in the bound on the bins there is one rule, which does not depend on $f$, whose loss is measurable and whose risk has the oracle's constant for every density in $H^1[0,1]$. `sixth_string` is the case $r=\frac12$, $z=1$, $k=\operatorname{round}(n^{1/6})$. Two steps:

* *The slope* (`exists_measurable_slope`). The values of the string at the observations are measurable, since the string is unique. For a fixed order of the sample and a fixed set of observations at which the string has knots, the knots, the windows and $\hat s(x)$ are measurable in $(X,x)$. There are finitely many cases.
* *The bins* (`guarded_rule`, for any slope that is measurable in $(X,x)$). With $P=\int_0^\cdot\hat s$, $K_{\hat s}(H)$ is $\int H^2-2\int HP$ plus a term without $H$. So it is a finite sum of masses and values of $\int_0^\cdot P$ at the edges, and rounding the edges to a countable set costs as little as one likes. The rule takes the first partition in a list that is good enough.

## 5. A numerical check

$\int(\hat s-f')^2/\int f'^2$ for $r=\frac12$, $k=\operatorname{round}(n^{1/6})$, $z=1$ on a grid of $2^{14}$ cells. Means of 20 samples (4 from $n=10^6$ on), densities of [the simulation](../sim/slope/duel/README.md):

| $n$ | linear | laplace | wave | kinks | bimodal |
|---|---|---|---|---|---|
| $10^3$ | 0.114 | 0.232 | 0.352 | 0.397 | 0.354 |
| $10^4$ | 0.016 | 0.111 | 0.205 | 0.182 | 0.159 |
| $10^5$ | 0.006 | 0.043 | 0.091 | 0.098 | 0.078 |
| $10^6$ | 0.002 | 0.029 | 0.042 | 0.049 | 0.036 |
| $10^7$ | 0.001 | 0.011 | 0.021 | 0.024 | 0.021 |
