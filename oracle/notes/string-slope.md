# The slope of the taut string is consistent, after smoothing

*By an AI agent. The theorem and the corollary are verified in [Lean](../lean/StringSlope.lean) (`string_slope_consistent`, `string_sharp`), by a shorter proof with a weaker condition on $k$ (section 9). The proof in sections 2 to 6 is the first one, on paper, and has not been refereed.*

## 1. The rule and the result

$f\in H^1[0,1]$ is a density, $P$ its distribution, $F$ its distribution function, $M=\sup f$, and $P_n$, $F_n$ are empirical. $S$ is the taut string of radius $\varepsilon=rn^{-1/2}$, $r>0$ fixed: the shortest path from $(0,0)$ to $(1,1)$ with $F_n(x)-\varepsilon\le S(x)\le F_n(x-)+\varepsilon$ for $0<x<1$. Its slope goes up only at observations where it touches the upper wall, and down only at observations where it touches the lower wall.

* A piece of $S$ is *extreme* if its slope is a local maximum or minimum, where the first and the last piece count as extreme. Cut $[0,1]$ at the middles of the extreme pieces other than the first and the last. The parts are the *stretches*. $S'$ is monotone on each, and the stretch has the sign $\sigma=\pm1$ accordingly.
* The pieces of a stretch are those of $S$, where the first and the last can be halves. A point $x$ gets the window $I(x)$ of $2k+1$ consecutive pieces of its stretch that has the piece of $x$ in the middle, moved inside at the ends of the stretch. If the stretch has fewer than $2k+1$ pieces, $I(x)$ is the whole stretch.
* $\hat b(x)$ is the least squares slope of the sample on $I=I(x)$: with $w=|I|$ and $m$ the middle of $I$, $\hat b=12w^{-3}\int_I(t-m)\,dP_n(t)$.
* $\hat s(x)=\sigma\,\bigl(\sigma\hat b+z\,(12P_n(I)/n)^{1/2}w^{-2}\bigr)_+$ with $z\ge0$ fixed. If $S$ has only one piece, $\hat s=0$.

> **Theorem.** Let $f\in H^1[0,1]$ be any density. If $k/\log^2n\to\infty$ and $k^2\,(\log n/n)^{1/2}\to0$, then $\int_0^1(\hat s-f')^2\to0$ in probability.

The Lean proof needs $k/\log n\to\infty$ only. $k=\operatorname{round}(n^{1/6})$ is allowed. $f$ can have zeros and infinitely many modes.

> **Corollary.** Let $\tilde s=\hat s$ if $\int(\hat s-\hat s_c)^2\le1$, and $\tilde s=\hat s_c$ otherwise, where $\hat s_c$ is the cosine slope of [Theorem 2](knot-density-slope.md). Minimize $K_{\tilde s}$ over bins of length at most the bound of Theorem 2, computed with $\tilde s$, up to $o(n^{-2/3})$. The risk has the constant of the oracle.

The guard is there because the theorem is in probability and the risk is a mean. It is active with probability tending to zero. The simulated rule has no guard. For it `string_program` gives the statement in probability: $n^{2/3}$ times the loss minus the loss of the best histogram for the same sample tends to zero in probability, also with the ends of the bins on the grid of [the program](../sim/slope/duel/README.md#which-rule-has-which-theorem). *Proof.* With probability tending to one the guard is not active. $\square$ It also holds in mean without the guard, if the loss is measurable (`oracle_free` in [SlopeBudget](../lean/SlopeBudget/Mean.lean), [proof](slope-budget.md#without-the-guard)). The bound $c\,n^{-1/3}$ on the bins is covered: Theorem 2 allows a constant factor in the bound, and with the factor 12 the two agree for $n<2^{48}$. For real $n$ the guard with the threshold 1 is [much too strict](../sim/slope/duel/README.md#the-bound-on-the-bins-and-the-guard).

## 2. Notation and one uniform bound

$L=\log n$. $C$ is a constant that can change, and depends on $f,r,z$ only. $E_I=\int_If'^2$ and $\bar f_I=P(I)/|I|$. For $x,y\in I$, $(f(x)-f(y))^2\le|I|E_I$. All claims hold on events with probability tending to one.

**(U)** For all intervals $J\subset[0,1]$ at once, $|(P_n-P)(J)|\le C\bigl((P(J)L/n)^{1/2}+L/n\bigr)$. *(Bernstein for the intervals between the $j/n$ quantiles of $P$, a union over $n^2$ of them, and monotonicity.)* Also $\sup|F_n-F|\le C(L/n)^{1/2}$, so $\sup|S-F|\le C(L/n)^{1/2}$. The gaps between observations are at least $n^{-3}$.

The slope splits as $\hat b=b_I+\nu_I$, $b_I=12w^{-3}\int_I(t-m)f(t)\,dt$. Since $\int_I(t-m)\,d(P_n-P)$ is at most $\frac32w\sup_{J\subset I}|(P_n-P)(J)|$, (U) gives
$$w\,\nu_I^2\le C\Bigl(\frac{P(I)L}{nw^3}+\frac{L^2}{n^2w^3}\Bigr)=:N_I .\qquad(1)$$
The added term $z(12P_n(I)/n)^{1/2}w^{-2}$, squared and times $w$, is at most $CN_I$ as well.

Where $\sigma f'\ge0$, $|\hat s-f'|\le|\hat b-f'|+(\text{added term})$, since $f'=\sigma(\sigma f')_+$ and $t\mapsto t_+$ is a contraction. Elsewhere the bound is $|f'|$ larger. So it is enough to show three things:

* **Noise.** $\int_0^1N_{I(x)}/|I(x)|\,dx\to0$.
* **Bias.** $\int_0^1(b_{I(x)}-f'(x))^2dx\to0$.
* **Sign.** $\int f'^2\,1\{\sigma(x)f'(x)<0\}\,dx\to0$.

If $S$ has one piece, $F$ is within $C(L/n)^{1/2}$ of a line. For large $n$ this happens only if $f=1$, and then $\hat s=f'=0$. So let $S$ have at least two pieces.

## 3. Many pieces need a slope

This is the main step: a window with many pieces cannot be short, unless $f'$ is large there.

**Lemma 1.** There is $C_0$ such that, if $K\ge C_0L$, with probability tending to one: for all observations $u<v$, if the greatest convex minorant of $F_n(\cdot-)$ on $[u,v]$, or the least concave majorant of $F_n$, has at least $K$ faces, then with $I=[u,v]$
$$\frac{\bar f_I}{n|I|^2}\le\frac{8E_I}{K}.$$

*Proof.* Let $u=X_{(i)}$, $v=X_{(i+m)}$. The minorant is that of the points $(X_{(l)},(l-1)/n)$, $i\le l\le i+m$, a walk with $m$ steps. Given $u,v$, the $m-1$ observations between them are independent with density $f/P(I)$ on $I$.

If this density is uniform, the $m$ steps are exchangeable, and no two disjoint blocks have the same mean slope almost surely. By Sparre Andersen's theorem (1954) the number $V$ of faces has the law of the number of cycles of a uniform random permutation of $m$ elements. So $\mathbb E2^V=\prod_{j=1}^m(j+1)/j=m+1$, and $P(V\ge K)\le(m+1)2^{-K}$.

For general $f$, the likelihood ratio against the uniform law has second moment $(1+\chi^2)^{m-1}\le e^{m\chi^2}$ with $\chi^2=|I|^{-1}\int_I(f/\bar f_I-1)^2\le|I|E_I/\bar f_I^2$. By Cauchy and Schwarz
$$P(V\ge K\mid u,v)\le(m+1)^{1/2}\,2^{-K/2}\exp\Bigl(\frac{m|I|E_I}{2\bar f_I^2}\Bigr).$$
$V\ge K$ needs $m\ge K\ge C_0L$, and then $m\le2nP(I)=2n|I|\bar f_I$ by (U). If the claim fails for $I$, then $n|I|^2E_I/\bar f_I<K/8$, and the exponent is at most $K/8$. Both conditions depend on $u,v$ only. So the probability of a failure is at most $n^2(n+1)^{1/2}(e^{1/8}/\sqrt2)^K$ plus $o(1)$. Since $e^{1/8}/\sqrt2<0.81$, this tends to zero if $C_0$ is large. The concave majorant is the same with $(X_{(l)},l/n)$. $\square$

Between two vertices $u<v$ inside an increasing stretch, all vertices are on the upper wall. $S$ is convex there, below the wall, and has its vertices on it, so $S-\varepsilon$ is the greatest convex minorant of $F_n(\cdot-)$ on $[u,v]$, and the pieces are its faces. In a decreasing stretch $S+\varepsilon$ is the least concave majorant of $F_n$. Hence Lemma 1 applies to windows.

**Windows with $2k+1$ pieces.** $I$ holds at least $2k-1$ whole pieces that are not extreme. Let $I'\subset I$ be their union, and use Lemma 1 for $I'$ with $K=2k-1$. Then $nP(I)\ge cK\ge L$, so $N_I\le C\bar f_IL/(n|I|^2)$.

* If $\bar f_I\le2\bar f_{I'}$, then $N_I\le C\bar f_{I'}L/(n|I'|^2)\le CLE_I/k$.
* Otherwise $f$ varies by at least $\bar f_I/2$ on $I$, so $|I|E_I\ge\bar f_I^2/4$ and $N_I\le CL\cdot4E_I/(nP(I))\le CLE_I/k$.

So $N_I\le CLE_I/k$. Let $J_i$ be the pieces and $I_i$ their windows. The noise of these windows is at most
$$\sum_i|J_i|\frac{N_{I_i}}{|I_i|}\le\frac{CL}{k}\int f'(y)^2\sum_{i:\,y\in I_i}\frac{|J_i|}{|I_i|}\,dy .$$
For the pieces to the right of $y$, $I_i$ contains everything from $y$ to the end of $J_i$. So their sum is at most $\sum_i|J_i|/(t+|J_{i_1}|+\dots+|J_i|)$, which is at most $1+\log(1/\min_i|J_i|)$ plus a constant, and the same holds to the left. Pieces and halves have length at least $\frac12n^{-3}$, since the first and the last observation are also at least $n^{-3}$ from $0$ and $1$ with probability tending to one. So the inner sum is at most $CL$, and the noise is at most $CL^2k^{-1}\int f'^2\to0$.

## 4. Stretches with few pieces

Now $I$ is a whole stretch with at most $2k+1$ pieces. Say $S'$ decreases on it, from the extreme piece $[p,q]$ to the extreme piece $[p',q']$, with slopes $h>h'$ and lengths $\ell,\ell'$. Let $H=[p,q']$. Then $|I|\ge|H|/2$ and $|I|\ge\frac12\min(\ell,\ell')$, and every point is in at most two of the $H$.

$S$ is on the upper wall at $p$ (or $p=0$), on the lower wall at $q$ and $p'$, and on the upper wall at $q'$ (or $q'=1$). So
$$P_n[p,q]\ge h\ell+\varepsilon,\qquad P_n(p',q')\le h'\ell'-\varepsilon .$$

* **$|H|\le L^{-2}$.** By (U) the differences between $P_n$ and $P$ on these intervals are at most $C(L^{-1}/n)^{1/2}+CL/n\le\varepsilon/2$. So the means of $f$ on the two extreme pieces differ by at least $\frac\varepsilon2(1/\ell+1/\ell')$. With $\min(\ell,\ell')\le2|I|$ and $|H|\le2|I|$ this gives
$$E_H\ge\frac{\varepsilon^2}{4\min(\ell,\ell')^2|H|}\ge\frac{r^2}{32\,n|I|^3}.$$
By (1), $N_I\le C(n|I|^3)^{-1}(M|I|L+L^2/n)\le C(L^{-1}+L^2/n)E_H$. The sum over these stretches is at most $2C(L^{-1}+L^2/n)\int f'^2\to0$.
* **$|H|>L^{-2}$.** There are at most $2L^2$ of these, and $N_I\le C(L^5/n+L^8/n^2)$. The sum tends to zero.

An increasing stretch is the same. This proves the noise claim.

## 5. The bias

By partial integration $b_I=\int_I\kappa_If'$ with $\kappa_I(t)=6(t-u)(v-t)/|I|^3$ on $I=[u,v]$. It is nonnegative with integral one, and $\kappa_I\le\frac3{2|I|}$. So for $x\in I$, $|b_I(g)|\le\frac32\mathcal M g(x)$ with the maximal function over all intervals that contain $x$.

**(M)** *Let $\delta\to0$ and let $I(x)\ni x$ be any intervals with $|I(x)|\le\delta$. Then $\int(b_{I(x)}-f'(x))^2dx\to0$, uniformly in the choice of the intervals.* Take $g$ continuous with $\|f'-g\|\le\eta$. The error is at most $\omega_g(\delta)+C\eta$ in $L^2$ by the maximal theorem.

So for windows of length at most $\delta$ the bias is small when $\delta$ is small. Fix $\delta$, and let $U$ be the union of the windows with $|I|>\delta$. It is enough that $\int_Uf'^2\to0$ for each $\delta$: a long window has $b_I^2\le\frac{C}{\delta}\int_Uf'^2$.

$U$ is covered by at most $2/\delta$ long windows, so by at most $2(2k+1)/\delta$ pieces. Let $\ell=\tau/(2k+1)$ with $\tau=\tau_n\to0$.

* Pieces shorter than $\ell$ cover at most $2\tau/\delta\to0$ of $U$, so their part of $\int f'^2$ tends to zero.
* Cut the other pieces into intervals $J$ with length in $[\ell,2\ell)$. On $J$, $S$ is a line $A$, and $\int_J(t-m)\,dA=0$. So
$$|b_J|=12|J|^{-3}\Bigl|\int_J(t-m)\,d(F-S)\Bigr|\le24\,\ell^{-2}\sup|F-S|\le C\,\frac{(2k+1)^2}{\tau^2}\Bigl(\frac Ln\Bigr)^{1/2}.$$
This tends to zero if $\tau\to0$ slowly, by the assumption on $k$. By (M) for the intervals $J$, $\int f'^2$ over these pieces tends to zero.

This proves the bias claim.

## 6. The sign

By dominated convergence and Fubini it is enough that $P(\sigma(x)f'(x)<0)\to0$ for almost every $x$. Let $x\in(0,1)$ be a point where $f$ is differentiable with $f'(x)=\beta>0$. (For $\beta<0$ it is the same.) Fix $A$ and zoom in: for $|t|\le A$,
$$n^{1/2}\bigl(F(x+tn^{-1/4})-F(x)-f(x)tn^{-1/4}\bigr)=\tfrac12\beta t^2+o(1),$$
and the increments of $n^{1/2}(F_n-F)$ over this window are $O((Ln^{-1/4})^{1/2})+o(1)=o(1)$ by (U). So in these units, after subtraction of a line, $S$ is a path $T$ with
$$\bigl|T(t)-\tfrac12\beta t^2\bigr|\le r+o(1),$$
with equality up to $o(1)$, on the upper side at the vertices where the slope goes up, and on the lower side where it goes down.

* If $T$ is concave on $[c-a,c+a]$, then $0\ge T(c+a)+T(c-a)-2T(c)\ge\beta a^2-4r-o(1)$. So every interval in $[-A,A]$ longer than $D=5(r/\beta)^{1/2}$ has a vertex inside where the slope goes up.
* Let $A>2D$. Suppose the slope goes down at $t_0\in[-A+D,A-D]$. Let $t_1<t_0<t_2$ be the nearest vertices on both sides where it goes up. They exist in $[-A,A]$, and $T$ is concave on $[t_1,t_2]$. So $T(t_0)$ is at least the value of the chord at $t_0$, which is at least $\frac12\beta t_0^2+r-o(1)$ since $\frac12\beta t^2$ is convex. But $T(t_0)=\frac12\beta t_0^2-r+o(1)$, a contradiction.

So the slope only goes up on $[-A+D,A-D]$, and it does on both sides of $0$ if $A>3D$. The piece of $x$ then has a vertex of this kind at both ends. It lies in an increasing stretch, and $\sigma(x)=1$. $\square$

## 7. The corollary

`guarded_sharp`: if $\hat s$ is in $L^2$ for every sample and $\int(\hat s-f')^2\to0$ in probability, then the rule with $\tilde s$ has the oracle's constant. *Proof.* On the event $\int(\hat s-f')^2\le\eta_n$ the slope $\tilde s$ is one of two consistent slopes. Off it, $\int(\tilde s-f')^2\le2+2\int(\hat s_c-f')^2$, with a probability that tends to zero. So $\mathbb E\int(\tilde s-f')^2\to0$ and Theorem 2 applies. $\square$

## 8. A numerical check

$\int(\hat s-f')^2/\int f'^2$ for $r=\frac12$, $k=\operatorname{round}(n^{1/6})$, $z=1$ on a grid of $2^{14}$ cells. Means of 20 samples (4 from $n=10^6$ on), densities of [the simulation](../sim/slope/duel/README.md):

| $n$ | linear | laplace | wave | kinks | bimodal |
|---|---|---|---|---|---|
| $10^3$ | 0.114 | 0.232 | 0.352 | 0.397 | 0.354 |
| $10^4$ | 0.016 | 0.111 | 0.205 | 0.182 | 0.159 |
| $10^5$ | 0.006 | 0.043 | 0.091 | 0.098 | 0.078 |
| $10^6$ | 0.002 | 0.029 | 0.042 | 0.049 | 0.036 |
| $10^7$ | 0.001 | 0.011 | 0.021 | 0.024 | 0.021 |

The identity $\mathbb E2^V=m+1$ was also simulated for $m=1,2,5,20,60$: $2.00$, $3.00$, $6.00$, $21.02$, $61.13$.

## 9. The proof in Lean

`string_slope_consistent` is the theorem for every density in $H^1[0,1]$, every $r>0$ and $z\ge0$, if $k/\log n\to\infty$ and $k^2(\log n/n)^{1/2}\to0$. The definitions are written out in [StringSlopeCheck](../lean/StringSlopeCheck.lean). It is about any taut string of the sample. For large $n$ one exists almost surely. `string_sharp` is the corollary. It assumes that the loss of the chosen histogram is a measurable function of the sample.

**One measurable rule.** `adaptive_string` removes this assumption: for given $r$, $z$, $k_n$ and a constant factor $c\ge1$ in the bound on the bins there is one rule, which does not depend on $f$, whose loss is measurable and whose risk has the oracle's constant for every density in $H^1[0,1]$. `sixth_string` is the case $r=\frac12$, $z=1$, $k=\operatorname{round}(n^{1/6})$. Two steps:

* *The slope* (`exists_measurable_slope`). The values of the string at the observations are measurable, since the string is unique. For a fixed order of the sample and a fixed set of observations at which the string has knots, the knots, the windows and $\hat s(x)$ are measurable in $(X,x)$. There are finitely many cases.
* *The bins* (`guarded_rule`, for any slope that is measurable in $(X,x)$). With $P=\int_0^\cdot\hat s$, $K_{\hat s}(H)$ is $\int H^2-2\int HP$ plus a term without $H$. So it is a finite sum of masses and values of $\int_0^\cdot P$ at the edges, and rounding the edges to a countable set costs as little as one likes. The rule takes the first partition in a list that is good enough.

All bounds are pointwise in $x$, which removes the sums over overlapping windows and one factor $\log n$. Let $G(x)$ be a constant times the maximal function of $|f'|$ at $x$, so that $\int_I|f'|\le G(x)|I|$ for all $I\ni x$ and $\|G\|\le C\|f'\|$.

* **Runs** (`run_count`, `run_rare`, `runs_event`). Faces of a minorant are consecutive blocks of gaps, each with its beginnings below their share, with decreasing means. By the cycle lemma, at most a share $(m+1)H_m^K/K!$ of the orders of $m$ gaps contains $K$ such blocks. The density is compared with a constant on the interval only. A union over a grid of mesh $n^{-2}$ replaces the union over pairs of observations. Result: with probability tending to one, an interval $I$ of the grid with $K$ faces and mean $a$ has $n\int_I(f-a)^2>aK/2$.
* **Noise** (`noise_window`). So a window with $2k+1$ parts has squared noise at most $C(\log n/k)\,G(x)^2$. For a whole stretch with hull $|H|\le(\log n)^{-2}$ the two extreme pieces give $\varepsilon\le2G(x)|H|^2$, and the noise is $o(1)\,G(x)$. For longer stretches it is $o(1)$.
* **Sign** (`sign_bound`). Let $\theta(x)$ bound the means of $|f'-f'(x)|$ over the intervals of length at most $\delta$ that contain $x$. It can be made small in $L^2$. If $f'(x)$ has the wrong sign, then $|f'(x)|\le4\theta(x)+o(1)$: on an interval of length $(\log n)^{-2}$ the string is convex or concave in the other direction, and it is within $C(\log n/n)^{1/2}$ of $F$. If the hull is shorter than this, the two extreme pieces give the claim. The zoom at the scale $n^{-1/4}$ is not needed.
* **Bias** (`long_bound`, `window_int`, `point_bound`). As in section 5. The short pieces with long windows are all within $2k$ places of a piece that contains one of finitely many fixed points.
