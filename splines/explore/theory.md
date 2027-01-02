# How many knots does a hindsight oracle need for splines?

*AI agent, quick evaluation. Status labels: **Proved** (argument complete here, not refereed), **Sketch**, **Guess**, **Simulation**. No literature search was made.*

Notation: order $s$, $\xi=dF_n-f\,dx$, $\hat g=\Pi_S\,dF_n$ for a space $S$. Since $\hat g-f=\Pi_S\xi-(I-\Pi_S)f$,
$$L(S)=\|(I-\Pi_S)f\|^2+\|\Pi_S\xi\|^2. \tag{0}$$
(a) = discontinuous pieces of degree $s-1$. (b) = $C^{s-2}$ splines. At $s=1$ they agree.
**Refining $S$ never lowers the noise.** Hindsight gains by moving knots, or by adding knots that cost no noise.

## 1. Natural length, rate, constant

Bias per unit length is of order $|f^{(s)}|^2h^{2s}$, and noise is of order $f/(nh)$. They balance at
$$\ell_s=\Bigl(\frac{f}{n f^{(s)2}}\Bigr)^{1/(2s+1)}=\frac{n^{-1/(2s+1)}}{\theta_s},\qquad \theta_s=\Bigl(\frac{f^{(s)2}}f\Bigr)^{1/(2s+1)} .$$
Each natural length weighs $f/n$, as for histograms. The local model has target $\tau=x^s/s!$ plus noise $dW$, and cost
$\|(I-\Pi_S)\tau\|^2+\|\Pi_S dW\|^2$. The expected limit is
$$n^{2s/(2s+1)}L_*\to C_s\int\theta_s f=C_s\int|f^{(s)}|^{\frac2{2s+1}}f^{\frac{2s}{2s+1}} .$$

* **$C_s$ exists, (a) and (b)** (Proved in the model). Costs on neighbouring blocks add if they are joined at a full break. In (a) this is allowed. In (b) it is a limit of allowed spaces (section 4). So the expected least cost is subadditive in the length, and $C_s=\inf_T T^{-1}\mathbb E\,\mathrm{cost}[0,T]$.
* **Limit for the sample** (Sketch). The upper bound uses the same concatenation. For (a) the lower bound should copy the histogram proof. For (b) the restriction of a global least squares spline to a block is not the block's own fit. Use the relaxation with free ends in (1) below: the fit must interpolate at the knots, and a polynomial of degree $s-1$ is free in each block. The loss is then at least the sum of relaxed block costs. What is missing: relaxed and true block costs differ by $o(T)$.

**Duality** (Proved). Let $N$ be the $s$-fold primitive of the noise, and $U$ that of $\hat g-\tau$, both zero to order $s$ at the left end. The normal equations for the truncated powers $(x-t_i)_+^{s-1}$ say
$$U(t_i)=N(t_i)\ \text{at every knot},\qquad \text{cost}=\int (U^{(s)})^2,\qquad U^{(s)}+\tau\in S. \tag{1}$$
So the least squares spline interpolates $s$-fold integrated data at its knots. At $s=1$ this is "the fitted line meets the empirical distribution function at the edges". In (b), $N$ is an integrated Brownian motion, of class $C^{s-1}$. At a knot of multiplicity $m$ the first $m-1$ derivatives agree too. In (a) $m=s$.

**Theorem 1: $C_s>0$ for (a) and (b), every $s$** (Proved).
On a gap of length $h$ the function $U^{(s)}+\tau$ is a polynomial of degree $s-1$, so the gap costs at least $b_sh^{2s+1}$, with $b_s=\frac{(s!)^2}{((2s)!)^2(2s+1)}$ ($\frac1{12},\frac1{720},\frac1{100800}$).
Suppose the cost on $[0,T]$ is at most $\varepsilon T$. Fix $A\in\mathbb N$, let $\eta^{2s}=12A\varepsilon/b_s$, and cut into windows of length $A\eta$.
1. Gaps longer than $\eta$ have total length at most $T/(12A)$, so there are at most $T/(12A\eta)$ of them. They touch at most a quarter of the windows.
2. At most a quarter of the windows cost more than $4\varepsilon A\eta=\frac{b_s}3\eta^{2s+1}$.
3. So at least half are good: all gaps at most $\eta$, and energy $\int(U^{(s)})^2\le\delta:=\frac{b_s}3\eta^{2s+1}$. Rescale a good window to $[0,1]$. Energy has no units, and modulo polynomials of degree $s-1$ the law of $N$ is unchanged. So some polynomial $p$ of degree $s-1$ has $N-p-w$ vanishing somewhere in each interval of length $2/A$, with $\|w\|_\infty\le c\sqrt\delta$.
4. Then $\inf_p\|N-p\|_\infty\le c\sqrt\delta+\omega_N(2/A)+c(\|N\|_\infty+1)/A$. The right side tends to $0$ almost surely as $\delta\to0$, $A\to\infty$. The left side is positive, as $N$ is not a polynomial. So good windows have probability below $\frac14$ for suitable $A$, $\varepsilon$.
5. Being good (as a property of the window's path only) is independent over windows. The law of large numbers contradicts step 3. $\square$

**Explicit bound for (a)** (Proved, given the histogram constant $C_1$). Its noise is at least that of the histogram on the same cells. By Young, $h^{2s}\ge\mu h^2-(s-1)(\mu/s)^{s/(s-1)}$, so
$$C^a_s\ \ge\ \sup_{\mu>0}\Bigl\{(12b_s\mu)^{1/3}C_1-b_s(s-1)(\mu/s)^{s/(s-1)}\Bigr\}.$$
For $s=2$: $0.0429$ from the Lean bound $C_1>0.11826$, and $0.067$ from the computer-assisted one. This needs no new probability, so it is an easy Lean target.

**Before the data** (classical; $B_s=|B_{2s}|/(2s)!$ with Bernoulli numbers, the README constant). Noise is $s/h$ in (a) and $1/h$ in (b), and $C_{\rm fix}=\min_h$.

| | $s=1$ | $s=2$ (a) | $s=2$ (b) | $s=3$ (a) | $s=3$ (b) |
|:--|--:|--:|--:|--:|--:|
| bias constant | 1/12 | 1/720 | 1/720 | 1/100800 | 1/30240 |
| $C_{\rm fix}$ | 0.825 | 0.770 | 0.442 | 0.745 | 0.345 |
| breaks per natural length | 0.550 | 0.308 | 0.354 | 0.213 | 0.296 |
| $C$ with hindsight (Simulation) | 0.220 | about 0.33 | about 0.30 (SE 0.02) | about 0.38 | |
| ratio | 3.75 | 2.3 | 1.5 | 2 | |

**$C<C_{\rm fix}$ strictly** (Proved in the model, short). Start from the best equal spacing. In every $m$-th place let hindsight choose between shifts $\pm\epsilon$ of one knot. The mean cost rises by $O(\epsilon^2)$. In (a) the two costs differ by a random amount of order $\sqrt\epsilon$, in (b) with $s\ge2$ of order $\epsilon$ (the cost is $C^1$ in the knot, with a nondegenerate random slope). Choosing the smaller gains that order. In (b) the shifts interact by $O(\epsilon^2)$ times a factor exponentially small in $m$ (decay of the inverse B-spline Gram matrix).

*Lesson.* Hindsight is worth less for smoother pieces. In sample sizes, $(C_{\rm fix}/C)^{(2s+1)/2s}$ is about $7.3$, $2.9$ and $1.6$ for histograms, $s=2$ (a) and $s=2$ (b) (Simulation).

*An intuition that fails at once.* For the uniform density the histogram oracle has loss $0$. For $s\ge2$ it has loss $\|\Pi_{\mathcal P_s}\xi\|^2$ of order $1/n$, with no knots, as (0) shows.

## 2. How many knots?

### The free-cut mechanism
Let $R=\xi-\Pi_S\xi$ be the noise residual and $V$ its $s$-fold primitive.

* **(a).** A new cut at $c$ adds $s$ dimensions. It is free exactly if $V^{(s-1)}(c)=\dots=V(c)=0$, which are $s$ conditions. Locally this asks the process (Brownian motion and its first $s-1$ integrals) to return to the origin. Its density there at time $t$ is of order $t^{-s^2/2}$. This is integrable at $0$ only if $s^2/2<1$, so **only for $s=1$**. Histograms have a fractal set of free cuts. For $s\ge2$ there are none near a given one (Proved for a fixed fit, by the standard hitting criterion).
* **(b).** A new simple knot adds one dimension and is free exactly if $V(c)=0$. This is one condition, on a function of class $C^{s-1}$. So free knots exist, but simple zeros are isolated. At an optimum **every zero of $V$ is already a knot**: adding it leaves the noise alone and lowers the bias, unless the new function is orthogonal to the bias residual (Proved).

### (ii) The exact optimum
**Claim 2. For $s\ge2$ the exact optimum has a bounded mean number of knots per natural length, so order $n^{1/(2s+1)}$ in all** (Sketch for (a), Conjecture for (b), where at most a factor $\log n$ is in doubt at $s=2$). The order $n^{2/3}$, far above the order $n^{1/3}$ needed, is special to $s=1$.

*(a).* Take neighbouring cells of lengths $x$ and $y\le x\ll1$. Merging raises the bias by at most $c\,x^{2s}y$, so at an optimum the cut between them had normalized noise below $\delta^2=c\,x^{2s}y$. For $s=2$ the pair (path, integral) returns to a $\delta$-ball with probability of order $\delta^{2/3}$: it must enter the box $\delta^{1/3}\times\delta$, where it stays for time $\delta^{2/3}$, so the probability is $\delta^{4/3-2/3}$. For $s>2$ it is no larger. So a chain of $k$ short cells in a window has probability at most $\delta^{ck}$ times the entropy of the reference fit and the starting point, $\delta^{-C}$. For large $k$ this is summable over scales and windows, and bounds the number of short cells. In a sample the discreteness at scale $1/N$ adds nothing, since these probabilities are already small there.

*(b), $s=2$.* Near a simple knot $V'\ne0$, so zeros do not accumulate. They could accumulate only where $V=V'=0$, which is a double knot. A Kolmogorov process started at $(0,0)$ has infinitely many zeros at once, a few at each dyadic scale. That would give order $n^{1/5}\log n$ knots. But a double knot at the *optimal* place sits at a one-sided local minimum of $W$ (section 4). There $V'$ keeps one sign, $V$ is monotone, and there are no such zeros. So by this argument the logarithm appears for a badly placed double knot, and not at the optimum. A uniform bound over hindsight fits is not written.

Simulation, pieces per natural length when knots lie on a grid with $r$ places per natural length:

| $r$ | 16 | 64 | 256 | 1024 |
|:--|--:|--:|--:|--:|
| $s=1$ | 1.67 | 2.22 | 2.92 | 3.76 |
| $s=2$ (a) | 0.51 | 0.56 | 0.60 | 0.62 |

At $r=1024$ the cells shorter than $\frac18,\frac1{16},\frac1{32},\frac1{64}$ number $1.86,0.90,0.33,0.13$ for $s=1$, and $0.024,0.009,0.003,0.002$ for $s=2$ (a). The count for $s=2$ still creeps up at $r=1024$. This agrees with a finite limit and does not prove it.

**For (b) the simulation does not support saturation of the count.** With $r=2,4,8,16,32,64$ allowed places the optimum has $0.54,0.56,0.63,0.70,0.75,0.80$ knots per natural length (double knots count twice; 20 windows of length 40). This grows by about 0.05 per doubling, with the new knots in clusters at the smallest gaps. That is what a law $n^{1/5}\log n$ would look like. Possible reasons for a misleading picture: the argument only bites at scales $y\ll J^2$ and jumps $J$ are small, and the binned program may add knots of nearly zero value. So in (b) take "bounded" as a **conjecture**, with $\log n$ as the live alternative. Any such extra knots are almost worthless: one per dyadic scale $y$, worth at most order $y$. The excess $E(r)-C$ would then fall exponentially in $r$, and not be zero beyond a finite $\kappa$.

### (i) Enough for the sharp constant
Let $\kappa_s$ be the number of knots per natural length at the optimum, as price per knot tends to $0$.

**Corollary 3** (follows from Claim 2 and Theorem B, so Sketch for (a), Conjecture for (b)). $P(t)=C_s+\kappa_st+o(t)$ with $\kappa_s<\infty$, and therefore
$$E_s(r)=C_s\ \text{ for } r\ge\kappa_s,\qquad E_s(r)>C_s\ \text{ for } r<\kappa_s .$$
So **there is no power tail. The budget saturates.** The sharp constant holds if and only if $\liminf K_n/n^{1/(2s+1)}\ge\kappa_s\int\theta_s$. For histograms $K_n/n^{1/3}$ must tend to infinity. That is the case $\kappa_1=\infty$, where $P(t)-C\sim c_Pt^{5/6}$.
Just below saturation, if the least values of a knot have a positive density $g$ near $0$, then $E-C\approx(\kappa-r)^2/(2g)$ (Guess).

Where $r^{-5}$ comes from: about $x^{-1/2}$ gaps longer than $x$, each worth $x^{2s+1}$. The bias exponent would give $r^{-(4s+1)}$ for any $s$. Only the supply of gaps fails for $s\ge2$.

Price curves (Simulation, $s=2$, finite grids, so each is compared with the same paths at price near $0$):

| (a), $r=128$: cells | 0.57 | 0.52 | 0.49 | 0.455 | 0.42 | 0.38 |
|:--|--:|--:|--:|--:|--:|--:|
| extra loss | 0 | 0.1% | 0.4% | 1.1% | 2.5% | 5.8% |

| (b), grid of 8: knots | 0.55 | 0.50 | 0.44 | 0.38 |
|:--|--:|--:|--:|--:|
| extra loss | 0 | 0.2% | 1.8% | 5.2% |

**So about 0.45 knots per natural length are within about 1 to 2 percent of the best.** That is 1.2 to 1.5 times the number in the best knots fixed in advance. With the *same* number of knots as the best fixed design, hindsight seems to have most of the gain already (read off the last columns). Histograms need two bins per natural length for one percent, 3.6 times the fixed number.

## 3. Allowed knots fixed before the data

How rough is the cost in the place $c$ of one knot? For a knot of multiplicity $m$, the leading term at an optimum is the jump of a derivative of the noise fit, times an increment of an $(s-m)$-fold integral of $W$.

| Knot | Cost near its optimum | Excess with $r$ allowed knots per natural length |
|:--|:--|:--|
| $m=s$ (full break, always in (a)) | $2\lvert J\rvert\,(W(c)-\min W)$ | $r^{-1/2}$ |
| $m=s-1$ (simple if $s=2$) | an integral of $W$ | $r^{-3/2}$ |
| $m\le s-2$ (simple if $s\ge3$) | twice differentiable | $r^{-2}$ |

In short $\min(s-m+\frac12,\,2)$.

* **(a): $r^{-1/2}$ for every $s$** (Sketch, same mechanism as for histograms). The constant should be $c_\varphi=2\beta_s\frac{-\zeta(1/2)}{\sqrt{2\pi}}$, with $\beta_s$ the mean sum per unit length of the jumps $|J|$ of the noise fit $\Pi_S\,dW$ at the cuts.
* **(b): the obvious answer $r^{-3/2}$ for $s=2$, or $r^{-2}$ for $s\ge3$, is wrong as $r\to\infty$.** The optimum has full breaks with positive density (section 4). Each costs $r^{-1/2}$ to approximate on a list. So the exponent is again $\frac12$ (Sketch; the upper bound comes from rounding each knot). Breaks are rare, though, so the constant is small and $r^{-3/2}$ dominates at moderate $r$.

Simulation for (b), $s=2$, loss with $r$ allowed knots per natural length, same paths in each row (SE of the level 0.027, of differences much less):

| $r$ | 2 | 4 | 8 | 16 | 32 | 64 |
|:--|--:|--:|--:|--:|--:|--:|
| allowed knots may be used twice | 0.3239 | 0.3152 | 0.3113 | 0.3094 | 0.3075 | 0.3068 |
| used once | 0.3258 | 0.3160 | 0.3124 | 0.3103 | 0.3086 | 0.3076 |

The steps shrink by more than $2^{-1/2}$ at first and by less later. This fits a change from $r^{-3/2}$ to $r^{-1/2}$, but is too noisy to identify an exponent. For (a), the steps shrink by $0.55$ to $0.67$ per doubling, near $2^{-1/2}\approx0.71$.


*In practice this is the largest difference from histograms.* Four allowed edges per natural length cost a histogram 61 percent. For $s=2$ in (b) four allowed knots cost about 3 percent, and two about 6.

## 4. Coalescing knots: (b) contains (a)

**Proposition 4** (Proved). If $s$ knots merge at $c$, the $C^{s-2}$ spline spaces converge to the space with a full break at $c$. If $c$ is not an observation, the fits and losses converge as well. Hence for every sample, $f$ and $K$
$$L^{b}_{s(K-1)\text{ interior knots}}\ \le\ L^{a}_{K\text{ cells}},\qquad C_s^b\le C_s^a,\qquad E^b_s(sr)\le E^a_s(r).$$
*Proof.* A basis of truncated powers and their divided differences converges in $L^2$, uniformly off any neighbourhood of $c$, and boundedly. So the Gram matrices and the empirical inner products converge. A cut at an observation is a limit of cuts beside it. $\square$

* **The smooth oracle dominates the rough one, at $s$ knots per break.** Smoothness does not restrict a hindsight oracle without a limit on knots. It only adds cheaper kinds of knots (one dimension and not $s$).
* **Strictly: $C^b_s<C^a_s$** (Sketch). In each cell of the best (a) partition $V$ vanishes to order $s$ at both ends. With positive probability it also has a simple zero inside. A simple knot there is free and lowers the bias.
* **The infimum in (b) is not attained in general.** "The best smooth spline for the sample" need not be smooth. One must allow multiple knots, or minimal gaps, which changes the problem.
* More than $s$ merging knots add a function that concentrates at a point. It costs noise and brings no bias, so this is useless in the limit.

**Proposition 5 (coalescence is stable)** (Sketch, nearly complete for $s=2$). Let a configuration with a double knot at $c^*$ be a strict local minimum when $c^*$ moves, with jump $J\ne0$ of the noise fit. Split it into $c<c'$ near $c^*$. To leading order the space only replaces $W(c^*)$ by the average of $W$ over $[c,c']$, so the cost changes by
$$2|J|\Bigl(\operatorname{avg}_{[c,c']}W-W(c^*)\Bigr)+O\bigl(|c-c^*|+|c'-c^*|\bigr)$$
(with the sign of $J$ absorbed in $W$). An average is at least the minimum. Near a local minimum $W-W(c^*)$ grows faster than any multiple of the distance, so splitting costs strictly more. For general $s$ the average has a B-spline weight, which is positive as well.
So knots that come close snap together exactly. This happens with positive density (by a support argument, Sketch). Binned dynamic programming for $s=2$ finds 0.04 to 0.12 double knots per natural length, rising with $r$ (Simulation, rough). Forbidding them costs 0.3 percent at $r=64$.

## 5. Where to put knots

With $\psi-C\sim c\,r^{-p}$, the lemma of the histogram entry gives $\rho\propto\theta_sf^{1/(1+p)}=|f^{(s)}|^{2/(2s+1)}f^{\frac1{1+p}-\frac1{2s+1}}$. It uses only $\theta$, so Theorems A, B, C carry over with $\theta_s$ (Proved as calculus; the curves are the input).

| Situation | $p$ | Density | $s=2$ |
|:--|:--|:--|:--|
| All knots fixed, best number | | $\theta_s$ | $\lvert f''\rvert^{2/5}f^{-1/5}$ |
| Few knots, fixed or hindsight | $2s$ | $\lvert f^{(s)}\rvert^{2/(2s+1)}$ | $\lvert f''\rvert^{2/5}$ |
| Many allowed knots, (a), and (b) in the limit | $\frac12$ | $\theta_sf^{2/3}$ | $\lvert f''\rvert^{2/5}f^{7/15}$ |
| (b), $s=2$, moderate $r$ | $\frac32$ | $\theta_sf^{2/5}$ | $\lvert f''\rvert^{2/5}f^{1/5}$ |
| Budget in hindsight, $s\ge2$, near saturation | none | $\theta_s$, with $r=\kappa_s$ everywhere | $\lvert f''\rvert^{2/5}f^{-1/5}$ |

For the last row the exponent is not $|f'|^{2/3}f^{-1/6}$-like. The excess is exactly $0$ from a finite budget on. The density of the best budgeted knots moves from $|f^{(s)}|^{2/(2s+1)}$ at small budgets to $\theta_s$, **the same density as the best knots fixed in advance**, only with $\kappa_s$ in place of $h^{-1}$ (from Corollary 3, with its status). In between it solves $f\,|E_s'(r)|=$ constant.

## 6. What breaks, in one table

| Histogram | Splines, $s\ge2$ |
|:--|:--|
| Uniform density: loss $0$ | loss of order $1/n$ |
| Exact optimum has $n^{2/3}$ bins, needs $n^{1/3}$ | both $n^{1/(2s+1)}$ (in (b) perhaps a $\log n$ more at the exact optimum) |
| $K_n/n^{1/3}\to\infty$ needed, excess $r^{-5}$ | (a) a finite $\kappa_s$ suffices, excess $0$ beyond it. (b) the same, or an exponentially small excess |
| List costs $r^{-1/2}$, large constant | (a) the same. (b) $r^{-3/2}$ first, $r^{-1/2}$ in the end, small |
| One family | the smooth family contains the rough one in its closure |

## 7. Weak points

1. Claim 2 is uniform over hindsight fits. The chain argument counts entropy crudely and is not written in full. In (b) it is only a conjecture, and the simulation does not support it. Everything about saturation rests on it.
2. The lower bound from the model to samples in (b).
3. Positive density of full breaks in (b): the exponent $\frac12$ depends on it. Without them it would be $\frac32$ for $s=2$.
4. The simulations use fixed windows of 30 to 100 natural lengths. The run for $s=3$ is short ($r\le128$). In (b) the dynamic program bins its state, so it gives an upper bound on the optimum. The constants in section 1 extrapolate by eye and have errors of about $0.01$ or more.

## 8. Theorem to aim for

*Let $s\ge2$ and $f\in H^s[0,1]$ not a polynomial of degree below $s$. There are $0<C_s<C_{s,\rm fix}$ and $\kappa_s<\infty$ with $n^{2s/(2s+1)}L_*\to C_s\int\theta_sf$, and $L_{K_n}/L_*\to1$ if and only if $\liminf K_nn^{-1/(2s+1)}\ge\kappa_s\int\theta_s$.*
Start with (a) at $s=2$. Cells are independent given the knots, so the histogram proof of the limit should carry over, and positivity follows from the histogram constant. The new part is $\kappa_2<\infty$.

Code: `theory-sim/` (`pw.c`, `pw2.c`, `pw3.c` for (a), `cl.c` for (b)).
