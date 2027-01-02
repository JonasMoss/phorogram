# How rough may the density be?

*Written by an AI agent. No human has read this. A limited [literature check](#earlier-work) was done on 1 January 2027. The exponent of Theorem 8 is known, and so is a rule like that of section 6 ([Sart (2021)](https://doi.org/10.1214/21-EJS1856)). "Not found" below does not mean new. The papers on the class itself are in [which-densities](../explore/which-densities.md#earlier-work).*

## The answer

The best histogram has the loss $CJn^{-2/3}$, with $J=\int_0^1(f|f'|)^{2/3}$. This was first proved for smooth $f$. How rough may $f$ be? There are two answers.

* **For tame densities:** these are the ones given by the usual formulas ([definition](#setting)). For the best bins the limit holds *always*. If $J=\infty$, the loss is larger, and [one integral](#4-the-rate-for-every-tame-density) gives its order. There is nothing else to check.
* **For all densities:** the limit holds on the class $\mathcal F$. It asks that $f^2$ has a finite roughness of some order $p>\frac23$. One rule, computed from the sample alone, has the limit for all of $\mathcal F$. The number $\frac23$ cannot be lowered for rules.

One simple rule, the [pruned tree](#6-a-histogram-from-the-sample-with-these-rates), does not have the constant, but it has the rates:

* $O(n^{-2/3})$ for every tame density with $J<\infty$.
* At most $C(\log n)^{2/3}$ times the loss of the best bins for every tame density in $L^2$ that is not piecewise constant, also if $J=\infty$. At a pole $x^{-\beta}$ with $\frac14\le\beta<\frac12$ equal bins have [half the exponent](#4-the-rate-for-every-tame-density).
* $O\bigl((\frac{\log n}n)^{2/3}\bigr)$ for every $f\in\mathcal F$, and uniformly if $V_p(f^2)$ is bounded for one $p\ge\frac23$.

Bounded variation and $H^1$ are two steps on this scale, with $p=1$ and $p=2$. So the theorem has no list of cases.

![Nested classes of densities.](roughness.svg)

*The classes. Each contains the ones inside it. Below each class is an example that is not in the next smaller one.*

## Setting

$f$ is a density on $[0,1]$, and $L(H)=\int_0^1(H-f)^2$. $L_*$ is the smallest loss of a histogram on a finite partition chosen after the data. $C\approx0.220$ is the constant of the [best partition](oracle-loss.md). Before the data the constant is $0.8255$.

**Roughness of order $p$.** For an interval $I$ let $\omega_I(g)$ be the standard deviation of $g(x)$ for $x$ uniform on $I$. Let
$$V_p(g)=\sup\sum_I\Bigl(\frac{\omega_I(g)}{|I|}\Bigr)^p|I|$$
over all finite families of disjoint intervals in $[0,1]$. The ratio $\omega_I/|I|$ stands for the slope on $I$. So $V_p(g)$ plays the part of $\int|g'|^p$, without a derivative.

**The class.** $\mathcal F$ is the set of densities with $V_p(f^2)<\infty$ for some $p>\frac23$.

**Why $f^2$?** Because $f|f'|=\frac12|(f^2)'|$. So $J$ is a roughness of $f^2$, with $p=\frac23$. The factor $f$ is the noise: a tall place has more observations and more noise in the counts. Roughness costs more at a pole than near a zero.

**Tame** densities are those that can be defined by formulas in an o-minimal structure on the real field, as in [the best partition](best-partition.md). All usual named densities are tame. A formula like $\sin\frac1x$ near $0$ is not.

## Results

### 1. The limit on the class

**Theorem 1** (**Lean**, [`square_rule`](../lean/SquareRisk/Final.lean); *short:* [`rough`](../lean/Survey/Rough.lean)). *For every $f\in\mathcal F$, $J<\infty$ and $n^{2/3}\,\mathbb EL_*\to CJ$. One histogram rule $\widehat H$, which does not know $f$ or $p$, has $n^{2/3}\,\mathbb EL(\widehat H)\to CJ$ for all $f\in\mathcal F$.* Also $n^{2/3}\inf_\pi\mathbb EL_\pi\to0.8255\,J$ for the loss $L_\pi$ on a fixed partition (**Lean**, [`squareFixed`](../lean/TameRisk/Fixed/Main.lean)).

Here $f'$ is the slope in the mean-square sense. It exists almost everywhere where $f>0$, and it is the derivative where there is one. In Lean $\int f^4<\infty$ is a separate hypothesis. On paper it follows from $f\in\mathcal F$. Lean has an example with a pole, $\frac45x^{-1/5}$ ([check](../lean/Survey/RoughCheck.lean)). Proof: [Unbounded densities](../explore/square.md).

**Theorem 2** (**Lean**, [`rough_rule`](../lean/RoughRisk/Final.lean)). *One histogram rule has $n^{2/3}\,\mathbb EL(\widehat H)\to CJ$ for all bounded densities with $V_p(f)<\infty$ for some $p>\frac23$.* If $f\le M$, then $V_p(f^2)\le(2M)^pV_p(f)$, so these densities are in $\mathcal F$ (**Lean**, [`bounded_square`](../lean/SquareRisk/Main.lean)). Lean also has [an example](../lean/RoughRisk/Final.lean) outside of bounded variation with $J>0$ (`rough_example`).

**For $p=\frac23$.** There is a condition (A) with $p=\frac23$ for which the best bins still have the limit, for bounded $f$ (**Lean**, [`bestBins`](../lean/RoughRisk/Final.lean)). But for every rule there is a density with (A), $\frac12\le f\le\frac32$ and $J=0$ for which $n^{2/3}$ times the mean loss is unbounded (**Lean**, [`histogram_rule_fails`](../lean/Survey/RuleFails.lean); [proof](../explore/rule-for-rough-densities.md#5-no-rule-at-the-border)). For this $f$ the best bins have a loss of smaller order than $n^{-2/3}$.

### 2. The usual classes are steps on one scale

**Paper**, [checked](../reviews/square.md). The conditions get weaker as $p$ falls.

| $p$ | $V_p(f^2)<\infty$ means | Contains | New compared with the row above |
|:--|:--|:--|:--|
| $2$ | $f^2\in H^1$ | all $f\in H^1$ | |
| $1<p<2$ | $f^2\in W^{1,p}$, a Sobolev space | all $f\in W^{1,p}$ | steeper corners, like $1+\lvert x-\frac12\rvert^{0.3}$ for $p<\frac{10}7$ |
| $1$ | $f^2$ has bounded variation | all $f$ of bounded variation | jumps |
| $\frac23<p<1$ | infinite variation is allowed, but not too much | | poles, and endless wiggles |

* **Between two positive bounds** $f$ and $f^2$ are equally rough. So there $V_2(f^2)<\infty$ means $f\in H^1$, and $V_1(f^2)<\infty$ means that $f$ has bounded variation.
* **At zeros** $f^2$ is smoother than $f$. For $f$ near $\sqrt x$ the integral $\int f'^2$ is infinite, but $f^2$ is a line.
* **At poles** $f^2$ is rougher than $f$.
* **As spaces.** The functions $g$ with $V_p(g)<\infty$, up to constants, form a Banach space for $p\ge1$, and only a quasi-Banach space for $p<1$ ([more](../explore/which-densities.md#what-the-spaces-are-like)).

**What each class is good for.** The constant $CJ$ does not care about $p$. What changes is how badly simpler bins do. The table has the minimax rates over densities with $f\le M$ and $V_p(f)\le v$, for $M>1$ and $v>0$ (**Lean**; [proofs](../explore/which-densities.md#minimax-rates), also for other $p$). First row: [`flat_class`](../lean/Survey/FlatClass.lean). Second row: [`best_class`](../lean/Survey/RoughClassBest.lean). Third row: [`equal_class_two`](../lean/Survey/RoughClassRule.lean) for $p=2$ and [`equal_class`](../lean/Survey/RoughClassEqual.lean) for $p\le1$.

| | $H^1$, $p=2$ | Bounded variation, $p=1$ | $\frac23<p<1$ | $p=\frac23$ |
|:--|:--|:--|:--|:--|
| Any estimator | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ | $(\log n/n)^{2/3}$ |
| Best bins after or before the data | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ |
| Equal bins, one width for the class | $n^{-2/3}$ | $n^{-1/2}$ | $n^{-p/(p+1)}$ | $n^{-2/5}$ |

The pruned tree of [section 6](#6-a-histogram-from-the-sample-with-these-rates), with $\lambda=2500$ and $K=100$, has the rate of the first row for all $p\ge\frac23$, $M$ and $v$ at once ([proof](../simplify/view-approximation.md#payoff-2-the-pruned-tree-needs-no-logarithm-for-bounded-classes)). For the larger class with only $V_p(f^2)$ bounded its logarithm is real (**Paper**, in the same place).

So $H^1$ is the class of *equal* bins, where the constant depends on $R=\int f'^2$ ([regular histograms](regular.md)). $\mathcal F$ is the class of *free* bins, where it depends on $J$. One jump costs free bins nothing in the limit. What it costs equal bins depends on how their number $m$ is chosen (**Paper**, AI-refereed, repairs not reread, [Theorems 2 and 3 on knots](../../splines/knots.md#the-exception-a-knot-on-the-singular-point), if $f'$ is not zero almost everywhere). For a typical $m$ no edge is close to the jump, and the loss is of order $n^{-1/2}$. The best $m$ for the given density puts an edge almost on the jump. It keeps the rate $n^{-2/3}$ if the jump is at a rational place, and up to a power of $\log n$ for almost every place. One $m$ for the whole class cannot do that, and so the table has $n^{-1/2}$.

*A case without the logarithm* (**Paper**, not refereed). Let $f$ have one jump, of height $\Delta$ at $c$, and be Lipschitz elsewhere. If the edge nearest to $c$ cuts its bin at the share $t$, the bias there is $\Delta^2\frac{t(1-t)}m$. Let $c$ be rational, or let its continued fraction have bounded terms, as for $\frac1{\sqrt2}$. Then the best number of equal bins has the rate $n^{-2/3}$: there is an $A$ such that every interval $[K,AK]$ with $K$ large contains an $m$ with $mc$ within $\frac1m$ of an integer, a multiple of the denominator or the denominator of a convergent. For this $m$ the bias of the jump is at most $\frac{\Delta^2}{m^2}$, as in the smooth parts.

### 3. Densities given by a formula

> **Lemma 3 (finitely many monotone pieces)** (**Lean**, [`piecesPower`](../lean/TameRisk/Pieces/Power.lean)). If $[0,1]$ can be cut into finitely many intervals on which $f$ is monotone, then $f\in\mathcal F$ if and only if $\int f^{4+\delta}<\infty$ for some $\delta>0$. [Proof](../explore/square.md#the-class-mathcal-f).

For monotone $f$ and without noise, this is the moment condition in Zador's theorem on quantization, used for $f(U)^2$ with $U$ uniform. The theorem is stated in [Boutoille and Pagès (2026)](https://arxiv.org/abs/2604.02354), Theorem 2.1, p. 4. The link is our remark.

Tame densities have such pieces. This is the monotonicity theorem for o-minimal structures. Their derivatives are tame too, so they are also monotone on finitely many pieces. That gives more.

> **Theorem 4 (tame densities)** (**Lean**, [`tame_limit`](../lean/TameRisk/Final.lean); *short:* [`tame`](../lean/Survey/Tame.lean); the last sentence **Paper**, [checked](../reviews/roughness.md)). Let $f$ be a tame density on $[0,1]$. Then
> $$n^{2/3}\,\mathbb EL_*\to CJ\qquad\text{and}\qquad n^{2/3}\inf_\pi\mathbb EL_\pi\to0.8255\,J,$$
> also if $J=\infty$. Here $L_\pi$ is the loss on a fixed partition $\pi$.
>
> If the o-minimal structure is polynomially bounded, then for tame $f$ these are the same: $J<\infty$, $f\in L^4$, and $f\in\mathcal F$.

In Lean $f\in L^2$ is a hypothesis, since otherwise every loss is infinite. That the structure is o-minimal is a hypothesis too. This is known for the real field (Tarski) and with $\exp$ (Wilkie), but it is not proved in Lean. For the poles $(1-\beta)x^{-\beta}$ Lean proves the limits without it ([`poles`](../lean/Survey/Tame.lean)).

*Polynomially bounded* means that no definable function grows faster than every power. This holds if $f$ is built from algebraic operations, roots, powers with real exponents, and analytic functions on bounded closed intervals (Miller, [*Ann. Pure Appl. Logic* 1994](https://doi.org/10.1016/0168-0072%2894%2990048-5), cited from memory). So for the Beta density, $J<\infty$ and $\mathcal F$ both mean $a,b>\frac34$.

*Proof, $J=\infty$.* If $f\notin L^2$, every loss is infinite. Otherwise the lower bounds hold on every set where $f$ and $|f'|$ are bounded, without a condition on $V$ ([section 3 there](../explore/square.md#3-the-limit)). Let these sets grow to $[0,1]$. They reach all but finitely many points.

*Proof, $J<\infty$.* Let $g=f^2$, and cut $[0,1]$ so that $g$ and $g'$ are monotone on each piece. The key is that on every interval $I$ inside a piece
$$b_I(g)^{2/3}\le\int_I|g'|^{2/3},\qquad b_I(g)^2=\int_I(g-\bar g_I)^2 .$$
Let $I=(l,r)$, let $|g'|$ fall on $I$, and put $\varphi=|g'|^{2/3}$ and $A=\int_I\varphi$. Since $\varphi$ falls, $(t-l)\varphi(t)\le A$. So $|g'|=\varphi\,\varphi^{1/2}\le\varphi\,\bigl(\frac A{t-l}\bigr)^{1/2}$, and by the Cauchy-Schwarz inequality
$$(g(x)-g(r))^2\le A\Bigl(\int_x^r\varphi(t)(t-l)^{-1/2}dt\Bigr)^2\le A^2\int_x^r\frac{\varphi(t)}{t-l}dt .$$
Integrate over $x\in I$ and change the order: $b_I(g)^2\le A^2\int_I\varphi=A^3$. This also holds at a pole.

Since $\int|g'|^{2/3}=2^{2/3}J<\infty$, it follows that $g\in L^2$, and that the sums $\sum_Ib_I(g)^{2/3}$ over disjoint intervals inside the pieces are finite and go to $0$ with the total length. At most one interval of a family crosses each cut, and it has $b_I(g)^2\le\int_Ig^2$, which goes to $0$ with $|I|$. So $g$ has condition (A), and [Theorem 2 there](../explore/square.md#1-results) applies. $\square$

*Proof, polynomially bounded.* Every definable function that is not zero near an end of a piece is asymptotic to $cx^r$ there, with $c\ne0$ and $x$ the distance to the end ([Miller 1994](https://doi.org/10.1090/S0002-9939-1994-1195484-5), stated at $\infty$; only the abstract was read).

* *At a pole* this gives $r<0$, since $r\ge0$ means that $f$ is bounded. So a pole weaker than every power cannot occur. Use the same theorem for $f'$ and integrate: $f'$ is asymptotic to $crx^{r-1}$. So $(f|f'|)^{2/3}$ is of order $x^{(4r-2)/3}$, and $J<\infty$ there means $r>-\frac14$. So do $f\in L^4$, and $f\in L^{4+\delta}$ for some $\delta>0$.
* *Where $f\le M$* on a piece, $f\in L^{4+\delta}$, and $J$ is finite there, also if $f'$ is unbounded: by Hölder $\int(f|f'|)^{2/3}\le M^{2/3}(\int|f'|)^{2/3}$, and $\int|f'|\le M$.

Now use Lemma 3. $\square$

**With logarithms the three differ.** For every tame $f$, $f\in\mathcal F$ implies $J<\infty$, and $J<\infty$ implies $f\in L^4$, since $g\in L^2$ in the proof above. Neither can be turned around. Let $f$ be like $x^{-1/4}(\log\frac1x)^{-s}$ near $0$, and bounded elsewhere. Then $(f|f'|)^{2/3}$ is of order $x^{-1}(\log\frac1x)^{-4s/3}$, and $f^4=x^{-1}(\log\frac1x)^{-4s}$.

* *$s=1$:* $J<\infty$, so the best bins have the limit by Theorem 4. But $f\notin L^{4+\delta}$ for every $\delta>0$, so $f\notin\mathcal F$, and Theorem 1 gives no rule.
* *$s=\frac12$:* $f\in L^4$, but $J=\infty$.

### 4. The rate for every tame density

If $J=\infty$ the best bins lose the rate $n^{-2/3}$. One integral gives the rate they have:
$$M_n(f)=\int_0^1\min\Bigl(f^2,\ n^{-2/3}(f|f'|)^{2/3}\Bigr)dx.$$

**Reading.** The second term is the usual loss at $x$. The first is the loss of an empty bin. They are equal where $n f^2=|f'|$, and there one [natural length](oracle-loss.md#natural-lengths) holds one observation. So $f^2$ counts only where a natural length holds less than one observation, and there the best histogram might as well be $0$.

> **Theorem 5 (the rate)** (**Lean**, [`best_rate`](../lean/Survey/BestRate.lean) for $f\in L^2$ and [`best_rate_infinite`](../lean/Survey/BestRate.lean) for $f\notin L^2$. The written proof is [checked](../reviews/roughness.md#the-rate-for-every-tame-density) by a second AI agent). Let $f$ be a tame density on $[0,1]$, not piecewise constant. There are $0<c<A$, which depend on $f$, such that for all large $n$ the mean loss of the best bins after the data, and that of the best bins before the data, lie between $cM_n$ and $AM_n$. Both are infinite if and only if $M_n=\infty$, that is, if $f\notin L^2$.

If $J<\infty$, then $M_n\sim Jn^{-2/3}$, by dominated convergence. So this contains the usual rate.

**Seen and unseen.** Let $U_n=\{x:nf(x)^2<|f'(x)|\}$ be the *unseen* set. By the definition of the minimum, for every $n$,
$$M_n=\int_{U_n}f^2+n^{-2/3}\int_{U_n^c}(f|f'|)^{2/3}.$$
The second part is the usual loss, with $J$ cut off where the sample stops to see. The first part is the density that it does not see. For tame $f$ the set $U_n$ is a finite union of intervals. As $n$ grows, they shrink to finitely many points:

* *Poles.* Here the unseen part can matter.
* *Points where $f$ is bounded*, such as zeros of $f$. Here it does not matter. The first term is at most $n^{-2/3}(f|f'|)^{2/3}$ on $U_n$, which is integrable there, so this part is $o(n^{-2/3})$.

Jumps do not appear in $M_n$. A cut at each jump takes care of them.

**Several poles** (**Paper**, follows from the formula for $M_n$, [checked](../reviews/roughness.md#equal-bins-several-poles-and-the-haar-estimate) by a second AI agent). Let $f\sim a_i|x-p_i|^{-\beta_i}$ on side $i$ of a pole. An interior pole has two sides. If all $\beta_i<\frac12$ and some $\beta_i>\frac14$, then
$$M_n\sim\sum_{i:\,\beta_i>1/4}K_0(\beta_i)\,a_i^{1/(1-\beta_i)}\,n^{-(1-2\beta_i)/(1-\beta_i)},\qquad K_0(\beta)=\frac{2(1-\beta)\,\beta^{(1-2\beta)/(1-\beta)}}{(1-2\beta)(4\beta-1)}.$$
On side $i$ the unseen interval has length $\sim(\frac{\beta_i}{a_in})^{1/(1-\beta_i)}$, and the unseen part is $\frac{4\beta_i-1}{3(1-2\beta_i)}$ times the seen one. So the largest $\beta_i$ gives the power of $n$, and the strengths $a_i$ of the sides with this $\beta_i$ give the constant. The rest of $f$ does not matter. If the largest $\beta_i$ is $\frac14$, then $M_n\sim\frac43n^{-2/3}\log n\sum_i(\frac{a_i^2}4)^{2/3}$, with the sum over the sides with $\beta_i=\frac14$.

The split is exact for $M_n$, but not for the loss. It would be natural to guess $\mathbb EL_*\approx\text{unseen}+C\cdot\text{seen}$. At the orders $\frac14$ and $\frac12$ this is right, since one part dominates. In between it is not: at order $0.4$ the parts are equal, which gives $0.61$ times $M_n$, and the simulation below gives $0.41$ for a pole at an end. Bins with a few observations do better than both extremes suggest.

**The sharp constant.** At a pole $p$ of a tame density $\frac{|x-p|\,|f'|}f$ has a limit $\beta\in[0,1]$ from each side, the *order* of the pole on that side. So $f$ is $|x-p|^{-\beta}$ times a factor that varies slowly, such as a power of a logarithm. If $J=\infty$ and $f\in L^2$, then $J=\infty$ near some pole, and every such pole has $\frac14\le\beta\le\frac12$ on a side with $J=\infty$.

> **Theorem 6 (the constant)** (**Paper**, [checked](../reviews/roughness.md#the-rate-for-every-tame-density) by a second AI agent, who changed the statement and the proof for $\frac14<\beta<\frac12$. The first agent then checked these changes). Let $f$ be tame with $J=\infty$ and $f\in L^2$, and let $\beta$ be the largest order of its poles. Then $\mathbb EL_*/M_n$ and $\inf_\pi\mathbb EL_\pi/M_n$ converge to positive numbers $\kappa$ and $\kappa_0$.
>
> * If $\beta=\frac14$, then $\kappa=C$ and $\kappa_0=0.8255$.
> * If $\beta=\frac12$, then $\kappa=\kappa_0=1$.
> * If $\frac14<\beta<\frac12$ and there is one pole of order $\beta$, at an end of $[0,1]$, then $\kappa$ and $\kappa_0$ depend on $\beta$ only. For a pole inside $[0,1]$ they also depend on the limit of the ratio of $f$ on its two sides. Several poles of order $\beta$ give a weighted mean.

So for $\frac14<\beta<\frac12$ the place of the pole matters. At a pole inside $[0,1]$ one bin can reach over the pole, and at an end it cannot.

**What takes the place of $J$** (**Paper**, follows from the proof of Theorem 6, [checked](../reviews/roughness.md#equal-bins-several-poles-and-the-haar-estimate) by a second AI agent). Let $\frac14<\beta<\frac12$ be the largest order, and let $f\sim a|x-p|^{-\beta}$ at each pole $p$ of this order, where the strength $a$ may depend on the pole and the side. Put $\theta=\frac1{1-\beta}$ and $C_\beta=\kappa K_0(\beta)$, with $\kappa$ for a pole at an end. Then
$$n^{2-\theta}\,\mathbb EL_*\to\sum_{\text{ends}}C_\beta\,a^\theta+\sum_{\text{interior}}\Lambda_\beta(a_-,a_+).$$
Here $a_-$ and $a_+$ are the strengths on the two sides, and $0$ for a side of smaller order. $\Lambda_\beta$ has degree $\theta$: $\Lambda_\beta(ta_-,ta_+)=t^\theta\Lambda_\beta(a_-,a_+)$. So $a^\theta$ has the role of $J$, and $C_\beta$ that of $C$. Before the data the same holds with $\kappa_0$ for $\kappa$ and another function for $\Lambda_\beta$. Poles of equal order add up, since each has its own window, a large multiple of $n^{-\theta}$ wide, and the cuts between the windows cost nothing to this order. From the table below, $C_{0.3}\approx2.2$ and $C_{0.4}\approx3.0$.

| | Functional | Degree $\theta$ if $f$ is multiplied by a number | Rate $n^{-(2-\theta)}$ |
|:--|:--|--:|:--|
| $J<\infty$ | $\int(f\lvert f'\rvert)^{2/3}$ | $\frac43$ | $n^{-2/3}$ |
| Pole of order $\beta$ | $a^{1/(1-\beta)}$ | $\frac1{1-\beta}$ | $n^{-(1-2\beta)/(1-\beta)}$ |
| All of $f$ unseen | $\int f^2$ | $2$ | $n^0$ |

If the line is stretched and $f$ stays a density, all three change like one over a length, as the loss does. For $a^\theta$ this fixes the exponent $\theta$.

| Order | $M_n$ for $f$ like $x^{-\beta}(\log\frac1x)^{-s}$ at $0$, up to a constant | Limit of $\mathbb EL_*/M_n$ |
|:--|:--|:--|
| $\beta<\frac14$, or $\beta=\frac14$ and $s>\frac34$ | $n^{-2/3}$ | $C$ |
| $\beta=\frac14$, $s=\frac34$ | $n^{-2/3}\log\log n$ | $C$ |
| $\beta=\frac14$, $s<\frac34$ | $n^{-2/3}(\log n)^{1-4s/3}$ | $C$ |
| $\frac14<\beta<\frac12$ | $n^{-\frac{1-2\beta}{1-\beta}}(\log n)^{-\frac s{1-\beta}}$ | $\kappa$, and $L_*/M_n$ stays random |
| $\beta=\frac12$, $s>\frac12$ | $(\log n)^{1-2s}$ | $1$ |
| $\beta=\frac12$ and $s\le\frac12$, or $\frac12<\beta<1$ | $\infty$ | |

Here $f$ is tame, not piecewise constant, and bounded outside of every neighbourhood of $0$. Every exponent between $0$ and $\frac23$ occurs. As the pole gets steeper, what hindsight gains goes from a factor of nearly four to nothing.

**Simulation** of the constants in the local limit ([code](../explore/pole_constant.py)). "Inside" is a pole with the same $f$ on both sides. The values after the data are for 100 expected observations on each side, with standard errors of at most $0.003$. With 400 they differ by at most $0.01$. The rows $\frac14$ and $\frac12$ are from Theorem 6. The last column is the standard deviation of $L_*/M_n$ in the limit, for a pole at an end.

| $\beta$ | $\kappa$, at an end | $\kappa$, inside | $\kappa_0$, at an end | $\kappa_0$, inside | Spread after the data |
|:--|--:|--:|--:|--:|--:|
| $\frac14$ | $0.22$ | $0.22$ | $0.826$ | $0.826$ | $0$ |
| $0.3$ | $0.25$ | $0.23$ | $0.75$ | $0.71$ | $0.07$ |
| $0.35$ | $0.31$ | $0.26$ | $0.72$ | $0.66$ | $0.10$ |
| $0.4$ | $0.41$ | $0.35$ | $0.74$ | $0.68$ | $0.10$ |
| $0.45$ | $0.61$ | $0.55$ | $0.83$ | $0.77$ | $0.08$ |
| $0.48$ | $0.81$ | $0.78$ | $0.92$ | $0.89$ | $0.04$ |
| $\frac12$ | $1$ | $1$ | $1$ | $1$ | $0$ |

*Idea of the proof* ([full proof](../explore/square.md#5-tame-densities-with-jinfty)). Theorem 4 covers $J<\infty$. So look at one side of a pole with $J=\infty$, and let $x$ be the distance to the pole. Let $x_n$ be the distance within which one observation is expected, and $m_n=x_nf(x_n)^2$. The two terms of $M_n$ are equal at a bounded multiple of $x_n$.

* *Far from the pole,* on a piece $(x,2x]$ with $x/x_n$ large, $f$ looks like $x^{-\beta}$ with many observations. So the usual limit holds there, with $C$ or $0.8255$ times the second term of $M_n$.
* *Near the pole,* one bin for $(0,x_n]$ costs at most $\int_0^{x_n}f^2$ plus a term of order $m_n$. With probability at least $\frac14$ there is no observation in $(0,x_n]$. Then a histogram has at most three values there, and it misses a fixed share of $\int_0^{x_n}f^2$.
* *For $\beta=\frac14$* the integral of the second term grows without bound in units of $m_n$, so only the far pieces count. *For $\beta=\frac12$* the same is true of $\int_0^{x_n}f^2$, and a bin with observations regains only a term of order $m_n$.
* *In between* both parts are of order $m_n$. In units of $x_n$ the sample near the pole becomes a Poisson process with intensity $(1-\beta)y^{-\beta}$, and $\kappa$ is the mean least loss for it, divided by the integral for $M_n$.

**Equal bins at a pole.** They do much worse.

> **Theorem 7 (equal bins)** (**Lean**, [`tame_equal`](../lean/PoleRisk/Tame.lean), and for $(1-\beta)x^{-\beta}$ [`equal_poles`](../lean/Survey/Poles.lean)). Let $f$ be a tame density on $[0,1]$ with a pole, and let $0<\beta<\frac12$ be the largest order of its poles, with $f\sim a|x-p|^{-\beta}$ on each side of order $\beta$, where $a>0$ may depend on the side. Then the least mean loss of $k$ equal bins, over all $k$, is of order
> $$n^{-\frac{1-2\beta}{2(1-\beta)}}.$$

In Lean "of order" means between two positive multiples for all large $n$. The side of a pole with a smaller order is described by the limit of $|x-p||f'|/f$, as before Theorem 6. Every $k\ge1$ counts, and $f\in L^2$ follows. The same holds without tameness if $f$ has finitely many monotone pieces, is $O(|x-p|^{-\beta})$ at every $p$, and is $\sim a|x-p|^{-\beta}$ on one side of one $p$ ([`equal_rate`](../lean/PoleRisk/Main.lean)). For $(1-\beta)x^{-\beta}$ the rates of the best bins in the next paragraph are **Lean** too ([`best_poles`](../lean/Survey/BestRate.lean)). For other tame $f$ they are **Paper**: Theorem 5 is in Lean, but not the order of $M_n$ at a pole $f\sim a|x-p|^{-\beta}$.

For $\frac14<\beta<\frac12$ this is exactly half the exponent of the best bins. So the loss of the best bins is the square of the loss of equal bins, up to constant factors. For $\beta\le\frac14$ the exponent is at least $\frac13$ and below $\frac12$, while the best bins have $n^{-2/3}$, with a factor $\log n$ at $\beta=\frac14$. The steepest pole decides, since one width $h$ serves all of $[0,1]$.

*Proof* ([checked](../reviews/roughness.md#equal-bins-several-poles-and-the-haar-estimate) by a second AI agent). Let $h=\frac1k$. The mean loss is the bias $\sum_Ib_I(f)^2$ plus the noise $\frac1{nh}\bigl(1-\sum_IP(I)^2\bigr)$. As $h\to0$, the noise is $\frac{1+o(1)}{nh}$.

* *Bias from above.* Take a side of order $\beta$. The bins that come within distance $h$ of the pole lie within distance $2h$ of it. So they have at most the integral of $f^2$ there, which is $O(h^{1-2\beta})$. The other bins start at a distance between $jh$ and $(j+1)h$ with $j\ge1$. As $f'$ is of order $x^{-\beta-1}$, such a bin has at most $h^3\sup f'^2=O(h^{1-2\beta}j^{-2\beta-2})$, and the sum over $j$ converges. A side of smaller order has $f\le x^{-\gamma}$ and $|f'|\le x^{-\gamma-1}$ near the pole for some $\gamma<\beta$, so it gives $O(h^{1-2\gamma})$. On the rest $f$ has bounded variation, which gives $O(h)$.
* *Bias from below.* Some bin lies within distance $2h$ of the pole, on a side of order $\beta$, and does not contain the pole inside. In units of $h$ it is $(\delta,\delta+1)$ with $0\le\delta\le1$. Its bias is at least $ch^{1-2\beta}$, since the variance of $y^{-\beta}$ on $(\delta,\delta+1)$ is positive and continuous in $\delta\in[0,1]$, and $f(h\,\cdot)h^\beta\to ay^{-\beta}$ in $L^2(0,2)$.

So for $h$ below some $h_0$ the mean loss is of order $h^{1-2\beta}+\frac1{nh}$, and the best $h$ is of order $n^{-1/(2-2\beta)}$. The finitely many $k<\frac1{h_0}$ have a positive bias that does not depend on $n$, since $f$ is unbounded. So the lower bound holds for every $k$. $\square$

The Lean proof differs in three steps, and no human has read it. From above it needs no derivative: where $f$ is monotone, a bin has a bias of at most $h$ times the change of $f^2$, and on a piece that stays at distance $h$ from the poles these changes add up to $O(h^{-2\beta})$. From below, $f$ on the first third of the bin $(\delta,\delta+1)$ exceeds $f$ on the last third by at least a multiple of $h^{-\beta}$. Few bins have at least the bias of many, since cutting the bins further never adds bias.

The same formula with $\beta=1-a$ holds for Beta$(a,b)$ with $1<a<\frac32$ and $b\ge a$, which have no pole at $0$ ([there](oracle-loss.md#equal-bins-against-free-widths)). An exact calculation for $(1-\beta)x^{-\beta}$ with $\beta=0.1,0.2,0.3,0.4$ agrees with the exponent: between $n=10^6$ and $10^8$ it differs by less than $0.001$.

**What else can make $J$ infinite?** By Hölder's inequality, on $[0,1]$ or on the whole line,
$$J\le\Bigl(\int f^2\Bigr)^{1/3}\Bigl(\int|f'|\Bigr)^{2/3}.$$
So $J=\infty$ needs $f\notin L^2$ or infinite variation. Since $\int f^2\le\sup f$, the tails alone cannot make $\int f^2$ infinite. A bounded tame density has finite variation, also on the whole line. So for tame densities only poles remain. Without tameness there are two more problems:

| Problem | Example | What goes wrong |
|:--|:--|:--|
| Pole | $x^{-\beta}$ with $\frac14\le\beta<\frac12$ | the peak is unseen |
| Endless waves | $1+\frac12\sin(x^{-a})$ with $a\ge\frac12$, up to a constant factor | the waves are unseen. $J=\infty$, though $f$ is bounded |
| Infinitely many jumps, or a staircase like Cantor's | | $J$ can be $0$, since $f'$ does not see them. $V_p(f^2)$ does |

**Waves** (**Conjecture**, from a heuristic). One bin over many short waves still gets their mean right. So only their variance is lost, not all of $f^2$. Let $f$ be $1+\frac12x^b\sin(x^{-a})$ near $0$, with $b\ge0$ and $a-b>\frac12$. A wave at $x$ has length of order $x^{a+1}$. It is shorter than a natural length for $x$ below $n^{-1/(1+a+2b)}$, and there the variance is of order $x^{2b}$. This suggests the rate
$$n^{-(1+2b)/(1+a+2b)}.$$
For $b=0$ this is the order of $M_n$, for example $n^{-1/2}$ for $\sin\frac1x$. For $b>0$ the order of $M_n$ is $n^{-1/(1+a-b)}$, which is larger. So Theorem 5 should fail for such waves. Perhaps one formula covers poles and waves, with the variance of $f$ over a natural length in place of $f^2$.

**From the sample alone** a histogram can have this rate up to the factor $(\log n)^{2/3}$, for every $f$ as in Theorem 5 that is in $L^2$ ([Theorem 10](#the-rates)).

### 5. The worst case over a class

Sections 1 to 4 fix one $f$. For a whole class with poles, the exponent is known too, up to logarithms: see [Sart (2021)](https://doi.org/10.1214/21-EJS1856), Theorem 1 and Proposition 2, for classes that contain ours.

**Theorem 8** (**Lean**: the lower bound is [`class_bound`](../lean/Survey/ClassBound.lean), the upper bound [`flat_rule`](../lean/Survey/FlatRule.lean), and [`FlatBound.class`](../lean/Survey/FlatRule.lean) for other $\lambda,K$). *Let $0<\alpha\le1$, $0<p\le2$ and $0<b=\frac1p-\alpha<\frac12$. Let $\mathcal D$ be the densities $f$ on $[0,1]$ with $\bigl(\int_0^{1-h}|f(x+h)-f(x)|^pdx\bigr)^{1/p}\le Lh^\alpha$ for $0<h<1$, and let*
$$r=\min\Bigl\{\frac{2\alpha}{2\alpha+1},\ \frac{1-2b}{1-b}\Bigr\}.$$
*There are $c,C,A>0$, which depend only on $\alpha,p,L$, such that, for large $n$, every estimate has mean loss at least $cn^{-r}$ for some $f\in\mathcal D$, and the pruned tree of [section 6](#6-a-histogram-from-the-sample-with-these-rates), which is a histogram, with fixed $\lambda\ge2500$ and $K\ge100$ has at most $C(\log n)^An^{-r}$ for all $f\in\mathcal D$.* Here $C$ depends on $\lambda$ and $K$ too. How large $n$ must be depends on the same numbers. One pruned tree serves all $\alpha,p,L$, all of $\mathcal F$ and the tame densities ([Theorem 10](#the-rates)). In Lean $f\in L^2$ is part of the definition of $\mathcal D$. By the first fact below it holds anyway (**Paper**).

* The second exponent is the smaller one if $b>\frac1{2(\alpha+1)}$. For $\alpha=1$ this is $b>\frac14$.
* The density $(1-\beta)x^{-\beta}$ is in such a class, for large $L$, with $b=\beta$ if $\alpha<1$ (**Lean**, [`pole_in_class`](../lean/Survey/ClassBound.lean)), and with every $b>\beta$ if $\alpha=1$. It just fails for $\alpha=1$ and $b=\beta$: there the norm at step $h$ is of order $h(\log\frac1h)^{1/p}$. Let $\beta>\frac14$ and $b=\beta$, and take $\alpha<1$ with $\beta>\frac1{2(\alpha+1)}$. Then $r$ is the exponent of the best bins at this one pole. So for them, in exponent, the pole is as bad as anything in its class.
* The lower bound with the second exponent is Birgé's (see [Earlier work](#earlier-work)). He left the rate open. [Sart (2021)](https://doi.org/10.1214/21-EJS1856) found it up to logarithms, and for $\alpha<1$ also with a dyadic histogram. What is ours is the plain rule of section 6, a histogram at $\alpha=1$, and the proof in Lean. The upper bound also holds for thresholded Haar coefficients, which need not give a histogram. It was [checked](../reviews/roughness.md#the-worst-case-over-a-class) in that form as well.
* For $\beta\ge\frac14$ the best equal bins at a pole have only half the exponent ([Theorem 7](#4-the-rate-for-every-tame-density)). Efromovich's rate for Sobolev classes in $L^2$ comes to the same half: $x^{-\beta}$ is in such a class for every smoothness $\alpha<\frac12-\beta$, but not for $\alpha=\frac12-\beta$, where $\frac{2\alpha}{2\alpha+1}=\frac{1-2\beta}{2(1-\beta)}$.

*Proof of the lower bound.* The first exponent is classical, from bumps of width $w$ and height $c'w^\alpha$ on a uniform density. If $c'$ is small, all these densities satisfy $|f(x+h)-f(x)|\le Lh^\alpha$. So they are in $\mathcal D$ for every $p$ and $L$. For the second, compare the uniform density with one that is $1-\frac1n$ plus a block of mass $\frac1n$, width $h$ and height $H=2^{-1/p}Lh^{-b}$. Then $h^{1-b}$ is of order $\frac1n$. At step $h'$ the density changes by $H$ on a set of length at most $2\min(h,h')$, and nowhere else. So the norm is at most $Lh^{-b}\min(h,h')^{\alpha+b}\le Lh'^\alpha$. The likelihood ratio of the samples is at least $(1-\frac1n)^n$, so no test tells the two apart. Their squared distance is $H^2h-n^{-2}$. This is of order $H^2h$, which is of order $h^{1-2b}$, that is $n^{-(1-2b)/(1-b)}$.

*Two facts for the upper bound.* Let $I$ run over the dyadic intervals of level $j$, which have the length $2^{-j}$. Let $b_I$ be the Haar coefficients of $f$, $P(I)$ the mass, $\delta=\frac12-b$ and $q=\frac1b$. Constants depend on $\alpha,p,L$.

* *Coefficients:* $\bigl(\sum_I|b_I|^p\bigr)^{1/p}\le C2^{-j\delta}$. For $p\ge1$ this is Hölder's inequality. For $p<1$ take constants $s_i$ on the dyadic intervals of level $i$ with $\lVert f-s_i\rVert_p\le C2^{-i\alpha}$. On each interval a value $f(y)$ will do: average $|f(x)-f(y)|^p$ over $x$ and $y$ in it. A step function of level $i$ has $L^1$ norm at most $2^{i(1/p-1)}$ times its $L^p$ norm, on each interval. Since $2^{i(1/p-1)}2^{-i\alpha}=2^{-i(1-b)}$, the differences $s_{i+1}-s_i$ can be summed over $i\ge j$. So $s_i$ converges in $L^1$, and the limit is $f$, since $s_i\to f$ in $L^p$. The coefficients of $s_j$ at level $j$ are $0$.
* *Masses:* $\bigl(\sum_IP(I)^q\bigr)^{1/q}\le Cj2^{-j(1-b)}$ for $j\ge1$. Go from level to level. The averages $2^jP(I)$ change by $2^{j/2}|b_I|$, and $\lVert(b_I)\rVert_q\le\lVert(b_I)\rVert_p$ since $q>2\ge p$. So $2^{-jb}$ times the $\ell_q$ norm of the averages of level $j$ grows by at most a constant at each level.

The first fact also gives $\int f^2\le1+\sum_j\lVert(b_I)\rVert_2^2\le C$ on the class, since $p\le2$. The proof ends with part 5 in the [proof of the rates](#proof-of-the-rates).

### 6. A histogram from the sample with these rates

One simple rule has the rates of sections 4 and 5, for steep poles and for classes up to a power of $\log n$. It knows nothing about $f$.

**The rule.** Cut $[0,1]$ into halves, quarters and so on. The intervals are half-open, and the last one of each level contains $1$. Let $I$ hold $N_I$ observations, $N_I^-$ and $N_I^+$ in its halves. Cutting $I$ has the gain and the price
$$\hat b_I^2=\frac{(N_I^+-N_I^-)^2}{n^2|I|},\qquad\lambda\,\frac{N_I}{n^2|I|}.$$
Fix $\lambda\ge2500$ and $K\ge100$. An interval $I$ may be cut if $|I|\ge n^{-2}$ and $N_I\ge K\log n$. This is the *floor* on the counts. A *tree* is a finite set $T$ of dyadic intervals that has with $I$ every dyadic interval that contains $I$. Cut them all. What is left are the *leaves*. The empty set is a tree with the leaf $[0,1]$. Among the trees of intervals that may be cut, let $\widehat T$ be one with the largest sum of gain minus price. If there are several, choose by the counts alone. Put $\frac{N_Q}{n|Q|}$ on each leaf $Q$. This histogram is the **pruned tree**. It is CART with halving, pruned with a price that depends on the count. In wavelet terms it keeps a tree of Haar coefficients. Both are old ideas, and Sart has a similar rule, see [Dyadic trees](#dyadic-trees).

**Why this price?** Let $\bar f_I=\frac{P(I)}{|I|}$ and $w_I=\frac{\bar f_I}n$. Without a trend the mean gain is about $w_I$, and the price is about $\lambda w_I$. A cut of $I$ replaces the height $\bar f_I$ by two heights with the sum $2\bar f_I$. So the leaves $Q$ of every tree $T$ have (**Lean**, [`noise_leaves`](../lean/FlatPrice/Spread.lean))
$$\sum_Qw_Q=\frac1n+\sum_{I\in T}w_I.\tag{6}$$
The left side is the usual bound for the noise of a histogram with the bins $Q$. So the price is fair: the ancestors that a tree must have cost nothing extra.

**Why a floor?** There are at most $4^D$ trees with $D$ cuts, so a constant price is enough against chance cuts, if no interval with few observations is cut.

#### The best tree

Let $f_T$ have the averages of $f$ on the leaves of $T$. The pruned tree loses at most a multiple of what the best tree costs, chosen with $f$ known.

**Theorem 9** (**Lean**, [`flat_tree`](../lean/Survey/FlatPrice.lean)). *For every density $f\in L^2[0,1]$ and every $n\ge2$ the pruned tree has*
$$\mathbb EL\le5\lambda\min_T\Bigl\{\int_0^1(f-f_T)^2+\sum_{I\in T}w_I\Bigr\}+\frac{5\lambda}n+\frac{16}{n^2}\Bigl(1+\int_0^1f^2\Bigr),$$
*over all trees $T$ whose intervals have $|I|\ge n^{-2}$ and $P(I)\ge\frac{2K\log n}n$.*

In Lean the bins are $[a,b)$, so an observation at $1$ is in no bin. This has probability zero.

*Proof* ([checked](../reviews/roughness.md#a-constant-price-and-a-floor) by a second AI agent). Let $b_I$ be the Haar coefficients of $f$, and $\xi_I=\hat b_I-b_I$. Then $\mathbb E\xi_I^2\le w_I$. The function $1$ and the Haar functions of a tree $T$ are an orthonormal basis of the step functions on its leaves. So $f_T$ has the coefficients $1$ and $b_I$, the histogram of $T$ has $1$ and $\hat b_I$, and its loss is
$$\sum_{I\in T}\xi_I^2+\int_0^1(f-f_T)^2,\qquad\int_0^1(f-f_T)^2=\int_0^1f^2-1-\sum_{I\in T}b_I^2=\sum_{I\notin T}b_I^2.\tag{5}$$

* *A good event $\Omega$.* All dyadic $I$ with $|I|\ge n^{-2}$ have: if $P(I)\ge\frac{K\log n}{2n}$ then $\frac12nP(I)\le N_I\le2nP(I)$, and otherwise $N_I<K\log n$. There are less than $2n^2$ such $I$. By Chernoff's inequality $\mathbb P(\Omega^c)\le4n^2n^{-K/16}\le4n^{-4.25}$. Every leaf is at least $\frac12n^{-2}$ long, so always $L\le2\int f^2+4n^2$. Thus $\mathbb EL1_{\Omega^c}\le16n^{-2}(1+\int f^2)$.
* *Comparison.* Take $T$ as in the theorem. On $\Omega$ its intervals may be cut. So $\widehat T$ is at least as good as $T$, and the intervals in both trees cancel. Use $b_I^2\le2\hat b_I^2+2\xi_I^2$ on $T\setminus\widehat T$, $\hat b_I^2\le2b_I^2+2\xi_I^2$ on $\widehat T\setminus T$, and $\frac12w_I\le\frac{N_I}{n^2|I|}\le2w_I$ on both. By (5)
$$L\le5\sum_{I\notin T}b_I^2+\sum_{I\in T}(4\lambda w_I+2\xi_I^2)+X,\qquad X=\sum_{I\in\widehat T\setminus T}(5\xi_I^2-\lambda w_I).\tag{7}$$
It remains to bound $\mathbb EX1_\Omega$. Let $\mathcal A$ be the set of $I$ with $|I|\ge n^{-2}$ and $P(I)\ge\frac{K\log n}{2n}$. On $\Omega$ it contains $\widehat T$.
* *Clusters.* $\widehat T\setminus T$ is a union of trees, each with a leaf $Q\in\mathcal A$ of $T$ as its root. Leaves of $T$ outside $\mathcal A$ are not cut on $\Omega$. Each $Q\in\mathcal A$ is the root of a cluster. If $J$ is the root of a cluster, then the largest $I\subset J$ in $\mathcal A$ with $\bar f_I\notin[\frac12\bar f_J,2\bar f_J]$ are roots of new clusters. The cluster $C(J)$ has the $I\subset J$ in $\mathcal A$ that are in none of these. With $I$ it has every interval between $I$ and $J$. So $\widehat T\setminus T$ meets a cluster in nothing or in a tree $R$ with root $J$. Hence $X\le\sum_JY_J$ with
$$Y_J=\max\Bigl(0,\max_{R\subset C(J)}\sum_{I\in R}(5\xi_I^2-\lambda w_I)\Bigr).$$
* *One cluster:* $\mathbb EY_J1_\Omega\le320w_J$.
    * Let $R$ have $D$ intervals, and let $Q$ run through its $D+1$ leaves. Let $I_Q\in C(J)$ be the interval of which $Q$ is a half. Only $I_Q$ must be in $\mathcal A$, and $Q$ may have any mass. By orthogonality
    $$\sum_{I\in R}\xi_I^2\le\sum_Q\frac{(N_Q-nP(Q))^2}{n^2|Q|}\le4w_J\sum_Qx_Q^2,\qquad x_Q=\frac{N_Q-nP(Q)}{s_Q},\quad s_Q^2=nP(I_Q).$$
    * On $\Omega$ we have $|x_Q|\le2s_Q$, since $N_Q\le N_{I_Q}\le2s_Q^2$. Also $s_Q>5$. Write
    $$e^{x^2/16}=\frac2{\sqrt\pi}\int e^{ax-4a^2}da.$$
    The integrand is a normal density in $a$ with mean $\frac x8$ and variance $\frac18$, up to a factor. So for $|x|\le2s$ the part with $|a|\le s$ is at least half of the integral.
    * For numbers $|a_Q|\le s_Q$ put $u_Q=\frac{a_Q}{s_Q}$. The counts are multinomial, $1+y\le e^y$, and $e^u-1-u\le u^2$ for $|u|\le1$. So
    $$\mathbb E\exp\sum_Qa_Qx_Q\le\exp\Bigl(n\sum_QP(Q)(e^{u_Q}-1-u_Q)\Bigr)\le\exp\sum_Qa_Q^2.$$
    * Together $\mathbb E1_\Omega\exp\bigl(\frac1{16}\sum_Qx_Q^2\bigr)\le\bigl(\frac4{\sqrt\pi}\int e^{-3a^2}da\bigr)^{D+1}=\bigl(\frac4{\sqrt3}\bigr)^{D+1}\le\bigl(\frac{16}3\bigr)^D$.
    * In $C(J)$ we have $w_I\ge\frac12w_J$. So $Y_J\le w_J\max_R\bigl(\frac{5}{w_J}\sum_R\xi_I^2-\frac{\lambda D}2\bigr)^+$. Use $y^+\le320e^{y/320}$, and that there are at most $4^D$ trees $R$ with $D$ intervals:
    $$\mathbb EY_J1_\Omega\le320w_J\sum_{D\ge1}\Bigl(4\cdot\frac{16}3e^{-\lambda/640}\Bigr)^D\le320w_J.$$
* *All clusters.* Let $I$ be a new root in the cluster of $J$. Then $\bar f_I\le2|\bar f_I-\bar f_J|$. Since $nP(I)\ge\frac K2\log n$,
$$w_I=\frac{|I|\bar f_I^2}{nP(I)}\le\frac{8}{K\log n}|I|(\bar f_I-\bar f_J)^2.$$
The new roots in $J$ are disjoint, so together they have $\sum w_I\le\frac8{K\log n}\int_J(f-\bar f_J)^2$. There are at most $1+2\log_2n\le5\log n$ levels, so at most $5\log n$ roots lie in each other. Hence all new roots together have
$$\sum w_I\le\frac{40}K\int_0^1(f-f_T)^2.$$
**The floor cancels the number of levels.**
* *Sum.* The first roots are leaves of $T$, and (6) gives their $\sum w_Q$. Thus
$$\mathbb EX1_\Omega\le320\Bigl(\frac1n+\sum_{I\in T}w_I\Bigr)+128\int_0^1(f-f_T)^2.$$
With (7) the factors are at most $5+128$, $4\lambda+2+320$ and $320$. All are at most $5\lambda$. $\square$

#### The rates

For an interval $I$ let $b_I(g)^2=\int_I(g-\bar g_I)^2$, and infinite if $g\notin L^2(I)$. Then $V_{2/3}(g)=\sup\sum_Ib_I(g)^{2/3}$ over finite families of disjoint intervals. Let $F_n$ be the supremum of $\int_Af^2$ over the sets $A\subset[0,1]$ with $\int_Af\le\frac{\log n}n$. This is what the floor can hide.

**Theorem 10** (**Lean**. [`flat_rule`](../lean/Survey/FlatRule.lean) has parts 1, 3, 4 and 5 for one rule with $\lambda=2500$ and $K=100$. Part 1 with the power of $1+V$, and part 2, are in [`flat_rate`](../lean/Survey/FlatPrice.lean). Piecewise constant $f$ are in [`flat_tame`](../lean/Survey/FlatTame.lean), and the bound for $F_n$ is [`unseen_le_M`](../lean/Survey/FlatRule.lean). For other $\lambda,K$ see `flat_rate`, `flat_tame`, [`FlatBound.best`](../lean/Survey/FlatRule.lean) and [`FlatBound.class`](../lean/Survey/FlatRule.lean)). *The pruned tree has the following mean loss. The constants $C$ do not depend on $n$, but they depend on $\lambda$ and $K$.*

1. *Let $V=V_{2/3}(f^2)<\infty$. Then $\mathbb EL\le C(1+V)^{3/2}\bigl(\frac{\log n}n\bigr)^{2/3}$ for $n\ge2$, where $C$ does not depend on $f$.*
2. *Let $f\ge m>0$ and $V_p(f^2)\le W$ with $p>\frac23$. Then $\mathbb EL\le Cn^{-2/3}$ for $n\ge2$, where $C$ depends on $f$ only through $p,m,W$.*
3. *Let $f\in L^2$ be tame and not piecewise constant. Then for large $n$*
$$\mathbb EL\le C(M_n+F_n),\qquad F_n\le C(\log n)^{2/3}M_n.$$
*So $\mathbb EL$ is at most $C(\log n)^{2/3}$ times the mean loss of the best bins after the data, also if $J=\infty$. Here $C$ depends on $f$.*
4. *Let $f$ be tame with $J<\infty$. Then $\mathbb EL=O(n^{-2/3})$. If $f$ is piecewise constant, even $\mathbb EL=O(\frac{\log n}n)$.*
5. *Let $\mathcal D$ and $r$ be as in [Theorem 8](#5-the-worst-case-over-a-class). There are $C$ and $A$, which depend only on $\alpha,p,L$, such that for large $n$ all $f\in\mathcal D$ have $\mathbb EL\le C(\log n)^An^{-r}$.*

In Lean $\int f^4<\infty$ is a separate hypothesis of parts 1 and 2. On paper it is part of $V<\infty$.

Part 2 is false without $f\ge m$, for this floor and for the [floor by the crowd](#a-floor-by-the-crowd): both can lose $(\log n)^{2/3}$, even with $f\le3$ and dyadic intervals in $V_p$ (**Lean** for this floor, with $f\le2$, [`FlatRule.floor_log`](../lean/Survey/FloorLog.lean); **Paper** for the other). The pruned tree without a floor, and with the price $960\bigl(1+\log^+\frac{N_I}{n^{4/3}|I|^2}\bigr)\frac{N_I}{n^2|I|}$ in place of $\lambda\frac{N_I}{n^2|I|}$, needs no lower bound on $f$. It has the rate $n^{-2/3}$ over the whole class $V_p(f^2)\le W$, for each $p>\frac23$ (**Lean**, [`no_log_hist`](../lean/Survey/NoLogHist.lean); [proof in words](../explore/addresses.md#a-histogram-with-this-rate)). No estimator has a better rate there (**Lean**, [`no_log`](../lean/Survey/NoLog.lean)). But at a pole $x^{-\beta}$ with $\beta>\frac14$ this price loses at least the same power of $\log n$ as the floor $K\log n$, and at $x^{-1/4}/\log\frac1x$ it loses at least $(\log n)^{1/3}$ (**Paper**, [Proposition 10](../explore/addresses.md#7-where-the-raised-price-loses), not checked by a second agent).

**Poles** (**Lean**, [`flat_rule`](../lean/Survey/FlatRule.lean), and [`best_poles`](../lean/Survey/BestRate.lean) for the best bins). *For $f=(1-\beta)x^{-\beta}$ with $0<\beta<\frac12$ and large $n$ the mean loss of the pruned tree is at most of the order in the table. That of the best bins has the order given there.*

| | $\beta<\frac14$ | $\beta=\frac14$ | $\beta>\frac14$ |
|:--|:--|:--|:--|
| Best bins | $n^{-2/3}$ | $n^{-2/3}\log n$ | $n^{-(1-2\beta)/(1-\beta)}$ |
| Pruned tree | $n^{-2/3}$ | $n^{-2/3}\log n$ | $(\frac{\log n}n)^{(1-2\beta)/(1-\beta)}$ |

So only for $\beta>\frac14$ a power of $\log n$ is lost, and it is below $\frac23$. This comes from part 3, since $F_n$ has the order $(\frac{\log n}n)^{(1-2\beta)/(1-\beta)}$ for $0<\beta<\frac12$. [Another floor](#a-floor-by-the-crowd) avoids this. With the floor $K\log n$ the loss is real: for a pole at $0$ the table has the exact order for $\beta>\frac14$ (**Lean**, [`pole_order`](../lean/Survey/PoleOrder.lean) for $\lambda=2500$ and $K=100$). The lower bound holds for all $\lambda$ and $K>0$ (**Lean**, [`FlatRule.pole_low`](../lean/Survey/PoleOrder.lean)). The idea: the leaf at the pole is a half of an interval with $N_I\ge K\log n$, or it is $[0,1]$. So on $\Omega$ it has at least a fixed multiple of the mass $\frac{\log n}n$, and its bias is at least a fixed multiple of $F_n$.

**Which densities are in part 1?**

* *All of $\mathcal F$, and more* (**Lean**, [`Rough.two_thirds`](../lean/Survey/RoughRate.lean), [`ConditionA.two_thirds`](../lean/Survey/RoughRate.lean), [`tame_two_thirds`](../lean/Survey/RoughRate.lean)). On $\mathcal F$ we have $V_{2/3}\le V_p^{2/(3p)}<\infty$ by Hölder's inequality. Densities with condition [(A)](../explore/square.md#1-results) for $f^2$ have $V<\infty$ too, and so do all tame densities with $J<\infty$. For these part 4 is better. It covers densities outside $\mathcal F$, such as $x^{-1/4}/\log\frac1x$ up to a factor.
* *The bound is uniform,* since $f$ enters only through $V$. The limit $CJ$ is not uniform over such a class. For $f\in\mathcal F$ that comes near $0$ and is not tame, we have only this part.
* *Its logarithm is needed* (**Lean**, [`log_needed`](../lean/Survey/LogNeeded.lean)). Fix $M>1$ and $v>0$. Over the densities with $f\le M$, $V_{2/3}(f)\le v$ and $V_{2/3}(f^2)\le v$ no estimator has a better order than $(\frac{\log n}n)^{2/3}$ in the worst case. With part 1 this is the minimax rate for $p=\frac23$ ([table](#2-the-usual-classes-are-steps-on-one-scale)).
* *It does not contain part 5, nor the other way round.* For $(1-\beta)x^{-\beta}$ with $\frac14\le\beta<\frac12$ we have $V=\infty$ (**Lean**, [`pole_infinite`](../lean/Survey/PoleRough.lean)), but part 5 gives a rate. All $f$ of bounded variation are in both, with the exponent $\frac23$: in Theorem 8 take $\alpha=1$ and $\frac45\le p<1$ (**Paper**). But there is a bounded density with $V<\infty$ for which no choice of $\alpha$ and $p$ in Theorem 8 gives an exponent above $1-\frac1{\sqrt5}\approx0.553$ (**Lean**, [`spiked_exponent`](../lean/Survey/SpikeDensity.lean)).

*Proof of the last claim* ([checked](../reviews/roughness.md#finite-roughness-of-order-frac23) by a second AI agent; Lean has other numbers and widths of the spikes). Let $f$ be a positive constant plus spikes of height $1$: for each $k\ge k_0$, $\lceil2^k/k^2\rceil$ spikes of width $w_k=8^{-k}$, equally spaced in $[2^{-k},2^{1-k})$. For large $k_0$ the mass can be $1$, and the gaps are longer than the spikes beside them.

* A spike has two jumps, so at most two intervals of a family have one of them inside. A spike has squared norm $w_k$. So $V_{2/3}(f)\le2\sum_k\lceil2^k/k^2\rceil w_k^{1/3}<\infty$, and the same holds for $f^2$.
* At step $h=w_k$ the density changes by $1$ on all spikes of stage $k$. So $\int|f(x+h)-f(x)|^pdx\ge2^kk^{-2}w_k=h^{2/3}k^{-2}$. If $f$ is in the class of Theorem 8, then $\alpha p\le\frac23$. With $s=\frac1p$ this is $\alpha\le\frac{2s}3$, so $b\ge\frac s3$ and $r\le\min\bigl\{\frac{4s}{4s+3},\frac{3-2s}{3-s}\bigr\}$. The first term grows in $s$ and the second falls. They are equal at $s=\frac34(\sqrt5-1)$, with the value $1-\frac1{\sqrt5}$. $\square$

#### Proof of the rates

By Theorem 9 it is enough to find one good tree for each $f$. Put $\tau=\frac{\log n}n$, $\mu=2K\tau$ and $g=f^2$.

**The tree for parts 1 to 4.** Let $s>0$. Go down from $[0,1]$, and cut $I$ if $P(I)\ge\mu$, $|I|\ge n^{-2}$ and $b_I(f)^2>s^2\bar f_I$. This gives $T$. A leaf $Q$ is *good* if $b_Q(f)^2\le s^2\bar f_Q$. Otherwise it is *light*, $P(Q)<\mu$, or *short*, $|Q|<n^{-2}$. The bias $\int(f-f_T)^2$ is the sum of $b_Q(f)^2$ over the leaves, and $\sum_{I\in T}w_I$ is the *price*.

**Two inequalities.** For $f\ge0$
$$\bar f_I\,b_I(f)\le b_I(g),\qquad b_I(f)^2\le|I|^{1/2}b_I(g).$$
Let $c\ge0$ with $c^2=\bar g_I$. Then $c\ge\bar f_I$, and $|g-c^2|=|f-c|(f+c)$ is at least $c|f-c|$ and at least $(f-c)^2$. Also $b_I(f)^2\le\int_I(f-c)^2$. The first bound gives $b_I(g)^2\ge c^2b_I(f)^2$. The second gives $b_I(f)^2\le\int_I|g-\bar g_I|\le|I|^{1/2}b_I(g)$. For $I\in T$ the first inequality gives $s^2\bar f_I^3\le\bar f_I^2b_I(f)^2\le b_I(g)^2$, so
$$s^2\bar f_I\le s^{4/3}b_I(g)^{2/3}\qquad(I\in T).\tag{8}$$

*Part 1* ([checked](../reviews/roughness.md#a-constant-price-and-a-floor) by a second AI agent). Take $s^2=\tau$.

* *Price.* $\sum_{I\in T}w_I=\frac1{\log n}\sum_{I\in T}s^2\bar f_I\le5s^{4/3}V$, as the intervals of one level are disjoint and there are at most $5\log n$ levels.
* *Good leaves.* $b_Q(f)^6\le b_Q(f)^2s^4\bar f_Q^2\le s^4b_Q(g)^2$. So they have at most $s^{4/3}V$ together.
* *Light leaves.* For every $Q$
$$b_Q(f)^2\le2P(Q)^{2/3}b_Q(g)^{2/3}.\tag{9}$$
For if $\bar f_Q^2\ge\frac12\bar g_Q$, then $b_Q(f)^2=|Q|(\bar g_Q-\bar f_Q^2)\le|Q|\bar f_Q^2$ and $b_Q(f)\le b_Q(g)/\bar f_Q$. So $b_Q(f)^{4/3}b_Q(f)^{2/3}\le(|Q|\bar f_Q^2)^{2/3}(b_Q(g)/\bar f_Q)^{2/3}$, which is $P(Q)^{2/3}b_Q(g)^{2/3}$. Otherwise $\frac12|Q|\bar g_Q\le b_Q(f)^2\le|Q|^{1/2}b_Q(g)$, so $\int_Qf^4=b_Q(g)^2+|Q|\bar g_Q^2\le5b_Q(g)^2$. By Hölder's inequality $\int_Qf^2\le P(Q)^{2/3}(\int_Qf^4)^{1/3}$, and $5^{1/3}<2$. So the light leaves have at most $2\mu^{2/3}V$.
* *Short leaves* have at most $\sum_Qn^{-1}b_Q(g)\le n^{-1}V^{3/2}$, by the second inequality.

The family $\{[0,1]\}$ alone gives $b_{[0,1]}(g)\le V^{3/2}$. So $\int f^2=1+b_{[0,1]}(f)^2\le1+V^{3/2}$, and $f\in L^2$. Now use Theorem 9.

*Part 2* ([checked](../reviews/roughness.md#a-constant-price-and-a-floor) by a second AI agent). Take $s^2=\frac1n$, so $w_I=s^2\bar f_I$. By Hölder's inequality $V\le W^{2/(3p)}$. Good leaves have at most $n^{-2/3}V$ and short ones $n^{-1}V^{3/2}$, as in part 1. Let $\sigma_I=b_I(g)|I|^{-3/2}$, and let $G(x)$ be the supremum of $\sigma_I$ over all dyadic $I$ that contain $x$.

* *Where $G$ is large.* The set where $G>y$ is a union of disjoint dyadic intervals with $\sigma_I>y$. Since $\sum_I\sigma_I^p|I|\le W$ over disjoint intervals, its length is at most $\min(1,Wy^{-p})$. So
$$\int_0^1G^{2/3}\le\int_0^\infty\tfrac23y^{-1/3}\min(1,Wy^{-p})dy=\frac{3p}{3p-2}W^{2/(3p)}.$$
* *Price.* Let $T$ be nonempty. By (6) the price is at most $\sum_Qw_Q$. Each leaf $Q$ is a half of some $I\in T$, so $w_Q\le2w_I$. By (8) $w_I\le n^{-2/3}\sigma_I^{2/3}|I|$, so $w_Q\le4n^{-2/3}\int_QG^{2/3}$. Together this is at most $4n^{-2/3}\int_0^1G^{2/3}$. So the number of levels does not count. For $p=\frac23$ the integral can diverge.
* *Light leaves.* Let $Q$ be light and a half of $I\in T$. Then $|Q|\le\frac\mu m$. By (8) $m\le\bar f_I\le n^{1/3}\sigma_I^{2/3}|I|$, so $\sigma_I\ge n^{-1/2}\bigl(\frac{m^2}{2\mu}\bigr)^{3/2}$. So by the first step all such $I$ together have at most the length $\ell=Wn^{p/2}\bigl(\frac{2\mu}{m^2}\bigr)^{3p/2}\le Cn^{-p}(\log n)^{3p/2}$. By Hölder's inequality the light leaves have $\sum b_Q(g)^{2/3}\le W^{2/(3p)}\ell^{1-2/(3p)}$. This is at most a constant times a negative power of $n$, and (9) has only the factor $2\mu^{2/3}$ in front. If $[0,1]$ itself is light, then $n$ is bounded.

*Part 3, the tree* ([checked](../reviews/roughness.md#part-3-and-the-classes-with-a-floor) by a second AI agent). The Lean proof is another one: it drops the light intervals from a tree for the [older price](#an-older-price). Take $s^2=\frac1n$ again, and let $C$ depend on $f$ and $K$. Let $F$ be the supremum of $\int_Af^2$ over the sets with $\int_Af\le\mu$. Such a set is a union of at most $2K+1$ sets with mass at most $\tau$. So $F\le(2K+1)F_n$. Put
$$H=\frac{2F}\mu.$$
A set $A\subset\{f>H\}$ with mass at most $\mu$ has $H\int_Af\le\int_Af^2\le F$, so its mass is at most $\frac\mu2$. So $\{f>H\}$ itself has at most the mass $\frac\mu2$, and it holds at most $F$ of $\int f^2$.

Cut $[0,1]$ into finitely many pieces on which $f$ and $|g'|$ are monotone. Do this so that $f$ is bounded on each of them, except on the *pole pieces*. There $f\to\infty$ at one end, and $f$ and $|g'|$ fall with the distance from it. Let $E$ be the set of all ends of pieces.

* *Good leaves* have together at most $\sum_Qw_Q$, which by (6) is $\frac1n$ plus the price.
* *Light and short leaves.* Let $f_1=\min(f,H)$. It has variation at most $CH$. If $c$ is the infimum of $f_1$ on $Q$, and $v_Q$ its variation there, then
$$b_Q(f)^2\le2\int_Q(f-f_1)^2+2\int_Q(f_1-c)^2\le2\int_{Q\cap\{f>H\}}f^2+2v_Q\int_Qf_1.$$
For light $Q$ the last integral is at most $\mu$. For short $Q$ it is at most $n^{-2}H$, which is at most $\mu$ for large $n$, as $2F\le2\int f^2\le(2K\log n)^2$. So these leaves have together at most $2F+2\mu CH\le CF$.
* *Price.* Let $T$ be nonempty, and let the leaf $Q$ be a half of $I_Q\in T$. By (6) the price is at most $\sum_Qw_Q\le2\sum_Qw_{I_Q}$. Call $I$ *far* if its distance to $E$ is at least $|I|$, and *near* otherwise.
    * *Near.* For $I\in T$ we have $P(I)\le|I|H+\frac\mu2\le|I|H+\frac12P(I)$. So $\bar f_I\le2H$, and $w_I\le\frac{2H}n=\frac{2F}{K\log n}$. Each level has boundedly many near intervals, and there are at most $5\log n$ levels. So they add at most $CF$. Again the floor cancels the number of levels.
    * *Far, one interval.* Then $I$ is inside a piece. Let $|g'|$ fall with the distance $y$ from one end of it, and let $y_I\ge|I|$ be the smallest distance in $I$. Then $b_I(g)^2\le|I|^3g'(y_I)^2$, and by (8) $w_I\le|I|n^{-2/3}|g'(y_I)|^{2/3}$. On a pole piece also $1\le nP(I)\le n|I|f(y_I)$, so $w_I\le\frac{f(y_I)}n\le|I|f(y_I)^2$. Hence $w_I\le|I|\psi(y_I)$, where
    $$\psi=\min\bigl\{f^2,n^{-2/3}|g'|^{2/3}\bigr\}\text{ on pole pieces},\qquad\psi=n^{-2/3}|g'|^{2/3}\text{ on the others}.$$
    * *Far, the sum.* On a piece $\psi$ falls in $y$. Let $\{\psi>u\}$ have length $z$ there, and look at the leaves with $\psi(y_{I_Q})>u$. Those with $I_Q$ inside $\{\psi>u\}$ have together at most the length $z$. For the others $I_Q$ contains the point at distance $z$. So these $I_Q$ are nested, and the largest has length at most its $y_I\le z$. Together this is at most $2z$. Integrate over $u$: $\sum_Q|Q|\psi(y_{I_Q})\le2\int\psi$. Since $|I_Q|=2|Q|$, the far intervals add at most $8\int_0^1\psi$ to the price.
    * *The integral.* As $|g'|=2f|f'|$, the pole pieces have $\int\psi\le2M_n$. On the other pieces $\int|g'|^{2/3}$ is finite by Hölder's inequality, which gives $Cn^{-2/3}$.

On some interval $f$ and $|f'|$ lie between positive constants. So $M_n\ge cn^{-2/3}$ for large $n$, and Theorem 9 gives the first claim of part 3.

*Part 3, the bound for $F_n$* ([checked](../reviews/roughness.md#part-3-and-the-classes-with-a-floor) by a second AI agent). In Lean the bound comes from a tree with the older price. Here is a direct argument. Let $x$ be the distance from a pole on one side, and $\beta$ the limit of $\frac{x|f'|}f$ there, as [before Theorem 6](#4-the-rate-for-every-tame-density). We have $\beta\le\frac12$, since $f\in L^2$. Near the pole $f$ falls. Let $\int_0^hf=\tau$. For large $n$
$$F_n\le C\tau+\sum_{\text{sides}}\int_0^hf^2,\tag{10}$$
since $f$ is bounded away from the poles, and a set next to a pole with mass at most $\tau$ holds most if it has the highest values of $f$.

* *If $\beta=0$,* then $f\le Cx^{-1/8}$. Also $h\le\tau$, since $f\ge1$ near the pole. So $\int_0^hf^2\le C\tau^{3/4}$, which is $O(n^{-2/3})$.
* *If $\beta>0$,* let $x\le h$. Then $xf(x)\le\int_0^xf\le\tau$, and $|f'|\ge\frac{\beta f}{2x}\ge\frac{\beta f^2}{2\tau}$. So $\tau^{2/3}(f|f'|)^{2/3}\ge(\frac\beta2)^{2/3}f^2$, and with $\tau=\frac{\log n}n$
$$f^2\le C\min\bigl\{f^2,\tau^{2/3}(f|f'|)^{2/3}\bigr\}\le C(\log n)^{2/3}\min\bigl\{f^2,n^{-2/3}(f|f'|)^{2/3}\bigr\}.$$
So $\int_0^hf^2\le C(\log n)^{2/3}M_n$.

*Part 4* ([checked](../reviews/roughness.md#a-constant-price-and-a-floor) by a second AI agent; the Lean proof bounds $\int f^2$ above a height instead). If $f$ is piecewise constant, then in the proof of part 3 no far interval is cut, and $f$ is bounded. So everything is $O(F_n+\frac1n)=O(\frac{\log n}n)$. Otherwise $f\in L^2$ by [Theorem 4](#3-densities-given-by-a-formula), and $M_n\le Jn^{-2/3}$. It remains to show $F_n=O(n^{-2/3})$. By (10) we can look at one side of a pole, and by the case $\beta=0$ above we may take $\beta>0$. Let $\psi(x)=x^{1/3}f(x)^{4/3}$.

* *$\psi(x)\log\frac1x$ is bounded.* $(f|f'|)^{2/3}$ is between constants times $\frac{\psi(x)}x$, so $\int_0\frac{\psi(x)}xdx<\infty$. Since $\psi$ is monotone near $0$, it goes to $0$ and grows with $x$. So $\frac12\psi(x)\log\frac1x\le\int_x^{\sqrt x}\frac{\psi(u)}udu$, which is bounded.
* *The floor.* $J<\infty$ gives $\beta\le\frac14$, so $\int_0^hf^2\le3hf(h)^2$ for small $h$. Also $hf(h)\le\tau$ and $h\le\tau$. So
$$\int_0^hf^2\le3(hf(h))^{2/3}\psi(h)\le C\Bigl(\frac{\log n}n\Bigr)^{2/3}\frac1{\log n}.$$

*Part 5, and the upper bound of Theorem 8.* This is the Lean proof, up to powers of $\log n$. Write $a\lesssim b$ if $a\le C(\log n)^Ab$, with $C,A$ that depend only on $\alpha,p,L,\lambda,K$. Let $B_j=C2^{-j\delta}$ be the bound for the coefficients in [section 5](#5-the-worst-case-over-a-class). First build a tree $T_0$ without the floor.

* *Coarse levels,* $2^j\le n^{1/(2\alpha+1)}$. Take all intervals. A level costs $\sum_Iw_I=\frac{2^j}n$, and all of them $O(n^{-2\alpha/(2\alpha+1)})$.
* *Middle levels,* the others with $2^{j(1-b)}\le n$. Take the $N_j=\lceil(n2^{-j(1-b)})^{1/(2\alpha+b)}\rceil\le2^j$ intervals with the largest $|b_I|$. Let $T_0$ be all these intervals and their ancestors.
    * *Bias.* Each interval that was not taken has $|b_I|^p\le B_j^p/N_j$. As $p\le2$, they have together $\sum b_I^2\le B_j^2N_j^{1-2/p}$.
    * *Price.* $N_j$ decreases in $j$ and there are $O(\log n)$ levels. So $T_0$ has $M_j\lesssim N_j$ intervals of level $j$. By Hölder's inequality and the bound for the masses they have together at most the mass $M_j^{1-b}Cj2^{-j(1-b)}$. So the price is $\lesssim n^{-1}2^{jb}N_j^{1-b}$.
    * *Sum.* $N_j$ makes both equal, up to a constant, since $\frac2p-b=2\alpha+b$. Both are $\lesssim n^{-(1-a)}2^{je}$ with $a=\frac{1-b}{2\alpha+b}$ and $e=\frac{2b(\alpha+1)-1}{2\alpha+b}$. This is geometric in $j$, or constant if $e=0$. At the lower end it is $n^{-2\alpha/(2\alpha+1)}$, and at the upper end $n^{-(1-2b)/(1-b)}$.
* *Fine levels,* $2^{j(1-b)}>n$. They have no interval in $T_0$, and at most the bias $\sum_jB_j^2$, since $p\le2$. This is $O(n^{-(1-2b)/(1-b)})$.
* *The floor.* Drop all intervals with $P(I)<\mu$ from $T_0$. What is left is a tree $T$, and its price is no larger. Its bias grows by the $b_I^2$ of the dropped intervals. These have $|b_I|\le2^{j/2}P(I)\le2^{j/2}\mu$. So on one level their sum is at most each of
$$(2^j\mu)^2,\qquad(2^{j/2}\mu)^{2-p}B_j^p,\qquad B_j^2.$$
Use the first for $2^j\le\mu^{-1/(1+\alpha)}$, the third for $2^j\ge\mu^{-1/(1-b)}$, and the second between. The second is monotone in $j$. At the two ends it is, up to a constant, $\mu^{2\alpha/(1+\alpha)}$ and $\mu^{(1-2b)/(1-b)}$. Since $\frac{2\alpha}{1+\alpha}\ge\frac{2\alpha}{2\alpha+1}$, each level adds at most $C\mu^r\lesssim n^{-r}$, and there are at most $5\log n$ levels.

The intervals of $T$ have $|I|\ge n^{-2}$, since $\frac1{1-b}<2$. Also $r<1$, and $\int f^2$ is bounded on the class. Now use Theorem 9. $\square$

#### A floor by the crowd

The floor $N_I\ge K\log n$ guards against the many intervals of one length. But next to a pole few intervals have as many observations as $I$. So let $Z_I$ count the dyadic intervals of the same length with at least $\frac14N_I$ observations, and use the floor
$$N_I\ge K(1+\log Z_I).$$
The gain and the price stay, with a $\lambda$ that is large for the given $K\ge100$.

**Theorem 11** (**Paper**, [proof](../explore/crowd-floor.md), [checked](../reviews/roughness.md#the-crowd-floor) by a second AI agent). *Let $f\in L^2$ be a density given by a formula with powers, with the largest pole order $\beta>\frac14$. Let every pole of this order have it on both sides, or be at a rational place. Then this rule has $\mathbb EL\le Cn^{-(1-2\beta)/(1-\beta)}$, the order of the best bins.* The note has the exact class. $C$ depends on $f$.

* *Idea.* Intervals that hold too many observations by chance are a problem only if there are many candidates, and then $Z_I$ is large. Their cost is summed over one level at a time, and it is largest at the width $h=n^{-1/(1-\beta)}$ of the bin at the pole. In the widths $h(1+\frac xh)^{3/4}$ at distance $x$, the expected count grows like a power of $\frac xh$, and $\log Z_I$ only like $\log\frac xh$. So the floor never stops a cut that matters.
* *The place.* A pole that is steep on one side only, and just left or right of a coarse dyadic point, can hide in intervals that hold few observations. We do not know if the rate fails then.
* *Simulation* (**Simulation**, [code](../sim/crowd_floor/crowd_floor.py), [output](../sim/crowd_floor/output.txt)). With $\lambda=K=6$ and a pole at $0$, the mean of $n^{(1-2\beta)/(1-\beta)}L$ at $n=10^3,\dots,10^6$ is $4.10$, $4.15$, $4.12$ and $4.13$ for $\beta=0.45$, and $3.23$, $3.32$, $3.38$ and $3.35$ for $\beta=0.4$. With the floor $K\log n$ it grows from $4.19$ to $4.57$ and from $3.28$ to $3.77$. For $\beta=0.35$ both still grow, the crowd more slowly. The theorem does not cover these small constants.

#### Simulation

The rule was run with $\lambda=6$, $K=2$ and 5 to 60 samples (**Simulation**, [code](../sim/constant_price/constant_price.py), [output](../sim/constant_price/output.txt)). For $f=\frac12+x$ the numbers $n^{2/3}L$ are $1.42$, $1.40$, $1.33$ and $1.33$ at $n=10^3,\dots,10^6$. So no logarithm is seen. For $(1-\beta)x^{-\beta}$ with $\beta=0.2$ and $0.3$ they still grow, up to $3.9$ and $19.5$. The proof needs a far larger $\lambda$ and $K$.

#### An older price

An older version of the rule has no floor, and the price $\lambda\frac{N_I\log n+\log^2n}{n^2|I|}$ with $\lambda\ge6\cdot10^4$. The logarithm guards against all intervals one by one. Lean has these theorems for it:

* [`pruned_tree`](../lean/Survey/PrunedTree.lean) (**Lean**): an inequality like Theorem 9, over all trees with $|I|\ge n^{-2}$.
* [`rough_rate`](../lean/Survey/RoughRate.lean) (**Lean**): the rate of part 1 for $p>\frac23$, and one more factor $\log n$ for $p=\frac23$.
* [`tame_tree`](../lean/Survey/TameTree.lean) (**Lean**): at most $C(\log n)^{2/3}$ times the loss of the best bins for the densities of part 3.
* [`simple_rule`](../lean/Survey/SimpleRule.lean) (**Lean**): one such rule for $\mathcal F$, the classes of Theorem 8, the poles and tame densities.
* [`every_density`](../lean/Survey/TameTree.lean) (**Lean**): two bounds for every $f\in L^2$. If $f=f_1+f_2$ with $f_1,f_2\ge0$ and $\int f_1^4<\infty$, the loss is at most
$$C\Bigl(1+\int f^2\Bigr)\log n\Bigl(\bigl(\tfrac{\log n}n\bigr)^{2/3}V_{2/3}(f_1^2)+\int f_2^2+\frac1n\Bigr).$$
Against any fixed bins $Q$ it is at most $C(1+\int f^2)\log n$ times the sum of their bias and $\frac{\log n}n\sum_Q\bar f_Q$.

The two bounds of `every_density` are not in Lean for the pruned tree. The other rates are no better than those of Theorem 10.

In a **Simulation** with $\lambda=0.3$ and 12 to 40 samples, whose code was not kept, the exponent between $n=10^5$ and $10^6$ was $0.55$ for $\beta=0.3$ and $0.29$ for $\beta=0.4$, against $0.571$ and $0.333$ for $M_n$.

### 7. Is this the largest class?

**Paper**, [checked](../reviews/spaces-and-rates.md#the-largest-class).

* **For the best bins it is not.** What counts is the number $N(\lambda)$ of disjoint intervals with $b_I^2\ge\lambda$, not the sum. For $f$ between two positive bounds, the best bins before the data have loss $O(n^{-2/3})$ if and only if $N(\lambda)=O(\lambda^{-1/3})$. Without noise this condition is [known](../explore/which-densities.md#not-the-largest-class), from DeVore and Yu (1991), and there is one for [trees](#dyadic-trees). If $f$ also has a slope almost everywhere and $J<\infty$, there is [a similar exact condition for the limit before the data](../explore/which-densities.md#not-the-largest-class).
* **For rules there is no largest class.** Every rule can be changed so that it has the limit for one more density ([proof](../explore/which-densities.md#for-rules-there-is-no-largest-class)). So for rules we ask for a natural class, and $\mathcal F$ is one: within the scale $V_p(f^2)<\infty$ no smaller $p$ will do.

## Why $p=\frac23$?

These are the ideas, not proofs.

**Counting.** Let $f$ be of order $1$. Cut until each bin has squared bias $\frac1n$. Each bin then costs about $\frac1n$, so the loss is the number of bins over $n$. A bin with $b_I^2=\frac1n$ adds $b_I^{2/3}=n^{-1/3}$ to the sum for $p=\frac23$. So there are at most $V_{2/3}n^{1/3}$ bins, and the loss is at most of order $V_{2/3}n^{-2/3}$.

**Hiding.** A rule must also find the rough places. At $p=\frac23$ there is room for $(n/\log n)^{1/3}$ thin spikes far apart. They are so small that the sample does not show where they are. For $p>\frac23$ there is room for fewer spikes, and for $p<\frac23$ it is worse to put them side by side, where a rule need not search for them.

**A classical number.** $\frac23$ is the critical Sobolev exponent $\frac1p=1+\frac12$, for one derivative and squared error. Precisely: the functions with $V_p\le1$ and mean $0$ form a compact set in $L^2$ for $p>\frac23$, and for no other $p$ ([proof](../explore/which-densities.md#what-the-spaces-are-like)).

## How slow is it near the border?

Very slow. The theorem says nothing useful about sample sizes of interest at a strong pole. For $f\propto|x-\frac13|^{-\beta}$ a heuristic says that $n^{2/3}$ times the error of the first estimate of the rule falls only like $n^{-(1-4\beta)/(3(1-\beta))}$. For $\beta=0.2$ this is $n^{-1/12}$. In an ideal version of the rule no fall is visible up to $n=10^{10}$ (**Simulation**, [numbers](../explore/square.md#4-a-rule)).

## Open

1. A rule with the constant $CJ$ for the tame densities with $J<\infty$ outside of $\mathcal F$, such as $x^{-1/4}/\log\frac1x$. The pruned tree has the rate ([Theorem 10](#the-rates)).
2. The pruned tree has the rate $M_n$ up to $(\log n)^{2/3}$ for every tame density in $L^2$ that is not piecewise constant ([Theorem 10](#the-rates)). For powers $x^{-\beta}$ a logarithm is left only if $\beta>\frac14$, and [another floor](#a-floor-by-the-crowd) removes it, if the place of the pole is not special. Does that floor have the rate $M_n$ for all these densities? Is the condition on the place needed? Can a rule have the constant $\kappa$? Far from the pole the sample shows $a$ and $\beta$. But it shows the place of an interior pole only to within the width of the bins that matter. So the constant may be out of reach there.
3. One formula for the rate at poles and at waves.
4. The exact class for the best bins after the data, and for unbounded densities.
5. Densities on the whole line with poles. For [bounded variation](attainment.md#5-tails-and-jumps) the limit holds there without a condition on the tails.

## Earlier work

The papers on the class and on the number $\frac23$ are in [which-densities](../explore/which-densities.md). Here are those on unbounded densities and the $L^2$ loss.

* **The rate of Theorem 8 is in [Sart (2021)](https://doi.org/10.1214/21-EJS1856)**, *Minimax bounds for Besov classes in density estimation*, read on pp. 3185–3196. We give his results for squared error.
  * *The rate.* Take the densities on $[0,1]$ in a Besov ball of smoothness $\alpha$ in $L^p$, $0<p<2$ and $\frac1p-\frac12<\alpha\le\frac1p$. The least worst loss is $n^{-r}$ up to logarithms, with our $r$ (Theorem 1 and Proposition 2, p. 3188). The lower bound is Birgé's, adapted.
  * *One rule for all classes* (Theorem 6, p. 3195). He chooses among all dyadic partitions and fits a polynomial of degree $d$ on each bin. It works for $\alpha<d+1$. So at $d=0$ and $\alpha<1$ it is a histogram, up to a factor that is $1$ unless its norm exceeds $n$.
  * *The border of consistency.* For $\alpha\le\frac1p-\frac12$ the worst loss does not tend to zero (Proposition 2).
* **The logarithms can go.** [Sart (2026)](https://hal.science/hal-05497989), version 3 of the preprint, read on pp. 18–24, keeps wavelet coefficients with a finer price that depends on the counts. By his (41), p. 23, the rate $n^{-r}$ holds without a logarithm, except at the border between the two exponents, where he has one factor $\log n$. He calls the rates optimal off the border. The estimate is not a histogram in general. His price of a coefficient depends on how many others on its level have similar counts (section 3.3). Our [floor by the crowd](#a-floor-by-the-crowd) takes this idea over to the pruned tree.
  * *At a pole* (**Paper**, our reading of his Theorem 8, p. 21, not refereed). Let $f=(1-\beta)x^{-\beta}$ with $0<\beta<\frac12$. Its wavelet coefficients are of order $2^{-j(1/2-\beta)}(k+1)^{-1-\beta}$. So $f$ is in his weak class with $\alpha=1$, $\frac1p=1+\beta$ and $\frac1q=\beta$. His theorem then gives $n^{-2/3}$ for $\beta<\frac14$, $n^{-2/3}\log n$ for $\beta=\frac14$ and $n^{-(1-2\beta)/(1-\beta)}$ above. That is the order of $M_n$.
* **The border $\frac14$ and the exponent at a pole are in [Birgé (2014)](https://doi.org/10.1007/s00440-013-0488-x)**, for a whole class (read in the [2013 version](https://arxiv.org/abs/0808.1416), pp. 1–8 and 12–23). He considers densities with smoothness $\alpha$ in $L^p$, which may be unbounded if $\alpha<\frac1p$. For every estimate the worst loss over such a class is at least of order $n^{-4\delta/(2\delta+1)}$, with $\delta=\alpha+\frac12-\frac1p$. This is slower than the usual rate if $\frac1p>\alpha+\frac1{2(\alpha+1)}$. Put $\alpha=1$. A pole $x^{-\beta}$ is in his class if $\beta\le\frac1p-1$. (He uses Besov spaces. For $\alpha=1$ these take second differences, so they are a little larger than the class of Theorem 8.) At equality the condition is $\beta>\frac14$, and the bound is $n^{-(1-2\beta)/(1-\beta)}$, as in our table. He writes that his upper bound does not match, and that he has "no idea about the true minimax rate". Sart found it. This is about $p\le2$ and $\alpha<\frac1p$. [Theorem 8](#5-the-worst-case-over-a-class) gives the rate up to logarithms for $\alpha<1$, and for $\alpha=1$ with first differences. It says nothing about $\alpha>1$, where Sart has the rate. He also shows (pp. 3–4) why irregular bins and the $L^2$ loss go badly together at high peaks.
* **Poles are an example in [Reynaud-Bouret and Rivoirard (2010)](https://doi.org/10.1214/08-EJS319)**, Proposition 2.1, for Poisson processes. They show that Haar thresholding has the loss $(\frac{\log n}n)^{(1-2\beta)/3}$ at $x^{-\beta}$. This is only an upper bound. Their Theorem 2.3 describes all $f\in L^1\cap L^2$ with a given rate, and a closer look at the sum in it gives the rates of section 6.
* **[Reynaud-Bouret, Rivoirard and Tuleau-Malot (2011)](https://doi.org/10.1016/j.jspi.2010.05.017)**, read on pp. 1–10 and 16–26 of the preprint, has the same for densities. Their Theorem 1 is an inequality like our Theorem 9 for thresholded Haar coefficients. That estimate need not be a histogram, since its heights need not be counts over lengths. Their rates for $p\le2$ assume that $f$ is bounded, and they cite Birgé for why some condition is needed.
* **[Juditsky and Lambert-Lacroix (2004)](https://doi.org/10.3150/bj/1082380217)**, read on pp. 1–9, treat the whole line. Their densities have a bounded slope of some order, so they have no poles. The tails change the rate there, since it is the worst case over a class.
* **[Efromovich (2008)](https://doi.org/10.1214/009053607000000965)**, read on pp. 1127–1140, has the rate $n^{-2\alpha/(2\alpha+1)}$ with its sharp constant for Sobolev classes in $L^2$, for every $\alpha>0$. So unbounded densities are allowed. In this scale a pole costs as much as with equal bins.
* **[Goldenshluger and Lepski (2014)](https://doi.org/10.1007/s00440-013-0512-1)**, read on pp. 479–494, have the rates for smoothness classes in $\mathbb R^d$ and every $L^p$ loss, $1<p<\infty$. They assume $\lVert f\rVert_\infty\le M$ (p. 489). Lepski and Willer ([2017](https://arxiv.org/abs/1704.04420), p. 13) call unbounded densities that are observed directly an open problem. For one dimension and these classes Sart has since solved it.
* **[Uppal, Singh and Póczos (2019)](https://arxiv.org/abs/1902.03511)** treat Besov classes and many losses, but their theorems assume $\alpha\ge\frac1p$. Only the statements were searched.

So the rate over a class is known. We have not found the limit $CJ$ on $\mathcal F$, a rule that has it, for each rule a density at $p=\frac23$ on which it fails, the integral $M_n$, the limits with $\kappa$, or a statement about the best bins for a single density with a pole.

**How we searched** (1 January 2027, by an AI agent). It read the titles of most of the 705 papers that cite nine of the closest ones, in OpenAlex and Semantic Scholar, and the lists for twelve more. For the largest lists it only used a filter of key words. There were also some 65 free searches. Papers that cite Brudnyi's originals of 1971 and 1974 were not searched.

### Dyadic trees

The rule of section 6 is close to old ones.

* **[Engel (1997)](https://doi.org/10.1007/BF02717165)**, *The multiresolution histogram*, read on pp. 41–51, is the closest in form. He shows that a set of empirical Haar terms is a histogram exactly if it is a tree (p. 48). He keeps a cut if it, or a cut below it, has $(N_I^+-N_I^-)^2>2N_I$ (p. 49). So his price also depends on the count and has no logarithm, but he does not choose the best total. There are no rates in these pages. At the finest level he recommends, the rule is [not consistent](../notes/split-literature-trees.md#f-what-the-methods-do) by our reading.
* **[Donoho (1997)](https://doi.org/10.1214/aos/1069362377)**, *CART and best-ortho-basis*, has dyadic CART: the best total over all dyadic trees, found from the bottom up. It is for regression on a grid in the plane with Gaussian noise, and the price is the same for every bin. His Theorem 7.2 comes within a factor of order $\log N$ of an ideal risk.
* **[Sart (2021)](https://doi.org/10.1214/21-EJS1856)** is the closest of all. At degree $0$ and squared error his price for a partition (pp. 3191–3192) is
  $$\sum_I\Bigl(\kappa_1\frac{\ell_I}{n}\cdot\frac{N_I}{n|I|}+\kappa_2\frac{\ell_I^2}{n^2|I|}\Bigr),\qquad\ell_I=2p\log n+\log_2\frac1{|I|},\quad p=2.$$
  Up to constants that is our [older price](#an-older-price), summed over the bins and not over the cuts. Our present price has no logarithm, and a floor on the counts instead. The partitions are the same too. He does not maximise gain minus price, but compares each partition with its refinements. His Theorem 4 (p. 3193) is an inequality like our Theorem 9, for every $f\in L^2$, bounded or not. His noise term uses norms of $f$, ours the mass of each bin. He does not treat $V_p$ or single densities.
* **[Akakpo (2012)](https://doi.org/10.3103/S1066530712010012)**, read in [arXiv:1102.3108](https://arxiv.org/abs/1102.3108) on pp. 9 and 14–18, takes the best total over dyadic partitions, for bounded densities. Part of her price follows the count. For $0<p<\infty$ her Theorem 4 (p. 18) has the minimax rate without a logarithm, for histograms with $\alpha<1$. She limits the finest level to bins of length about $\frac{\log n}n$. This is close to our floor, which is on the counts and not on the lengths. Her Theorem 3 and Proposition 5 (pp. 16–17) also give the first row of our [table](#2-the-usual-classes-are-steps-on-one-scale) for one dyadic histogram, if one counts the cuts as we do ([check](../reviews/novelty-sample-tree.md#b-closest-results)).
* **[Baraud and Birgé (2009)](https://doi.org/10.1007/s00440-007-0126-6)**, read in [arXiv:math/0608663](https://arxiv.org/abs/math/0608663) on pp. 13–14, have dyadic histograms for the Hellinger loss. If $\sqrt f$ has variation at most $R\ge n^{-1/2}$, the mean loss is at most $C(R/n)^{2/3}$ (Proposition 2, p. 14). There is no logarithm, and $f$ may be unbounded.
* **[Li, Guo and Munk (2019)](https://doi.org/10.1214/19-EJS1608)**, read in [arXiv:1708.03942](https://arxiv.org/abs/1708.03942) on pp. 11–13, have step functions in regression. Theorem 2 (p. 12) gives the rate $(\log n/n)^{2/3}$ uniformly over bounded $f$ whose best error with $k$ steps is at most $\frac Lk$. By Burchard and Hale this holds if $V_{2/3}(f)$ is bounded (our step). So for bounded $f$ and in regression part 1 of Theorem 10 is known.
* **[Klemelä (2009)](https://www3.stat.sinica.edu.tw/sstest/oldpdf/A19n18.pdf)**, read on pp. 161 and 167–171, is a simpler case: dyadic histograms, the best total, $L^2$ loss. The price is $CB_\infty\frac{\log n}n$ for every bin, where $f\le B_\infty$. His Theorem 1 has the rate $\bigl(\frac{\log n}n\bigr)^{2\alpha/(2\alpha+1)}$ in one dimension, for bounded densities with smoothness $\alpha\le1$ in $L^p$, $p\ge1$. The price uses $B_\infty$, and the finest level uses $\alpha$. With a price that follows the count, as in Sart's rule and ours, neither is needed, and $f$ may be unbounded.
* **[Kolaczyk and Nowak (2004)](https://arxiv.org/abs/math/0406424)** and **[Willett and Nowak (2007)](https://doi.org/10.1109/TIT.2007.903139)** prune dyadic trees by penalized likelihood, with Hellinger loss. The second (read on pp. 4–5 of the author version) fits polynomials, and its Theorem 1 is for Besov classes with $\frac1p=\alpha+\frac12$. So $\alpha=1$ gives our exponent $p=\frac23$, with the rate $\bigl(\frac{\log^2n}n\bigr)^{2/3}$. It assumes that $f$ lies between two positive constants.
* **[Autin, Freyermuth and von Sachs (2011)](https://doi.org/10.1214/11-EJS628)** have the closest result to an exact class for trees, in Gaussian white noise. Their rules prune a tree of wavelet coefficients from the bottom up, and one of them is like CART. Theorem 5.1 (p. 10) describes exactly the functions for which such a rule has a given rate, with its logarithm. The condition is on the coefficients that pruning drops. Read on pp. 1–11 of the author version.
* **[Cohen, Daubechies, Guleryuz and Orchard (2002)](https://doi.org/10.1109/TIT.2002.1013132)** have the border $\frac23$ for trees without noise. Two simple rules reach the squared error $O(k^{-2})$ with $k$ coefficients on a tree, if $f$ has smoothness $1$ in $L^q$ with $q>\frac23$ (Proposition 8, p. 1913, with $r=1$). Their proof also works for Haar terms if $V_p(f)<\infty$ for some $\frac23<p\le2$ (our step). Only pp. 1897 and 1912–1915 were read. [Birgé and Massart (2000)](https://doi.org/10.1007/s003659910001), Theorem 2 and Proposition 3, pp. 11 and 20, give the same border for another choice of the terms, by our reading.
* **[Baraniuk, DeVore, Kyriazis and Yu (2002)](https://doi.org/10.1023/A:1014554317692)** have the exact class for trees of wavelet coefficients without noise. The best tree with $k$ cuts has squared error $O(k^{-2})$ if and only if at most $C\lambda^{-1/3}$ cuts are worth a price $\lambda$ (Theorem 2.3, p. 363, in our words). A cut is worth the price if it, and each cut above it, starts a subtree whose mean gain per cut is above $\lambda$. There are no explicit constants.
* **[Donoho and Johnstone (1995)](https://doi.org/10.1080/01621459.1995.10476626)** have a step function with no logarithm in regression. They shrink Haar coefficients, with a threshold for each level chosen from the data. Over functions of variation at most $C$ it has the minimax rate, which is $n^{-2/3}$, without knowing $C$ (Theorem 2, p. 1210). The heights are not means over the bins. Only pp. 1209–1210 were read.
* **[Cohen, Dahmen, Daubechies and DeVore (2001)](https://doi.org/10.1006/acha.2001.0336)** show that approximation by trees of wavelets costs little in the rate against free choice of terms. This is for Besov balls above the critical line (Theorem 4.1 and Corollary 4.2, pp. 207–209).

So the rule is a variant of known ones, above all of Sart's. We have not found the other parts of Theorem 10 for unbounded densities: the rate for $V_p(f^2)<\infty$, and the comparison with the best bins at each tame density.
