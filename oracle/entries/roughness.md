# How rough may the density be?

*Written by an AI agent. No human has read this. A limited [literature check](#earlier-work) was done on 1 January 2027. The exponent of Theorem 8 is known, and so is a rule like that of section 6 ([Sart (2021)](https://doi.org/10.1214/21-EJS1856)). "Not found" below does not mean new. The papers on the class itself are in [which-densities](../explore/which-densities.md#earlier-work).*

## The answer

The best histogram has the loss $CJn^{-2/3}$, with $J=\int_0^1(f|f'|)^{2/3}$. This was first proved for smooth $f$. How rough may $f$ be? There are two answers.

* **For tame densities:** these are the ones given by the usual formulas ([definition](#setting)). For the best bins the limit holds *always*. If $J=\infty$, the loss is larger, and [one integral](#4-the-rate-for-every-tame-density) gives its order. There is nothing else to check.
* **For all densities:** the limit holds on the class $\mathcal F$. It asks that $f^2$ has a finite roughness of some order $p>\frac23$. One rule, computed from the sample alone, has the limit for all of $\mathcal F$. The number $\frac23$ cannot be lowered for rules.

One simple rule, a [pruned dyadic tree](#6-a-histogram-from-the-sample-with-these-rates), has the loss $O\bigl((\frac{\log n}n)^{2/3}\bigr)$ for every $f\in\mathcal F$, and uniformly if $V_p(f^2)$ is bounded for one $p>\frac23$. It does not have the constant. With [a constant price and a floor on the counts](#without-logarithms-a-constant-price-and-a-floor) it has $O(n^{-2/3})$ for every tame density with $J<\infty$.

For every tame density in $L^2$ that is not piecewise constant [the same rule](#every-density-and-the-rate-for-tame-ones) still has the rate of the best bins, up to logarithms, also if $J=\infty$. At a pole $x^{-\beta}$ with $\frac14\le\beta<\frac12$ equal bins have [half the exponent](#4-the-rate-for-every-tame-density).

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

**For $p=\frac23$** (**Paper**, [checked](../reviews/rule-for-rough-densities.md)). There is a condition (A) with $p=\frac23$ for which the best bins still have the limit. But for every rule there is a bounded density with (A) and $J=0$ for which $n^{2/3}$ times the loss is unbounded ([Theorem 3](../explore/rule-for-rough-densities.md#5-no-rule-at-the-border)).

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

**What each class is good for.** The constant $CJ$ does not care about $p$. What changes is how badly simpler bins do. The table has the minimax rates over densities with $f\le M$ and $V_p(f)\le v$ (**Paper**, [checked](../reviews/spaces-and-rates.md); [proofs](../explore/which-densities.md#minimax-rates)).

| | $H^1$, $p=2$ | Bounded variation, $p=1$ | $\frac23<p<1$ | $p=\frac23$ |
|:--|:--|:--|:--|:--|
| Any estimator | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ | $(\log n/n)^{2/3}$ |
| Best bins after or before the data | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ | $n^{-2/3}$ |
| Equal bins, one width for the class | $n^{-2/3}$ | $n^{-1/2}$ | $n^{-p/(p+1)}$ | $n^{-2/5}$ |

So $H^1$ is the class of *equal* bins, where the constant depends on $R=\int f'^2$ ([regular histograms](regular.md)). $\mathcal F$ is the class of *free* bins, where it depends on $J$. One jump costs free bins nothing in the limit, and it costs equal bins the rate.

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

**From the sample alone** a histogram can have this rate up to powers of $\log n$, for every $f$ as in Theorem 5 that is in $L^2$ ([Theorem 12](#every-density-and-the-rate-for-tame-ones)).

### 5. The worst case over a class

Sections 1 to 4 fix one $f$. For a whole class with poles, the exponent is known too, up to logarithms: see [Sart (2021)](https://doi.org/10.1214/21-EJS1856), Theorem 1 and Proposition 2, for classes that contain ours.

**Theorem 8** (**Lean**: the lower bound is [`class_bound`](../lean/Survey/ClassBound.lean), the upper bound [`pruned_rate`](../lean/Survey/ClassRate.lean)). *Let $0<\alpha\le1$, $0<p\le2$ and $0<b=\frac1p-\alpha<\frac12$. Let $\mathcal D$ be the densities $f$ on $[0,1]$ with $\bigl(\int_0^{1-h}|f(x+h)-f(x)|^pdx\bigr)^{1/p}\le Lh^\alpha$ for $0<h<1$, and let*
$$r=\min\Bigl\{\frac{2\alpha}{2\alpha+1},\ \frac{1-2b}{1-b}\Bigr\}.$$
*There are $c,C,A>0$, which depend only on $\alpha,p,L$, such that, for large $n$, every estimate has mean loss at least $cn^{-r}$ for some $f\in\mathcal D$, and the pruned tree of [section 6](#6-a-histogram-from-the-sample-with-these-rates), which is a histogram, with a fixed $\lambda\ge6\cdot10^4$ has at most $C(\log n)^An^{-r}$ for all $f\in\mathcal D$.* Here $C$ depends on $\lambda$ too. How large $n$ must be depends on the same numbers. One pruned tree serves all $\alpha,p,L$, all of $\mathcal F$ and the poles ([`simple_rule`](../lean/Survey/SimpleRule.lean)). In Lean $f\in L^2$ is part of the definition of $\mathcal D$. By the first fact below it holds anyway (**Paper**).

* The second exponent is the smaller one if $b>\frac1{2(\alpha+1)}$. For $\alpha=1$ this is $b>\frac14$.
* The density $(1-\beta)x^{-\beta}$ is in such a class, for large $L$, with $b=\beta$ if $\alpha<1$ (**Lean**, [`pole_in_class`](../lean/Survey/ClassBound.lean)), and with every $b>\beta$ if $\alpha=1$. It just fails for $\alpha=1$ and $b=\beta$: there the norm at step $h$ is of order $h(\log\frac1h)^{1/p}$. Let $\beta>\frac14$ and $b=\beta$, and take $\alpha<1$ with $\beta>\frac1{2(\alpha+1)}$. Then $r$ is the exponent of the best bins at this one pole. So for them, in exponent, the pole is as bad as anything in its class.
* The lower bound with the second exponent is Birgé's (see [Earlier work](#earlier-work)). He left the rate open. [Sart (2021)](https://doi.org/10.1214/21-EJS1856) found it up to logarithms, and for $\alpha<1$ also with a dyadic histogram. What is ours is the plain rule of section 6, a histogram at $\alpha=1$, and the proof in Lean. The upper bound also holds for thresholded Haar coefficients, which need not give a histogram. It was [checked](../reviews/roughness.md#the-worst-case-over-a-class) in that form as well.
* For $\beta\ge\frac14$ the best equal bins at a pole have only half the exponent ([Theorem 7](#4-the-rate-for-every-tame-density)). Efromovich's rate for Sobolev classes in $L^2$ comes to the same half: $x^{-\beta}$ is in such a class for every smoothness $\alpha<\frac12-\beta$, but not for $\alpha=\frac12-\beta$, where $\frac{2\alpha}{2\alpha+1}=\frac{1-2\beta}{2(1-\beta)}$.

*Proof of the lower bound.* The first exponent is classical, from bumps of width $w$ and height $c'w^\alpha$ on a uniform density. If $c'$ is small, all these densities satisfy $|f(x+h)-f(x)|\le Lh^\alpha$. So they are in $\mathcal D$ for every $p$ and $L$. For the second, compare the uniform density with one that is $1-\frac1n$ plus a block of mass $\frac1n$, width $h$ and height $H=2^{-1/p}Lh^{-b}$. Then $h^{1-b}$ is of order $\frac1n$. At step $h'$ the density changes by $H$ on a set of length at most $2\min(h,h')$, and nowhere else. So the norm is at most $Lh^{-b}\min(h,h')^{\alpha+b}\le Lh'^\alpha$. The likelihood ratio of the samples is at least $(1-\frac1n)^n$, so no test tells the two apart. Their squared distance is $H^2h-n^{-2}$. This is of order $H^2h$, which is of order $h^{1-2b}$, that is $n^{-(1-2b)/(1-b)}$.

*Two facts for the upper bound.* Let $I$ run over the dyadic intervals of level $j$, which have the length $2^{-j}$. Let $b_I$ be the Haar coefficients of $f$, $P(I)$ the mass, $\delta=\frac12-b$ and $q=\frac1b$. Constants depend on $\alpha,p,L$.

* *Coefficients:* $\bigl(\sum_I|b_I|^p\bigr)^{1/p}\le C2^{-j\delta}$. For $p\ge1$ this is Hölder's inequality. For $p<1$ take constants $s_i$ on the dyadic intervals of level $i$ with $\lVert f-s_i\rVert_p\le C2^{-i\alpha}$. On each interval a value $f(y)$ will do: average $|f(x)-f(y)|^p$ over $x$ and $y$ in it. A step function of level $i$ has $L^1$ norm at most $2^{i(1/p-1)}$ times its $L^p$ norm, on each interval. Since $2^{i(1/p-1)}2^{-i\alpha}=2^{-i(1-b)}$, the differences $s_{i+1}-s_i$ can be summed over $i\ge j$. So $s_i$ converges in $L^1$, and the limit is $f$, since $s_i\to f$ in $L^p$. The coefficients of $s_j$ at level $j$ are $0$.
* *Masses:* $\bigl(\sum_IP(I)^q\bigr)^{1/q}\le Cj2^{-j(1-b)}$ for $j\ge1$. Go from level to level. The averages $2^jP(I)$ change by $2^{j/2}|b_I|$, and $\lVert(b_I)\rVert_q\le\lVert(b_I)\rVert_p$ since $q>2\ge p$. So $2^{-jb}$ times the $\ell_q$ norm of the averages of level $j$ grows by at most a constant at each level.

The first fact also gives $\int f^2\le1+\sum_j\lVert(b_I)\rVert_2^2\le C$ on the class, since $p\le2$. The proof ends in [section 6](#6-a-histogram-from-the-sample-with-these-rates).

### 6. A histogram from the sample with these rates

**The rule.** Cut $[0,1]$ into halves, quarters and so on. The intervals are half-open, and the last one of each level contains $1$. An interval $I$ may be cut if $|I|\ge n^{-2}$. Let it hold $N_I$ observations, $N_I^-$ and $N_I^+$ in its halves. Its gain and its price are
$$\hat b_I^2=\frac{(N_I^+-N_I^-)^2}{n^2|I|},\qquad\hat v_I=\frac{N_I\log n+\log^2n}{n^2|I|}.$$
A *tree* is a set $T$ of intervals that may be cut, such that with $I$ it has all dyadic intervals that contain $I$. Cut them all. What is left are the *leaves*. The empty set is a tree with the leaf $[0,1]$. Let $\widehat T$ be a tree with the largest $\sum_{I\in T}(\hat b_I^2-\lambda\hat v_I)$. There are finitely many trees, so one exists. If there are several, choose by the counts $N_I$ alone, for example by a fixed order of the trees. Put $\frac{N_Q}{n|Q|}$ on each leaf $Q$. This is CART with halving, pruned with a price that depends on the count. In wavelet terms it keeps a tree of Haar coefficients. Both are old ideas, and Sart has the same price in a similar rule, see [Dyadic trees](#dyadic-trees).

Let $f_T$ have the averages of $f$ on the leaves of $T$, and let
$$v_I=\frac{P(I)\log n}{n|I|}+\frac{\log^2n}{n^2|I|}.$$

**Theorem 9** (**Lean**, [`pruned_tree`](../lean/Survey/PrunedTree.lean)). *Let $\lambda\ge6\cdot10^4$. For every density $f\in L^2[0,1]$ and every $n\ge2$ the pruned tree has*
$$\mathbb EL\le100\lambda\min_T\Bigl\{\int_0^1(f-f_T)^2+\sum_{I\in T}v_I\Bigr\}+32n^{-4}\Bigl(1+\int_0^1f^2\Bigr).$$

In Lean the bins are $[a,b)$, so an observation at $1$ is in no bin. This has probability zero.

*The price is fair* (**Paper**). For every tree, $\sum_{I\in T}\frac{P(I)}{|I|}\le\sum_Q\frac{P(Q)}{|Q|}$, with the sum over the leaves. For each $I\in T$ is a union of leaves, and the intervals of $T$ that contain $Q$ have the lengths $2|Q|,4|Q|,\dots$. So the first part of the price is at most $\log n$ times $\sum_Q\frac{P(Q)}{n|Q|}$, the usual bound for the noise of the leaves, and the ancestors that a tree must have cost nothing extra.

*Proof of Theorem 9.* Let $b_I$ be the Haar coefficients of $f$. The function $1$ and the Haar functions of $T$ are an orthonormal basis of the step functions on the leaves of $T$. So $f_T$ has the coefficients $1$ and $b_I$, the histogram of $T$ has $1$ and $\hat b_I$, and its loss is
$$\sum_{I\in T}(\hat b_I-b_I)^2+\int_0^1(f-f_T)^2,\qquad\int_0^1(f-f_T)^2=\int_0^1f^2-1-\sum_{I\in T}b_I^2.\tag{5}$$
All dyadic intervals together give a basis of $L^2$, so the last integral is also $\sum_{I\notin T}b_I^2$. The proof needs only that it is at least the sum of $b_I^2$ over any finitely many $I\notin T$.

* *A good event.* By Bernstein's inequality $|N_J-nP(J)|\le6\bigl(\sqrt{nP(J)\log n}+\log n\bigr)$ fails with probability at most $2n^{-8}$ for one interval $J$. The intervals that may be cut have $2^j\le n^2$. So these and their halves are less than $4n^2$ intervals, and the bound holds for all of them with probability at least $1-8n^{-6}$. Then, with $c_0=288$ and $c_1=49$,
$$(\hat b_I-b_I)^2\le c_0v_I,\qquad c_1^{-1}v_I\le\hat v_I\le c_1v_I.$$
For put $\ell=\log n$ and $m=nP(I)$, so $v_I=\frac{m\ell+\ell^2}{n^2|I|}$. The two halves give $|\hat b_I-b_I|n|I|^{1/2}\le6(\sqrt{2m\ell}+2\ell)$, and the square of this is at most $288(m\ell+\ell^2)$. Since $6\sqrt{m\ell}$ is at most $3m+3\ell$ and at most $\frac12m+18\ell$, we get $N_I\le4m+9\ell$ and $m\le2N_I+48\ell$.
* *Comparison.* Let $T$ be any tree. Since $\widehat T$ is best, and the intervals in both trees cancel,
$$\sum_{\widehat T\setminus T}(\lambda\hat v_I-\hat b_I^2)\le\sum_{T\setminus\widehat T}(\lambda\hat v_I-\hat b_I^2).$$
On the good event $\frac12b_I^2-c_0v_I\le\hat b_I^2\le2b_I^2+2c_0v_I$. Since $\lambda\ge4c_0c_1$ this gives
$$2c_0\sum_{\widehat T\setminus T}v_I+\frac12\sum_{T\setminus\widehat T}b_I^2\le2\sum_{\widehat T\setminus T}b_I^2+(\lambda c_1+c_0)\sum_{T\setminus\widehat T}v_I.$$
Call the right side $R$. By (5) the loss of $\widehat T$ is at most
$$c_0\sum_Tv_I+c_0\sum_{\widehat T\setminus T}v_I+\sum_{T\setminus\widehat T}b_I^2+\int_0^1(f-f_T)^2.$$
The two terms in the middle are at most $2R$, and $\sum_{\widehat T\setminus T}b_I^2\le\int(f-f_T)^2$. So the loss is at most $5\int(f-f_T)^2+(2\lambda c_1+3c_0)\sum_Tv_I$. Both factors are at most $100\lambda$.
* *Otherwise* the leaves have length at least $\frac12n^{-2}$. So the histogram has $\int\widehat H^2=\sum_Q\frac{N_Q^2}{n^2|Q|}\le2n^2$, and $L\le4n^2+2\int f^2$. This has probability at most $8n^{-6}$. $\square$

**At a pole** (**Lean** with some fixed power of $\log n$, [`pruned_rate`](../lean/Survey/ClassRate.lean); the powers below are **Paper**, [checked](../reviews/roughness.md#the-histogram-from-the-sample) by a second AI agent). For $\lambda\ge6\cdot10^4$, $0<\beta<\frac12$, $f=(1-\beta)x^{-\beta}$ and large $n$, the mean loss of the pruned tree is at most a constant times
$$\Bigl(\frac{\log n}n\Bigr)^{2/3}\ \Bigl(\beta<\tfrac14\Bigr),\qquad\Bigl(\frac{\log n}n\Bigr)^{2/3}\log n\ \Bigl(\beta=\tfrac14\Bigr),\qquad\Bigl(\frac{\log n}n\Bigr)^{\frac{1-2\beta}{1-\beta}}\ \Bigl(\beta>\tfrac14\Bigr).$$
The rule does not know $\beta$. The constant depends on $\beta$ and $\lambda$.

*Proof.* Put $t^2=\frac{\log n}n$. The $k$-th interval of level $j$, $k\ge0$, has $b_I^2\le C2^{-j(1-2\beta)}(k+1)^{-2-2\beta}$, from the second difference of $x^{1-\beta}$. The first $K$ intervals have together the mass $(2^{-j}K)^{1-\beta}$. On the levels with $t^22^{j(1-\beta)}\le1$ put $y_j=(t^{-2}2^{-j(1-\beta)})^{1/(2+\beta)}$, and let $T$ have the first $K_j=\min(2^j,\lceil y_j\rceil)$ intervals. Here $y_j\ge1$. This is a tree: $y_j$ decreases in $j$, and the parent of the $k$-th interval is the $\lfloor k/2\rfloor$-th. Its intervals may be cut, since $2^j\le t^{-2/(1-\beta)}\le n^2$ for $n\ge3$.

* *One level.* The price is $t^22^j\bigl(2^{-j(1-\beta)}K_j^{1-\beta}+t^2K_j\bigr)$. Here the second term is at most twice the first. For $u=t^22^{j(1-\beta)}\le1$ gives $K_j\le2u^{-1/(2+\beta)}$, so $uK_j^\beta\le2$. The intervals outside $T$ have $\sum b_I^2\le C2^{-j(1-2\beta)}K_j^{-1-2\beta}$, or nothing if $K_j=2^j$.
* *Coarse levels,* $2^j\le t^{-2/3}$. Then $y_j\ge2^j$, and the price is at most $Ct^22^j$. Together this is $O(t^{4/3})$.
* *Middle levels,* the others with $t^22^{j(1-\beta)}\le1$. Here $y_j<2^j$, so $y_j\le K_j\le2y_j$. Both parts are at most $Ct^{2(1+2\beta)/(2+\beta)}2^{j(4\beta-1)/(2+\beta)}$. This is geometric in $j$, or constant if $\beta=\frac14$. At the lower end it is $t^{4/3}$, and at the upper end $t^{2(1-2\beta)/(1-\beta)}$.
* *Fine levels,* $2^{j(1-\beta)}>t^{-2}$. They have no interval in $T$, and $\sum b_I^2\le C2^{-j(1-2\beta)}$ sums to order $t^{2(1-2\beta)/(1-\beta)}$. $\square$

**Over a class: the upper bound of Theorem 8** (**Lean**, [`pruned_rate`](../lean/Survey/ClassRate.lean)). Let $B_j=C2^{-j\delta}$ be the bound for the coefficients. On the levels with $2^j\le t^{-2/(2\alpha+1)}$ take all intervals. On the other levels with $t^22^{j(1-b)}\le1$ take the $N_j=\lceil(t^{-2}2^{-j(1-b)})^{1/(2\alpha+b)}\rceil\le2^j$ intervals with the largest $|b_I|$. Let $T$ be these and all their ancestors.

* *Bias of a middle level.* The sum of $b_I^2$ over the intervals that were not taken is at most $B_j^2N_j^{1-2/p}$. For each of them has $|b_I|^p\le B_j^p/N_j$, and $p\le2$.
* *Price of a middle level.* $N_j$ decreases in $j$ and there are $O(\log n)$ levels. So $T$ has at most $M_j=O(\log n)N_j$ intervals of level $j$. By Hölder's inequality and the bound for the masses they have together at most the mass $M_j^{1-b}Cj2^{-j(1-b)}$. So up to powers of $\log n$ the price is at most $t^22^{jb}N_j^{1-b}+t^42^jN_j$. The second term is at most twice the first, as above.
* *Sum.* $N_j$ makes the bias and the first term equal, up to a constant, since $\frac2p-b=2\alpha+b$. Both are of order
$$t^{2(1-a)}2^{je},\qquad a=\frac{1-b}{2\alpha+b},\qquad e=\frac{2b(\alpha+1)-1}{2\alpha+b}.$$
This is geometric in $j$, or constant if $e=0$. At the lower end it is $t^{4\alpha/(2\alpha+1)}$, and at the upper end $t^{2(1-2b)/(1-b)}$. The coarse levels have together the price $O(t^{4\alpha/(2\alpha+1)})$. The fine levels, with $t^22^{j(1-b)}>1$, have at most the bias $\sum_jB_j^2$, since $p\le2$. This is of order $t^{2(1-2b)/(1-b)}$. Here $\int f^2$ is bounded on the class, and the intervals of $T$ may be cut since $\frac1{1-b}<2$. Now use Theorem 9. $\square$

**Finite roughness of order $\frac23$.** For an interval $I$ let $b_I(g)^2=\int_I(g-\bar g_I)^2$, and infinite if $g\notin L^2(I)$. Then $V_{2/3}(g)=\sup\sum_Ib_I(g)^{2/3}$ over finite families of disjoint intervals.

**Theorem 10** (**Lean**, [`rough_rate`](../lean/Survey/RoughRate.lean), with $C=5600\lambda+216$). *Let $\lambda\ge6\cdot10^4$. There is $C$, which depends only on $\lambda$, such that for every density $f$ on $[0,1]$ with $V=V_{2/3}(f^2)<\infty$ and every $n\ge2$ the pruned tree has*
$$\mathbb EL\le C(1+V)^{3/2}\log n\Bigl(\frac{\log n}n\Bigr)^{2/3}.$$

In Lean $\int f^4<\infty$ is a separate hypothesis. On paper it is part of $V<\infty$.

* *It contains both classes* (**Lean**, [`Rough.two_thirds`](../lean/Survey/RoughRate.lean), [`ConditionA.two_thirds`](../lean/Survey/RoughRate.lean), [`tame_two_thirds`](../lean/Survey/RoughRate.lean)). On $\mathcal F$ we have $V_{2/3}\le V_p^{2/(3p)}<\infty$ by Hölder's inequality. Condition [(A)](../explore/square.md#1-results) for $f^2$ asks for $V<\infty$, and also that the sums go to $0$ with the total length of the intervals. By the proof of Theorem 4 every tame density with $J<\infty$ has (A). So the theorem holds for all of these.
* *It is uniform,* since $f$ enters only through $V$. The limit $CJ$ is not uniform over such a class.
* *A logarithm is needed* (**Paper**). Fix $M>1$ and $v>0$. Over the densities with $f\le M$ and $V_{2/3}(f)\le v$ no estimator has a better order than $(\frac{\log n}n)^{2/3}$ in the worst case ([table](#2-the-usual-classes-are-steps-on-one-scale)). There $V_{2/3}(f^2)\le(2M)^{2/3}v$, since $b_I(f^2)\le2M\,b_I(f)$. So in a bound that is uniform in $V$ at most one factor $\log n$ could be saved. Another price [saves it](#without-logarithms-a-constant-price-and-a-floor). For $p>\frac23$ [this rule does too](#one-logarithm-less).
* *It does not contain Theorem 8, nor the other way round* (**Paper**). For $f=(1-\beta)x^{-\beta}$ with $\frac14\le\beta<\frac12$ we have $V=\infty$, but Theorem 8 gives a rate. All $f$ of bounded variation are in both theorems, with the exponent $\frac23$: in Theorem 8 take $\alpha=1$ and $\frac45\le p<1$. But there is a bounded density with $V<\infty$ for which no choice of $\alpha$ and $p$ in Theorem 8 gives an exponent above $1-\frac1{\sqrt5}\approx0.553$.

*Proof of the last claim* (**Paper**, [checked](../reviews/roughness.md#finite-roughness-of-order-frac23) by a second AI agent). Let $f$ be a positive constant plus spikes of height $1$: for each $k\ge k_0$, $\lceil2^k/k^2\rceil$ spikes of width $w_k=8^{-k}$, equally spaced in $[2^{-k},2^{1-k})$. For large $k_0$ the mass can be $1$, and the gaps are longer than the spikes beside them.

* A spike has two jumps, so at most two intervals of a family have one of them inside. A spike has squared norm $w_k$. So $V_{2/3}(f)\le2\sum_k\lceil2^k/k^2\rceil w_k^{1/3}<\infty$, and the same holds for $f^2$.
* At step $h=w_k$ the density changes by $1$ on all spikes of stage $k$. So $\int|f(x+h)-f(x)|^pdx\ge2^kk^{-2}w_k=h^{2/3}k^{-2}$. If $f$ is in the class of Theorem 8, then $\alpha p\le\frac23$. With $s=\frac1p$ this is $\alpha\le\frac{2s}3$, so $b\ge\frac s3$ and $r\le\min\bigl\{\frac{4s}{4s+3},\frac{3-2s}{3-s}\bigr\}$. The first term grows in $s$ and the second falls. They are equal at $s=\frac34(\sqrt5-1)$, with the value $1-\frac1{\sqrt5}$. $\square$

*Proof of Theorem 10.* Put $g=f^2$, $t^2=\frac{\log n}n$ and $\bar f_I=\frac{P(I)}{|I|}$. So $v_I=t^2\bar f_I+\frac{t^4}{|I|}$, and $b_I(f)^2$ is the whole bias of the bin $I$.

* *Two inequalities.* For $f\ge0$
$$\bar f_I\,b_I(f)\le b_I(g),\qquad b_I(f)^2\le|I|^{1/2}b_I(g).$$
Let $c\ge0$ with $c^2=\bar g_I$. Then $c\ge\bar f_I$, and $|g-c^2|=|f-c|(f+c)$ is at least $c|f-c|$ and at least $(f-c)^2$. Also $b_I(f)^2\le\int_I(f-c)^2$. The first bound gives $b_I(g)^2\ge c^2b_I(f)^2$. The second gives $b_I(f)^2\le\int_I|g-\bar g_I|\le|I|^{1/2}b_I(g)$.
* *The tree.* Go down from $[0,1]$. Cut $I$ if it may be cut and $b_I(f)^2>v_I$, and stop otherwise. The intervals that are cut are a tree $T$.
* *Price.* Let $I\in T$, so $b_I(f)^2$ is larger than both parts of $v_I$. By the first inequality $t^2\bar f_I^3\le\bar f_I^2b_I(f)^2\le b_I(g)^2$. By the second $\frac{t^4}{|I|}\le|I|^{1/2}b_I(g)$. So
$$t^2\bar f_I\le t^{4/3}b_I(g)^{2/3},\qquad\frac{t^4}{|I|}\le t^{4/3}b_I(g)^{2/3},\tag{6}$$
and $v_I\le2t^{4/3}b_I(g)^{2/3}$. The intervals of one level are disjoint, so a level costs at most $2t^{4/3}V$. There are at most $1+2\log_2n\le5\log n$ levels.
* *Bias of the leaves that may be cut.* They have $b_Q(f)^2\le v_Q$. If $Q$ is a half of $I\in T$, then $v_Q\le2v_I$. So together they have at most $4\sum_{I\in T}v_I$, or $v_{[0,1]}=t^2+t^4$ if $T$ is empty.
* *Bias of the other leaves.* They are disjoint with $|Q|<n^{-2}$. So they have at most $\sum_Qn^{-1}b_Q(g)\le n^{-1}V^{3/2}$, since $\sum x_Q\le(\sum x_Q^{2/3})^{3/2}$ for $x_Q\ge0$.

The family $\{[0,1]\}$ alone gives $b_{[0,1]}(g)\le V^{3/2}$. So $\int f^2=1+b_{[0,1]}(f)^2\le1+V^{3/2}$ by the second inequality, and $f\in L^2$. Now use Theorem 9. The price and the bias together are at most $50Vt^{4/3}\log n+2t^2+n^{-1}V^{3/2}$, and the last term of Theorem 9 is at most $32n^{-4}(2+V^{3/2})$. Since $t\le1$, $n^{-1}\le2t^{4/3}$ and $\log n\ge\log2$, all of this is at most a constant times $(1+V)^{3/2}t^{4/3}\log n$. $\square$

**Simulation.** With $\lambda=0.3$ and 12 to 40 samples, the exponent between $n=10^5$ and $10^6$ is $0.55$ for $\beta=0.3$ and $0.29$ for $\beta=0.4$. The exponents of $M_n$ are $0.571$ and $0.333$, and those of equal bins $0.286$ and $0.167$. The proof needs a far larger $\lambda$.

#### One logarithm less

**For $p>\frac23$ the factor $\log n$ in front goes away** (**Lean**, [`rough_rate`](../lean/Survey/RoughRate.lean), with $\int f^4<\infty$ as a separate hypothesis). *Let $\lambda\ge6\cdot10^4$ and $p>\frac23$. There is $C$, which depends only on $\lambda$ and $p$, such that for every density $f$ with $W=V_p(f^2)<\infty$ and every $n\ge2$ the pruned tree has*
$$\mathbb EL\le C(1+W^{1/p})\Bigl(\frac{\log n}n\Bigr)^{2/3}.$$

*Proof.* Take the same tree $T$. Only the bound for the price changes. Let $T$ be nonempty, or the price is $0$.

* *Second part of the price.* Each $I\in T$ contains a smallest interval $K$ of $T$. The intervals that contain $K$ have $\sum\frac1{|I|}\le\frac2{|K|}$, and the smallest ones are disjoint. So by (6) $\sum_{I\in T}\frac{t^4}{|I|}\le2\sum_K\frac{t^4}{|K|}\le2t^{4/3}V$.
* *First part.* As [the price is fair](#6-a-histogram-from-the-sample-with-these-rates), $\sum_{I\in T}\bar f_I\le\sum_Q\bar f_Q$ over the leaves. Each leaf $Q$ is a half of some $I\in T$, so $\bar f_Q\le2\bar f_I$. Let $s_I=b_I(g)|I|^{-3/2}$, and let $G(x)$ be the supremum of $s_I$ over all dyadic $I$ that contain $x$. By (6) $\bar f_I\le t^{-2/3}s_I^{2/3}|I|$, so $\bar f_Q|Q|^{-1}\le4t^{-2/3}G^{2/3}$ on $Q$. The leaves are disjoint, so $t^2\sum_Q\bar f_Q\le4t^{4/3}\int_0^1G^{2/3}$.
* *The integral.* The set where $G>x$ is a union of disjoint dyadic intervals with $s_I>x$. Since $\sum_Is_I^p|I|\le W$ over disjoint intervals, its length is at most $\min(1,Wx^{-p})$. So
$$\int_0^1G^{2/3}\le\int_0^\infty\tfrac23x^{-1/3}\min(1,Wx^{-p})dx=\frac{3p}{3p-2}W^{2/(3p)}.$$

So the price is at most a constant times $W^{2/(3p)}t^{4/3}$, since $V\le W^{2/(3p)}$. The rest is as before, with $V^{3/2}\le W^{1/p}$. $\square$

The constant grows like $(p-\frac23)^{-1}$. For $p=\frac23$ the integral can diverge.

#### Every density, and the rate for tame ones

If $V_{2/3}(f^2)=\infty$, split off the part of $f$ that is too rough and pay for it with its square.

**Theorem 11** (**Lean**, [`every_density`](../lean/Survey/TameTree.lean), with $(26000\lambda+72)(1+\int f^2)$ as the constant, if also $\int f_1^4<\infty$). *Let $\lambda\ge6\cdot10^4$. There is $C$, which depends only on $\lambda$, such that for every density $f\in L^2[0,1]$ and every $n\ge2$ the pruned tree has*
$$\mathbb EL\le C\Bigl(1+\int_0^1f^2\Bigr)\log n\ \Bigl(\inf_{0\le f_1\le f}\Bigl\{\Bigl(\frac{\log n}n\Bigr)^{2/3}V_{2/3}(f_1^2)+\int_0^1(f-f_1)^2\Bigr\}+\frac1n\Bigr).$$

The infimum is over measurable $f_1$. It is finite, since $f_1=0$ has $V_{2/3}=0$. The rule does not know the best $f_1$. With $f_1=f$ this is Theorem 10 with $(1+V)^{5/2}$ in place of $(1+V)^{3/2}$, since $\int f^2\le1+V^{3/2}$.

*Proof.* Fix $f_1$ with $V_1=V_{2/3}(f_1^2)<\infty$. Put $f_2=f-f_1$, $D=\int f_2^2$, $t^2=\frac{\log n}n$, and for the averages $\bar f_{1,I}$ and $\bar f_{2,I}$ on $I$
$$u_I=t^2\bar f_{1,I}+\frac{t^4}{|I|}.$$

* *The tree.* Go down from $[0,1]$. Cut $I$ if it may be cut and $b_I(f_1)^2>u_I$. This gives a tree $T$. The bound (6) and the two inequalities before it use only that the function is not negative, not that its integral is $1$. So $u_I\le2t^{4/3}b_I(f_1^2)^{2/3}$ for $I\in T$, and $\sum_{I\in T}u_I\le10\,t^{4/3}V_1\log n$, since there are at most $5\log n$ levels.
* *Price.* By the Cauchy-Schwarz inequality
$$t^2\bar f_{2,I}\le\frac{t^2}{|I|^{1/2}}\Bigl(\int_If_2^2\Bigr)^{1/2}\le\frac{t^4}{|I|}+\int_If_2^2.$$
So $v_I\le2u_I+\int_If_2^2$. The intervals of one level are disjoint, so $\sum_{I\in T}v_I\le2\sum_{I\in T}u_I+5D\log n$.
* *Bias.* On a leaf $b_Q(f)^2\le2b_Q(f_1)^2+2\int_Qf_2^2$. The second terms have the sum $2D$. For the first, as in the proof of Theorem 10:
    * Leaves that may be cut have $b_Q(f_1)^2\le u_Q$. Together this is at most $4\sum_{I\in T}u_I$, or at most $t^2+t^4$ if $T$ is empty.
    * The other leaves have $|Q|<n^{-2}$. Their sum $S$ is at most $n^{-1}V_1^{3/2}$, and also at most $\int f_1^2\le\int f^2$. So $S\le(n^{-1}V_1^{3/2})^{2/3}(\int f^2)^{1/3}=n^{-2/3}V_1(\int f^2)^{1/3}$.

Now use Theorem 9. Its last term is at most $32n^{-4}(1+\int f^2)$, and $t^2+t^4\le2t^2=\frac{2\log n}n$. In $S$ we have $(\int f^2)^{1/3}\le\int f^2$, as $\int f^2\ge1$, and $n^{-2/3}\le2t^{4/3}\log n$ for $n\ge2$. $\square$

**Theorem 12 (tame densities)** (**Lean**, [`tame_tree`](../lean/Survey/TameTree.lean) against the best bins for $\lambda=6\cdot10^4$, and [`TreeBound.tame`](../lean/Survey/TameTree.lean) against $M_n$). *Let $\lambda\ge6\cdot10^4$, and let $f\in L^2$ be a tame density on $[0,1]$, not piecewise constant. There is $C$, which depends on $f$ and $\lambda$, such that for large $n$ the pruned tree has*
$$\mathbb EL\le C(\log n)^{2/3}M_n.$$

So up to logarithms one rule has the loss of the best bins for every tame density, also if $J=\infty$ ([Theorem 5](#4-the-rate-for-every-tame-density)). With another $C$ the bound holds for every $n\ge2$: for each $n$ the left side is finite by Theorem 9, and $M_n>0$.

The Lean proof is another one. It bounds the height at each point of an interval that is cut. Here is the written proof, which was [checked](../reviews/roughness.md#every-density-and-the-rate-for-tame-ones) by a second AI agent. This subsection has a good $f_1$, which with Theorem 11 gives the power $\frac53$. [The next one](#fewer-logarithms-for-tame-densities) gives $\frac23$.

*Proof, first part.* Put $g=f^2$ and $m=\min\{g,t^{4/3}|g'|^{2/3}\}$. Since $|g'|=2f|f'|$, we have $\int m\le(2\log n)^{2/3}M_n$ for $n\ge2$. As $f$ is not piecewise constant, $f$ and $|f'|$ lie between positive constants on some interval. So $M_n\ge cn^{-2/3}$ for large $n$. We look for $f_1$ with
$$t^{4/3}V_{2/3}(f_1^2)+\int(f-f_1)^2\le C\Bigl(t^{4/3}+\int m\Bigr).\tag{7}$$

* *Pieces.* Cut $[0,1]$ into finitely many intervals on which $f$, $|g'|$ and $|(1/f)'|$ are monotone, or $f=0$. Do this so that $f$ is bounded on each of them, except on the *pole pieces*. There $f\to\infty$ at one end.
* *The crossover.* Take a pole piece, and let $x$ be the distance to its pole. Where $f>0$,
$$g\le t^{4/3}|g'|^{2/3}\iff|(1/f)'|\ge\frac1{2t^2}.$$
    As $x\to0$, $|(1/f)'|$ has a limit, since it is monotone. The limit is $\infty$: else $1/f\le Cx$ near the pole, and $f\notin L^2$. So $|(1/f)'|$ falls in $x$, and for large $n$ there is $x_n$ in the piece such that $m=g$ for $x<x_n$ and $m=t^{4/3}|g'|^{2/3}$ for $x>x_n$. If the two terms are equal on an interval, take its right end. Also $x_n\to0$, since $|(1/f)'|$ is finite at each $x>0$ in the piece and $t\to0$. So $2x_n$ is in the piece for large $n$.
* *The choice.* Let $f_1=f(x_n)$ for $x<x_n$ on each pole piece, and $f_1=f$ elsewhere. Since $f$ falls in $x$ there, $f_1\le f$, and $f_1$ is bounded. Also $\int(f-f_1)^2\le\int m$, since $(f-f_1)^2\le g=m$ for $x<x_n$.
* *Roughness of $f_1^2$.* Put $g_1=f_1^2$, and cut each pole piece at $x_n$ too. The number $K$ of pieces does not depend on $n$. On each piece $g_1$ and $|g_1'|$ are monotone. So by the proof of [Theorem 4](#3-densities-given-by-a-formula) $b_I(g_1)^{2/3}\le\int_I|g_1'|^{2/3}$ for every $I$ inside a piece. At most $K$ intervals of a family contain a cut inside, and each of them has $b_I(g_1)^{2/3}\le(\int g_1^2)^{1/3}$. So
$$V_{2/3}(g_1)\le\int_0^1|g_1'|^{2/3}+K\Bigl(\int_0^1g_1^2\Bigr)^{1/3}.$$
* *The first term.* On the pieces where $f$ is bounded $\int|g'|^{2/3}$ is finite, by Hölder's inequality. On the pole pieces $t^{4/3}|g_1'|^{2/3}\le m$. So $t^{4/3}\int|g_1'|^{2/3}\le Ct^{4/3}+\int m$.
* *The second term.* It is at most a constant times $1+\int|g_1'|^{2/3}$:
    * On a piece $P$ with $x>x_n$, or with $f$ bounded, $\int_Pg_1^2=b_P(g_1)^2+\frac1{|P|}\bigl(\int_Pg_1\bigr)^2$. Here $b_P(g_1)^2\le\bigl(\int_P|g_1'|^{2/3}\bigr)^3$, $\int g_1\le\int f^2$, and $|P|$ stays away from $0$, since $x_n\to0$.
    * On $x<x_n$ the integral is $x_ng(x_n)^2$. As $(1/f)'$ falls in $x$ and $1/f\to0$ at the pole, $1/f$ is concave, and $\frac1{f(2x_n)}\le\frac2{f(x_n)}$. So $g\ge\frac14g(x_n)$ on $(x_n,2x_n)$, and $x_ng(x_n)^2\le16\int_{x_n}^{2x_n}g^2$. This is a part of the integral just treated.

This gives (7). With Theorem 11 it gives Theorem 12 with the power $\frac53$.

#### Fewer logarithms for tame densities

*Proof of Theorem 12, second part* ([checked](../reviews/roughness.md#fewer-logarithms-for-tame-densities) by a second AI agent). Take $f_1$ from the first part and the tree $T$ from the proof of Theorem 11. Write $a\lesssim b$ if $a\le Cb$, where $C$ does not depend on $n$. Put $B=t^{4/3}+\int m$. We know $t^{4/3}V_1+D\lesssim B$, and $B\lesssim(\log n)^{2/3}M_n$. So it is enough that price and bias are $\lesssim B$. If $T$ is empty, this is clear. Otherwise every leaf $Q$ is a half of some $I_Q\in T$. Let
$$A=t^2\sum_Q\bar f_{1,I_Q}.$$

* *Only $A$ is left.* As in [One logarithm less](#one-logarithm-less), $\sum_{I\in T}\frac{t^4}{|I|}\le2t^{4/3}V_1$. So $\sum_Q\frac{t^4}{|Q|}\le8t^{4/3}V_1$. The price is fair, so $\sum_{I\in T}t^2\bar f_I\le\sum_Qt^2\bar f_Q$. Here $\bar f_{1,Q}\le2\bar f_{1,I_Q}$, and $t^2\bar f_{2,Q}\le\frac{t^4}{|Q|}+\int_Qf_2^2$. So the price is at most $2A+10t^{4/3}V_1+D$. The bias is at most $2D+2S+2\sum_Qu_Q$, with $S$ as before and $\sum_Qu_Q\le2A+8t^{4/3}V_1$.
* *Far intervals.* Let $E$ be the set of the ends of all pieces, also of the cuts at $x_n$. Call $I$ *far* if its distance to $E$ is at least $|I|$. Then $I$ is inside a piece $P$. Put $\varphi=|g_1'|^{2/3}$. It is monotone on $P$, so let it fall with the distance $y$ to one end of $P$. Let $y_I\ge|I|$ be the smallest distance in $I$. Then $b_I(g_1)^2\le|I|^3\varphi(y_I)^3$, and by (6)
$$t^2\bar f_{1,I}\le t^{4/3}|I|\varphi(y_I)=2t^{4/3}|Q|\varphi(y_I)\qquad(I=I_Q\text{ far}).$$
    For $s>0$ let $\{\varphi>s\}$ on $P$ have length $z$. Look at the leaves with $\varphi(y_{I_Q})>s$. Those with $I_Q$ inside $\{\varphi>s\}$ have together at most the length $z$. For the others $I_Q$ contains the point at distance $z$. So these $I_Q$ are nested, and the largest has length at most its $y_I\le z$. Together this is at most $2z$. Integrate over $s$: $\sum_Q|Q|\varphi(y_{I_Q})\le2\int_P\varphi$. So the far intervals add at most $4t^{4/3}\int_0^1\varphi\lesssim B$ to $A$.
* *Near intervals away from poles.* Each level has a bounded number of intervals that are not far. Fix a small $\delta$. Those with $|I|>\delta$ add $\lesssim t^2$. Those with $|I|\le\delta$ near a point of $E$ that does not belong to a pole have $\bar f_{1,I}\lesssim1$. There are $O(\log n)$ levels, so they add $\lesssim t^2\log n\lesssim t^{4/3}$.
* *Near intervals at a pole.* Here $E$ has the pole and the point $x_s$ on each side $s$ with a pole. Let $f_s(x)$ be $f$ at distance $x$ on side $s$, and $H_s=f_s(x_s)$. Let $\beta_s\le\frac12$ be its order, the limit of $x|f_s'|/f_s$. For $x\le h\le\delta$ we have $f_s(x)\le(h/x)^{3/4}f_s(h)$. Let $|I|=h\le\delta$. If $h\ge\frac14x_s$, then the part of $I$ on side $s$ is within $6h$ of the pole, so $\int f_1$ over it is at most $9hf_s(h)$. If $h<\frac14x_s$, use $f_1\le H_s$. So in both cases
$$\frac1h\int_{I\cap s}f_1\lesssim\min\{f_s(h),H_s\}.$$
    A side without a pole is as in the step before. It remains to sum this over the levels.
    * *If $\beta_s=0$,* then $f_s(h)\lesssim h^{-1/8}\le n^{1/4}$. All levels together give $\lesssim t^2n^{1/4}\log n\lesssim t^{4/3}$.
    * *If $\beta_s>0$,* then $f_s(2h)\le2^{-\beta_s/2}f_s(h)$, so the levels with $h\ge x_s$ give $\lesssim t^2H_s$. The other levels give $\lesssim t^2H_s$ each, and we must count them. Let $H$ be the sum of $n^{1/4}$ and the $H_s$ of the sides of this pole with $\beta_s>0$. A side of order $0$ has $\int_{I\cap s}f_1^2\lesssim h^{3/4}\le hn^{1/2}$. So $\frac{t^4}h<b_I(f_1)^2\lesssim hH^2$, and $h\ge ct^2/H$. On the other hand $\frac1{H_s}\ge\frac{x_s}{2t^2}$, since $(1/f_s)'\ge\frac1{2t^2}$ up to $x_s$. So $x_s\le2t^2/H_s$, and there are at most $C+\log_2\frac H{H_s}$ of these levels. They give $\lesssim t^2H$.
    * *The size of $t^2H$.* If $\beta_s>0$, then just above $x_s$ we have $|f_s'|\le\frac{f_s^2}{2t^2}$ and $x|f_s'|\ge\frac{\beta_s}2f_s$. So $x_sH_s\ge\beta_st^2$, and $t^2H_s\le\frac1{\beta_s}x_sH_s^2\le\frac1{\beta_s}\int m$. Also $t^2n^{1/4}\lesssim t^{4/3}$. So $t^2H\lesssim B$.

So $A\lesssim B$. $\square$

The first step also shows that in Theorem 11 the factor $\log n$ is not needed in front of $\int(f-f_1)^2$ (**Paper**).

#### Without logarithms: a constant price and a floor

The price of the rule above has a logarithm, since it guards against all $n^2$ intervals one by one. But there are at most $4^D$ trees with $D$ cuts, so a constant price is enough, if no interval with few observations is cut.

**The rule.** Let $\lambda\ge2500$ and $K\ge100$. An interval $I$ may be cut if $|I|\ge n^{-2}$ and $N_I\ge K\log n$. Let $\widehat T$ be a tree with the largest
$$\sum_{I\in T}\Bigl(\hat b_I^2-\lambda\frac{N_I}{n^2|I|}\Bigr).$$

**Theorem 13** (**Lean**, [`flat_tree`](../lean/Survey/FlatPrice.lean)). *For every density $f\in L^2[0,1]$ and every $n\ge2$ this rule has*
$$\mathbb EL\le5\lambda\min_T\Bigl\{\int_0^1(f-f_T)^2+\frac1n\sum_{I\in T}\bar f_I\Bigr\}+\frac{5\lambda}n+\frac{16}{n^2}\Bigl(1+\int_0^1f^2\Bigr),$$
*over all trees $T$ whose intervals have $|I|\ge n^{-2}$ and $P(I)\ge\frac{2K\log n}n$.*

Here $\bar f_I=\frac{P(I)}{|I|}$. The price $\frac{\bar f_I}n$ is about the variance of one coefficient. So the only trace of a logarithm is the condition on $P(I)$.

*Proof.* Put $w_I=\frac{\bar f_I}n$ and $\xi_I=\hat b_I-b_I$. Then $\mathbb E\xi_I^2\le w_I$.

* *A good event $\Omega$.* All dyadic $I$ with $|I|\ge n^{-2}$ have: if $P(I)\ge\frac{K\log n}{2n}$ then $\frac12nP(I)\le N_I\le2nP(I)$, and otherwise $N_I<K\log n$. There are less than $2n^2$ such $I$. By Chernoff's inequality $\mathbb P(\Omega^c)\le4n^2n^{-K/16}\le4n^{-4.25}$. Every leaf is at least $\frac12n^{-2}$ long, so always $L\le2\int f^2+4n^2$. Thus $\mathbb EL1_{\Omega^c}\le16n^{-2}(1+\int f^2)$.
* *Comparison.* Take $T$ as in the theorem. On $\Omega$ its intervals may be cut. So $\widehat T$ is at least as good as $T$. Use $b_I^2\le2\hat b_I^2+2\xi_I^2$ on $T\setminus\widehat T$, $\hat b_I^2\le2b_I^2+2\xi_I^2$ on $\widehat T\setminus T$, and $\frac12w_I\le\frac{N_I}{n^2|I|}\le2w_I$ on both. By (5)
$$L\le5\sum_{I\notin T}b_I^2+\sum_{I\in T}(4\lambda w_I+2\xi_I^2)+X,\qquad X=\sum_{I\in\widehat T\setminus T}(5\xi_I^2-\lambda w_I).\tag{8}$$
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
The new roots in $J$ are disjoint, so together they have $\sum w_I\le\frac8{K\log n}b_J(f)^2$. There are at most $5\log n$ levels, so at most $5\log n$ roots lie in each other. Hence all new roots together have
$$\sum w_I\le\frac{40}K\sum_Qb_Q(f)^2\le\frac{40}K\int_0^1(f-f_T)^2.$$
**The floor cancels the number of levels.**
* *Sum.* A cut of $I$ replaces $\bar f_I$ by two heights with the sum $2\bar f_I$. So the leaves of $T$ have $\sum_Qw_Q=\frac1n+\sum_{I\in T}w_I$. Thus
$$\mathbb EX1_\Omega\le320\Bigl(\frac1n+\sum_{I\in T}w_I\Bigr)+128\int_0^1(f-f_T)^2.$$
With (8) the factors are at most $5+128$, $4\lambda+2+320$ and $320$. All are at most $5\lambda$. $\square$

**Theorem 14 (rates)** (**Lean**: parts 1 and 2 are [`flat_rate`](../lean/Survey/FlatPrice.lean), parts 3 and 4 are [`flat_tame`](../lean/Survey/FlatTame.lean), and part 5 is in [`flat_rule`](../lean/Survey/FlatRule.lean), which has all rates for one rule). *Fix $\lambda$ and $K$ as above. The constants $C$ do not depend on $n$.*

1. *Let $V=V_{2/3}(f^2)<\infty$. Then $\mathbb EL\le C(1+V)^{3/2}\bigl(\frac{\log n}n\bigr)^{2/3}$ for $n\ge2$, where $C$ depends only on $\lambda$ and $K$.*
2. *Let $f\ge m>0$ and $V_p(f^2)\le W$ with $p>\frac23$. Then $\mathbb EL\le Cn^{-2/3}$, where $C$ depends only on $\lambda,K,p,m,W$.*
3. *Let $f\in L^2$ be tame and not piecewise constant. Let $F_n$ be the supremum of $\int_Af^2$ over the sets $A\subset[0,1]$ with $\int_Af\le\frac{\log n}n$. Then for large $n$*
$$\mathbb EL\le C(M_n+F_n).$$
4. *Let $f$ be tame with $J<\infty$. Then $\mathbb EL=O(n^{-2/3})$. If $f$ is piecewise constant, even $\mathbb EL=O(\frac{\log n}n)$.*
5. *The upper bound of [Theorem 8](#5-the-worst-case-over-a-class) holds for this rule too, perhaps with another power of $\log n$.*

* **Part 1** has one factor $\log n$ less than Theorem 10. For a bound that is uniform in $V$ no estimator has a smaller power of $\log n$, by the [minimax rate](#2-the-usual-classes-are-steps-on-one-scale) at $p=\frac23$ and the remark after Theorem 10.
* **In part 3** $F_n\le C(\log n)^{2/3}M_n$ always (**Lean**, [`unseen_le_M`](../lean/Survey/FlatRule.lean)). So the rule has at most $C(\log n)^{2/3}$ times the loss of the best bins.
* **Part 4** covers densities outside $\mathcal F$, such as $x^{-1/4}/\log\frac1x$ up to a factor.
* **In part 3** $F_n$ is what the floor costs: the rule does not see the part of a pole that holds fewer than about $\log n$ observations. For $x^{-\beta}$ with $0<\beta<\frac12$, up to a factor:

| | $\beta\le\frac14$ | $\frac14<\beta<\frac12$ |
|:--|:--|:--|
| Order of $F_n$ | $(\frac{\log n}n)^{(1-2\beta)/(1-\beta)}=O(M_n)$ | $(\log n)^{(1-2\beta)/(1-\beta)}M_n$ |

So at these poles one rule has the order of the best bins for $\beta\le\frac14$, and for larger $\beta$ it loses at most a power of $\log n$ below $\frac23$. At an end of $[0,1]$ it does lose this power: the leaf at the pole is a half of an interval with $N_I\ge K\log n$, or it is $[0,1]$. So on $\Omega$ it has at least a fixed multiple of the mass $\frac{\log n}n$, and its bias is at least a fixed multiple of $F_n$ (**Paper**). For $f\in\mathcal F$ that comes near $0$ and is not tame, we have only part 1.

**Simulation** ([code](../sim/constant_price/constant_price.py), [output](../sim/constant_price/output.txt)), with $\lambda=6$, $K=2$ and 5 to 60 samples. For $f=\frac12+x$ the numbers $n^{2/3}L$ are $1.42$, $1.40$, $1.33$ and $1.33$ at $n=10^3,\dots,10^6$. So no logarithm is seen. For $\beta=0.2$ and $0.3$ they still grow, up to $3.9$ and $19.5$. The proof needs a far larger $\lambda$ and $K$.

*Proof* ([checked](../reviews/roughness.md#a-constant-price-and-a-floor) by a second AI agent; the Lean proof of parts 2 to 4 differs). Put $\mu=\frac{2K\log n}n$ and $g=f^2$. Let $s>0$. Go down from $[0,1]$, and cut $I$ if $P(I)\ge\mu$, $|I|\ge n^{-2}$ and $b_I(f)^2>s^2\bar f_I$. This gives $T$. A leaf $Q$ is *good* if $b_Q(f)^2\le s^2\bar f_Q$. Otherwise it is *light*, $P(Q)<\mu$, or *short*, $|Q|<n^{-2}$. By (6), $s^2\bar f_I\le s^{4/3}b_I(g)^{2/3}$ for $I\in T$.

*Part 1.* Take $s^2=\frac{\log n}n$.

* *Price.* $\frac1n\sum_{I\in T}\bar f_I=\frac1{\log n}\sum_{I\in T}s^2\bar f_I\le5s^{4/3}V$, as there are at most $5\log n$ levels.
* *Good leaves.* $b_Q(f)^6\le b_Q(f)^2s^4\bar f_Q^2\le s^4b_Q(g)^2$. So they have at most $s^{4/3}V$ together.
* *Light leaves.* For every $Q$
$$b_Q(f)^2\le2P(Q)^{2/3}b_Q(g)^{2/3}.\tag{9}$$
For if $\bar f_Q^2\ge\frac12\bar g_Q$, then $b_Q(f)^2=|Q|(\bar g_Q-\bar f_Q^2)\le|Q|\bar f_Q^2$ and $b_Q(f)\le b_Q(g)/\bar f_Q$. So $b_Q(f)^{4/3}b_Q(f)^{2/3}\le(|Q|\bar f_Q^2)^{2/3}(b_Q(g)/\bar f_Q)^{2/3}$, which is (9). Otherwise $\frac12|Q|\bar g_Q\le b_Q(f)^2\le|Q|^{1/2}b_Q(g)$, so $\int_Qf^4=b_Q(g)^2+|Q|\bar g_Q^2\le5b_Q(g)^2$. By Hölder's inequality $\int_Qf^2\le P(Q)^{2/3}(\int_Qf^4)^{1/3}$, and $5^{1/3}<2$. So the light leaves have at most $2\mu^{2/3}V$.
* *Short leaves* have at most $n^{-1}V^{3/2}$, as for Theorem 10. Use Theorem 13 and $\int f^2\le1+V^{3/2}$.

*Part 2.* Take $s^2=\frac1n$, and let $\frac23<p$. By Hölder's inequality $V\le W^{2/(3p)}$.

* *Price, good and short leaves.* As in [One logarithm less](#one-logarithm-less), with $t^2=\frac1n$, the price is at most $Cn^{-2/3}W^{2/(3p)}$. Good leaves have at most $n^{-2/3}V$, and short ones $n^{-1}V^{3/2}$.
* *Light leaves.* Let $Q$ be light and a half of $I\in T$. Then $|Q|\le\frac\mu m$. By (6) $s_I=b_I(g)|I|^{-3/2}$ has $\bar f_I\le n^{1/3}s_I^{2/3}|I|$, so $s_I\ge n^{-1/2}\bigl(\frac{m^2}{2\mu}\bigr)^{3/2}$. As in [One logarithm less](#one-logarithm-less), the set of all such $I$ has at most the length $\ell=Wn^{p/2}\bigl(\frac{2\mu}{m^2}\bigr)^{3p/2}\le Cn^{-p}(\log n)^{3p/2}$. By Hölder's inequality the light leaves have $\sum b_Q(g)^{2/3}\le W^{2/(3p)}\ell^{1-2/(3p)}$. This is at most a constant times a negative power of $n$, and (9) has only the factor $2\mu^{2/3}$ in front. If $[0,1]$ itself is light, then $n$ is bounded.

*Part 3.* Take $s^2=\frac1n$ again. Let $E$ be the set of the ends of the pieces in the proof of Theorem 12. On a side of a pole write $f(x)$ for the density at distance $x$. Let $h^*$ have $\int_0^{h^*}f=\mu$, and let $F^*$ be the sum of the $\int_0^{h^*}f^2$. As a function of the mass, $\int_0^hf^2$ has the slope $f(h)$, which falls. So it is concave, and $F^*\le2K\sum\int_0^hf^2\le CF_n$, where $h$ has $\int_0^hf=\frac{\log n}n$. In the same way
$$f(h^*)\mu\le F^*.\tag{10}$$

* *Good leaves* have together at most $\sum_Qw_Q=\frac1n+\sum_{I\in T}w_I$, which is the price.
* *Light leaves inside a piece.* Let $f$ be monotone on a piece. Take disjoint $Q$ in it with $P(Q)<\mu$ and $\sup_Qf\in(2^k,2^{k+1}]$.
    * Those with $\inf_Qf\ge\frac14\sup_Qf$ have $|Q|\le4\mu2^{-k}$, and their oscillations add up to at most $2^{k+1}$. So $\sum b_Q(f)^2\le\sum|Q|\,(\sup_Qf-\inf_Qf)^2\le16\mu2^k$.
    * At most one $Q$ has $\inf_Qf<\frac14\sup_Qf$, since $f$ is monotone. It has $\int_Qf^2\le2^{k+1}\mu$.
    
    Sum over $k$. If $f\le H$ on all these $Q$, they have at most $36\mu H$. For a bounded piece this is $O(\mu)$. On a pole piece the $Q$ beyond $h^*$ have at most $36\mu f(h^*)\le36F^*$ by (10). Those in $(0,h^*)$ have at most $\int_0^{h^*}f^2$, and one that contains $h^*$ has at most $\int_0^{h^*}f^2+\mu f(h^*)$.
* *Light leaves with a point of $E$ inside.* There is a bounded number of them, and for large $n$ each has one such point, or $f$ is bounded on it. On a side where $f$ is bounded $\int f^2\le C\mu$. On the side of a pole such a leaf reaches at most to $h^*$, as its mass is less than $\mu$.
* *Short leaves.* In $(0,h^*)$ they have at most $F^*$. Elsewhere $f\le H$, with $H=f(h^*)$ or a constant. There are boundedly many pieces, and on each $\sum|Q|(\sup_Qf-\inf_Qf)^2\le n^{-2}H^2$. By (10) and $\mu\ge\frac1n$ this is at most $F^{*2}\le F^*\int f^2$, or $Cn^{-2}$. Leaves with a point of $E$ or $h^*$ inside have at most the sum of these amounts.
* *Price.* Let $T$ be nonempty. By the identity for the leaves, $\sum_{I\in T}w_I\le\sum_Qw_Q\le2\sum_Qw_{I_Q}$, where $Q$ is a half of $I_Q\in T$. Call $I$ *far* if its distance to $E$ is at least $|I|$.
    * *Far.* With $\varphi=|g'|^{2/3}$, as in [Fewer logarithms](#fewer-logarithms-for-tame-densities), $w_I\le n^{-2/3}|I|\varphi(y_I)$. Summed over the leaves with $I_Q$ in a bounded piece this is at most $4n^{-2/3}\int\varphi\le Cn^{-2/3}$. In a pole piece a far $I$ has distance $y\ge|I|$ from the pole. Since $f$ falls, $\int_0^yf\ge P(I)\ge\mu$, so $y\ge h^*$. So we may replace $\varphi$ by $\varphi(h^*)$ on $(0,h^*)$, and the sum is at most
    $$4n^{-2/3}\Bigl(h^*\varphi(h^*)+\int_{h^*}\varphi\Bigr)\le8n^{-2/3}\int_{h^*/2}\varphi.$$
    * *This is $O(M_n)$.* Let $x_n$ be the crossover of Theorem 12 for $t^2=\frac1n$. It is enough that $h^*\ge2x_n$. We have $(1/f)'\ge\frac n2$ on $(0,x_n)$, so $x_nf(x_n)\le\frac2n$. The limit $\beta$ of $x|f'|/f$ at the pole is at most $\frac12$, as $f\in L^2$. So $(xf)'\ge\frac13f$ for small $x$, and $\int_0^{2x_n}f\le3\cdot2x_nf(2x_n)\le\frac{12}n<\mu$.
    * *Near.* Each level has boundedly many near intervals. Those longer than a fixed $\delta$ have $O(\frac1n)$ together. Let $|I|\le\delta$. At least half of $P(I)$ is on one side of a point of $E$. If $f$ is bounded there, $w_I\le\frac Cn$. Otherwise the part of $I$ on this side lies in $(0,2|I|)$ and has mass at least $\frac\mu2$. So $w_I\le\frac2{n|I|}\int_0^{2|I|}f\le\frac{12}nf(2|I|)$. Let $h'$ have $\int_0^{h'}f=\frac\mu2$. Then $2|I|\ge h'$ and $f(h')\frac\mu2\le F^*$, so $w_I\le\frac{24}{n\mu}F^*=\frac{12}{K\log n}F^*$. There are at most $5\log n$ levels. So the near intervals have $O(F^*+\frac{\log n}n)$.

Since $M_n\ge cn^{-2/3}$, Theorem 13 gives the claim.

*Part 4.* If $f$ is piecewise constant, then in the proof of part 3 no far interval is cut, and there are no poles. So everything is $O(\frac{\log n}n)$. Otherwise $f\in L^2$ by [Theorem 4](#3-densities-given-by-a-formula), and $M_n\le Jn^{-2/3}$. It remains to show $F_n=O(n^{-2/3})$. The supremum in $F_n$ is reached by a set that has the highest values of $f$. If $f\le H$, then $F_n\le H\frac{\log n}n$. Otherwise this set is, for large $n$, an interval next to a pole on some sides of poles, and each has at most the mass $\frac{\log n}n$. So $F_n\le\sum\int_0^hf^2$, and we can look at one side. Let $\psi(x)=x^{1/3}f(x)^{4/3}$ on a side of a pole.

* *$\psi(x)\log\frac1x$ is bounded.* If $\beta=0$, then $f\le Cx^{-1/8}$, and this is clear. If $\beta>0$, then $(f|f'|)^{2/3}$ is between constants times $\frac{\psi(x)}x$, so $\int_0\frac{\psi(x)}xdx<\infty$. Since $\psi$ is monotone near $0$, it goes to $0$ and grows with $x$. So $\frac12\psi(x)\log\frac1x\le\int_x^{\sqrt x}\frac{\psi(u)}udu$, which is bounded.
* *The floor.* $J<\infty$ gives $\beta\le\frac14$, so $\int_0^hf^2\le3hf(h)^2$ for small $h$. Also $hf(h)\le\int_0^hf=\frac{\log n}n$, and $h\le\frac{\log n}n$ since $f\ge1$ near the pole. So
$$\int_0^hf^2\le3(hf(h))^{2/3}\psi(h)\le C\Bigl(\frac{\log n}n\Bigr)^{2/3}\frac1{\log n}.\qquad\square$$

### 7. Is this the largest class?

**Paper**, [checked](../reviews/spaces-and-rates.md#the-largest-class).

* **For the best bins it is not.** What counts is the number $N(\lambda)$ of disjoint intervals with $b_I^2\ge\lambda$, not the sum. For $f$ between two positive bounds, the best bins before the data have loss $O(n^{-2/3})$ if and only if $N(\lambda)=O(\lambda^{-1/3})$. If $f$ also has a slope almost everywhere and $J<\infty$, there is [a similar exact condition for the limit before the data](../explore/which-densities.md#not-the-largest-class).
* **For rules there is no largest class.** Every rule can be changed so that it has the limit for one more density ([proof](../explore/which-densities.md#for-rules-there-is-no-largest-class)). So for rules we ask for a natural class, and $\mathcal F$ is one: within the scale $V_p(f^2)<\infty$ no smaller $p$ will do.

## Why $p=\frac23$?

These are the ideas, not proofs.

**Counting.** Let $f$ be of order $1$. Cut until each bin has squared bias $\frac1n$. Each bin then costs about $\frac1n$, so the loss is the number of bins over $n$. A bin with $b_I^2=\frac1n$ adds $b_I^{2/3}=n^{-1/3}$ to the sum for $p=\frac23$. So there are at most $V_{2/3}n^{1/3}$ bins, and the loss is at most of order $V_{2/3}n^{-2/3}$.

**Hiding.** A rule must also find the rough places. At $p=\frac23$ there is room for $(n/\log n)^{1/3}$ thin spikes far apart. They are so small that the sample does not show where they are. For $p>\frac23$ there is room for fewer spikes, and for $p<\frac23$ it is worse to put them side by side, where a rule need not search for them.

**A classical number.** $\frac23$ is the critical Sobolev exponent $\frac1p=1+\frac12$, for one derivative and squared error. Precisely: the functions with $V_p\le1$ and mean $0$ form a compact set in $L^2$ for $p>\frac23$, and for no other $p$ ([proof](../explore/which-densities.md#what-the-spaces-are-like)).

## How slow is it near the border?

Very slow. The theorem says nothing useful about sample sizes of interest at a strong pole. For $f\propto|x-\frac13|^{-\beta}$ a heuristic says that $n^{2/3}$ times the error of the first estimate of the rule falls only like $n^{-(1-4\beta)/(3(1-\beta))}$. For $\beta=0.2$ this is $n^{-1/12}$. In an ideal version of the rule no fall is visible up to $n=10^{10}$ (**Simulation**, [numbers](../explore/square.md#4-a-rule)).

## Open

1. A rule with the constant $CJ$ for the tame densities with $J<\infty$ outside of $\mathcal F$, such as $x^{-1/4}/\log\frac1x$. [Theorem 14](#without-logarithms-a-constant-price-and-a-floor) has the rate.
2. The pruned tree has the rate $M_n$ up to logarithms for every tame density in $L^2$ that is not piecewise constant ([Theorem 12](#every-density-and-the-rate-for-tame-ones)). With a constant price for powers $x^{-\beta}$ a logarithm is left only if $\beta>\frac14$ (Theorem 14). Is there a histogram without it? For powers, a wavelet estimator of [Sart (2026)](https://hal.science/hal-05497989) has none beyond that in $M_n$, by our reading ([below](#earlier-work)). Can a rule have the constant $\kappa$? Far from the pole the sample shows $a$ and $\beta$. But it shows the place of an interior pole only to within the width of the bins that matter. So the constant may be out of reach there.
3. One formula for the rate at poles and at waves.
4. The exact class for the best bins after the data, and for unbounded densities.
5. Densities on the whole line with poles. For [bounded variation](attainment.md#5-tails-and-jumps) the limit holds there without a condition on the tails.

## Earlier work

The papers on the class and on the number $\frac23$ are in [which-densities](../explore/which-densities.md). Here are those on unbounded densities and the $L^2$ loss.

* **The rate of Theorem 8 is in [Sart (2021)](https://doi.org/10.1214/21-EJS1856)**, *Minimax bounds for Besov classes in density estimation*, read on pp. 3185–3196. We give his results for squared error.
  * *The rate.* Take the densities on $[0,1]$ in a Besov ball of smoothness $\alpha$ in $L^p$, $0<p<2$ and $\frac1p-\frac12<\alpha\le\frac1p$. The least worst loss is $n^{-r}$ up to logarithms, with our $r$ (Theorem 1 and Proposition 2, p. 3188). The lower bound is Birgé's, adapted.
  * *One rule for all classes* (Theorem 6, p. 3195). He chooses among all dyadic partitions and fits a polynomial of degree $d$ on each bin. It works for $\alpha<d+1$. So at $d=0$ and $\alpha<1$ it is a histogram, up to a factor that is $1$ unless its norm exceeds $n$.
  * *The border of consistency.* For $\alpha\le\frac1p-\frac12$ the worst loss does not tend to zero (Proposition 2).
* **The logarithms can go.** [Sart (2026)](https://hal.science/hal-05497989), version 3 of the preprint, read on pp. 18–24, keeps wavelet coefficients with a finer price that depends on the counts. By his (41), p. 23, the rate $n^{-r}$ holds without a logarithm, except at the border between the two exponents, where he has one factor $\log n$. He calls the rates optimal off the border. The estimate is not a histogram in general.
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

* **[Engel (1997)](https://doi.org/10.1007/BF02717165)**, *The multiresolution histogram*, read on pp. 41–51, is the closest in form. He shows that a set of empirical Haar terms is a histogram exactly if it is a tree (p. 48). He keeps a cut if it, or a cut below it, has $(N_I^+-N_I^-)^2>2N_I$ (p. 49). So his price also depends on the count, but it has no logarithm, and he does not choose the best total. There are no rates in these pages. At the finest level he recommends, the rule is [not consistent](../notes/split-literature-trees.md#f-what-the-methods-do) by our reading.
* **[Donoho (1997)](https://doi.org/10.1214/aos/1069362377)**, *CART and best-ortho-basis*, has dyadic CART: the best total over all dyadic trees, found from the bottom up. It is for regression on a grid in the plane with Gaussian noise, and the price is the same for every bin. His Theorem 7.2 comes within a factor of order $\log N$ of an ideal risk.
* **[Sart (2021)](https://doi.org/10.1214/21-EJS1856)** is the closest of all. At degree $0$ and squared error his price for a partition (pp. 3191–3192) is
  $$\sum_I\Bigl(\kappa_1\frac{\ell_I}{n}\cdot\frac{N_I}{n|I|}+\kappa_2\frac{\ell_I^2}{n^2|I|}\Bigr),\qquad\ell_I=2p\log n+\log_2\frac1{|I|},\quad p=2.$$
  That is our $\hat v_I$, up to constants, summed over the bins and not over the cuts. The partitions are the same too. He does not maximise gain minus price, but compares each partition with its refinements. His Theorem 4 (p. 3193) is an inequality like our Theorem 9, for every $f\in L^2$, bounded or not. His noise term uses norms of $f$, ours the mass of each bin. He does not treat $V_p$ or single densities.
* **[Akakpo (2012)](https://doi.org/10.3103/S1066530712010012)**, read in [arXiv:1102.3108](https://arxiv.org/abs/1102.3108) on pp. 9 and 14–18, takes the best total over dyadic partitions, for bounded densities. Part of her price follows the count. For $0<p<\infty$ her Theorem 4 (p. 18) has the minimax rate without a logarithm, for histograms with $\alpha<1$. She limits the finest level to bins of length about $\frac{\log n}n$. This is close to the idea of our Theorem 13.
* **[Baraud and Birgé (2009)](https://doi.org/10.1007/s00440-007-0126-6)**, read in [arXiv:math/0608663](https://arxiv.org/abs/math/0608663) on pp. 13–14, have dyadic histograms for the Hellinger loss. If $\sqrt f$ has variation at most $R\ge n^{-1/2}$, the mean loss is at most $C(R/n)^{2/3}$ (Proposition 2, p. 14). There is no logarithm, and $f$ may be unbounded.
* **[Li, Guo and Munk (2019)](https://doi.org/10.1214/19-EJS1608)**, read in [arXiv:1708.03942](https://arxiv.org/abs/1708.03942) on pp. 11–13, have step functions in regression. Theorem 2 (p. 12) gives the rate $(\log n/n)^{2/3}$ uniformly over bounded $f$ whose best error with $k$ steps is at most $\frac Lk$. By Burchard and Hale this holds if $V_{2/3}(f)$ is bounded (our step). So for bounded $f$ and in regression Theorem 10 is known.
* **[Klemelä (2009)](https://www3.stat.sinica.edu.tw/sstest/oldpdf/A19n18.pdf)**, read on pp. 161 and 167–171, is a simpler case: dyadic histograms, the best total, $L^2$ loss. The price is $CB_\infty\frac{\log n}n$ for every bin, where $f\le B_\infty$. His Theorem 1 has the rate $\bigl(\frac{\log n}n\bigr)^{2\alpha/(2\alpha+1)}$ in one dimension, for bounded densities with smoothness $\alpha\le1$ in $L^p$, $p\ge1$. The price uses $B_\infty$, and the finest level uses $\alpha$. With a price that follows the count, as in Sart's rule and ours, neither is needed, and $f$ may be unbounded.
* **[Kolaczyk and Nowak (2004)](https://arxiv.org/abs/math/0406424)** and **[Willett and Nowak (2007)](https://doi.org/10.1109/TIT.2007.903139)** prune dyadic trees by penalized likelihood, with Hellinger loss. The second (read on pp. 4–5 of the author version) fits polynomials, and its Theorem 1 is for Besov classes with $\frac1p=\alpha+\frac12$. So $\alpha=1$ gives our exponent $p=\frac23$, with the rate $\bigl(\frac{\log^2n}n\bigr)^{2/3}$. It assumes that $f$ lies between two positive constants.
* **[Autin, Freyermuth and von Sachs (2011)](https://doi.org/10.1214/11-EJS628)** have the closest result to an exact class for trees, in Gaussian white noise. Their rules prune a tree of wavelet coefficients from the bottom up, and one of them is like CART. Theorem 5.1 (p. 10) describes exactly the functions for which such a rule has a given rate, with its logarithm. The condition is on the coefficients that pruning drops. Read on pp. 1–11 of the author version.
* **[Cohen, Dahmen, Daubechies and DeVore (2001)](https://doi.org/10.1006/acha.2001.0336)** show that approximation by trees of wavelets costs little in the rate against free choice of terms. Only the abstract was read.

So the rule is a variant of known ones, above all of Sart's. We have not found Theorems 10 to 14 for unbounded densities: the rate for $V_p(f^2)<\infty$, and the comparison with the best bins at each tame density.
