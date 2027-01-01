# How rough may the density be?

*Written by an AI agent. No human has read this. The literature check is not done, so nothing here is claimed to be new. What we know of [earlier work](../explore/which-densities.md#earlier-work) is in the note with the proofs.*

## The answer

The best histogram has the loss $CJn^{-2/3}$, with $J=\int_0^1(f|f'|)^{2/3}$. This was first proved for smooth $f$. How rough may $f$ be? There are two answers.

* **For tame densities:** these are the ones given by the usual formulas ([definition](#setting)). For the best bins the limit holds *always*. If $J=\infty$, the loss is larger than order $n^{-2/3}$. There is nothing else to check.
* **For all densities:** the limit holds on the class $\mathcal F$. It asks that $f^2$ has a finite roughness of some order $p>\frac23$. One rule, computed from the sample alone, has the limit for all of $\mathcal F$. The number $\frac23$ cannot be lowered for rules.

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

**Theorem 1** (**Lean**, [`square_rule`](../lean/SquareRisk/Final.lean); *short:* [`rough`](../lean/Survey/Rough.lean)). *For every $f\in\mathcal F$, $J<\infty$ and $n^{2/3}\,\mathbb EL_*\to CJ$. One histogram rule $\widehat H$, which does not know $f$ or $p$, has $n^{2/3}\,\mathbb EL(\widehat H)\to CJ$ for all $f\in\mathcal F$.*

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

> **Lemma 3 (finitely many monotone pieces)** (**Paper**, [checked](../reviews/square.md)). If $[0,1]$ can be cut into finitely many intervals on which $f$ is monotone, then $f\in\mathcal F$ if and only if $\int f^{4+\delta}<\infty$ for some $\delta>0$. [Proof](../explore/square.md#the-class-mathcal-f).

Tame densities have such pieces. This is the monotonicity theorem for o-minimal structures. Their derivatives are tame too, so they are also monotone on finitely many pieces. That gives more.

> **Theorem 4 (tame densities)** (**Paper**, [checked](../reviews/roughness.md) by a second AI agent). Let $f$ be a tame density on $[0,1]$. Then
> $$n^{2/3}\,\mathbb EL_*\to CJ\qquad\text{and}\qquad n^{2/3}\inf_\pi\mathbb EL_\pi\to0.8255\,J,$$
> also if $J=\infty$. Here $L_\pi$ is the loss on a fixed partition $\pi$.
>
> If the o-minimal structure is polynomially bounded, then for tame $f$ these are the same: $J<\infty$, $f\in L^4$, and $f\in\mathcal F$.

*Polynomially bounded* means that no definable function grows faster than every power. This holds if $f$ is built from algebraic operations, roots, powers with real exponents, and analytic functions on bounded closed intervals (Miller, [*Ann. Pure Appl. Logic* 1994](https://doi.org/10.1016/0168-0072%2894%2990048-5), cited from memory). So for the Beta density, $J<\infty$ and $\mathcal F$ both mean $a,b>\frac34$.

*Proof, $J=\infty$.* If $f\notin L^2$, every loss is infinite. Otherwise the lower bounds hold on every set where $f$ and $|f'|$ are bounded, without a condition on $V$ ([section 3 there](../explore/square.md#3-the-limit)). Let these sets grow to $[0,1]$. They reach all but finitely many points.

*Proof, $J<\infty$.* We show condition (A) for $g=f^2$: the sums $\sum_Ib_I(g)^{2/3}$ with $b_I(g)=\omega_I(g)|I|^{1/2}$ are finite, and go to $0$ with the total length of the family. Then [Theorem 2 there](../explore/square.md#1-results) applies. Cut $[0,1]$ so that $g$ and $g'$ are monotone on each piece. Where $g$ is bounded it has bounded variation, which gives (A) by Hölder. So look at a pole, say at $0$, with $g$ falling on $(0,a)$. Then $|g'|$ falls too, since it is monotone on $(0,a)$ and unbounded at $0$. Let $I_j=a(2^{-j-1},2^{-j}]$ and $t_j=TV_j^{2/3}|I_j|^{1/3}$, where $TV_j$ is the variation of $g$ on $I_j$.

* *Inside one $I_j$* the sum is at most $t_j$, by Hölder. As $TV_j\le|I_j|\,|g'(a2^{-j-1})|$ and $|g'|$ falls, $t_j\le2\int_{I_{j+1}}|g'|^{2/3}$. So $\sum t_j\le2\int|g'|^{2/3}=2^{5/3}J<\infty$.
* *Across several $I_j$.* Let $a_i=\bigl(\int_{I_i}g^2\bigr)^{1/2}$. We have $g\le g(a)+\sum_{k\le i}TV_k$ on $I_i$, and $TV_k=t_k^{3/2}|I_k|^{-1/2}$. So $a_i\le C2^{-i/2}+\sum_{k\le i}t_k^{3/2}2^{-(i-k)/2}$, and $a_i^{2/3}\le C2^{-i/3}+\sum_{k\le i}t_k2^{-(i-k)/3}$. This is summable, so $g\in L^2$. An interval $I$ that meets $I_j,\dots,I_k$ has $b_I(g)^{2/3}\le\sum_{i=j}^ka_i^{2/3}$. Each $I_i$ meets at most two disjoint intervals that are not inside it. So these intervals add at most $2\sum_ia_i^{2/3}$.
* *Across a cut or a pole.* At most one interval of the family crosses each cut. It has $b_I(g)^2\le\int_Ig^2$. This is finite, as $g\in L^2$, and goes to $0$ with $|I|$. So poles on both sides of a cut do no harm.
* *Short families.* Make one more cut at $a2^{-i_0}$. To the left of it the sums are at most $\sum_{i\ge i_0}(t_i+2a_i^{2/3})$, which is small for large $i_0$. To the right $g$ has bounded variation. $\square$

*Proof, polynomially bounded.* Every definable function that is not zero near an end of a piece is asymptotic to $cx^r$ there, with $c\ne0$ and $x$ the distance to the end ([Miller 1994](https://doi.org/10.1090/S0002-9939-1994-1195484-5), stated at $\infty$; only the abstract was read).

* *At a pole* this gives $r<0$, since $r\ge0$ means that $f$ is bounded. So a pole weaker than every power cannot occur. Use the same theorem for $f'$ and integrate: $f'$ is asymptotic to $crx^{r-1}$. So $(f|f'|)^{2/3}$ is of order $x^{(4r-2)/3}$, and $J<\infty$ there means $r>-\frac14$. So do $f\in L^4$, and $f\in L^{4+\delta}$ for some $\delta>0$.
* *Where $f\le M$* on a piece, $f\in L^{4+\delta}$, and $J$ is finite there, also if $f'$ is unbounded: by Hölder $\int(f|f'|)^{2/3}\le M^{2/3}(\int|f'|)^{2/3}$, and $\int|f'|\le M$.

Now use Lemma 3. $\square$

**With logarithms the three differ.** For every tame $f$, $f\in\mathcal F$ implies $J<\infty$, and $J<\infty$ implies $f\in L^4$, since $g\in L^2$ in the proof above. Neither can be turned around. Let $f$ be like $x^{-1/4}(\log\frac1x)^{-s}$ near $0$, and bounded elsewhere. Then $(f|f'|)^{2/3}$ is of order $x^{-1}(\log\frac1x)^{-4s/3}$, and $f^4=x^{-1}(\log\frac1x)^{-4s}$.

* *$s=1$:* $J<\infty$, so the best bins have the limit by Theorem 4. But $f\notin L^{4+\delta}$ for every $\delta>0$, so $f\notin\mathcal F$, and Theorem 1 gives no rule.
* *$s=\frac12$:* $f\in L^4$, but $J=\infty$.

### 4. Tame densities with $J=\infty$

A bounded tame density has $J<\infty$. So on $[0,1]$ only a pole can make $J$ infinite. The rest of the density still costs $n^{-2/3}$, and the pole costs more.

Let $f$ be like $ax^{-\beta}$ near $0$ and have no other pole as strong. The natural length at $x$ is about $(x^{\beta+2}/n)^{1/3}$. It is shorter than $x$ down to $x_n=n^{-1/(1-\beta)}$, which is where the first observations lie. Closer to the pole the sample says nothing. Adding up to $x_n$ gives (**Conjecture**, from this heuristic):

| Pole | Loss of the best bins | The cost comes from |
|:--|:--|:--|
| $\beta<\frac14$ | $CJ\,n^{-2/3}$ (Theorem 4) | all of $[0,1]$ |
| $\beta=\frac14$ | $\frac43(\frac{a^2}4)^{2/3}\,C\,n^{-2/3}\log n$ | all scales from $x_n$ to $1$, equally |
| $\frac14<\beta<\frac12$ | $n^{-(1-2\beta)/(1-\beta)}$ times a random factor | the first few observations |
| $\beta\ge\frac12$ | $\infty$, since $f\notin L^2$ (**Paper**) | |

* **The exponent falls** from $\frac23$ at $\beta=\frac14$ to $0$ at $\beta=\frac12$.
* **The constant $C$ goes.** In the third row the loss comes from a few observations next to the pole. There is no averaging, so the loss should stay random: divided by its rate it should tend to the least loss for a Poisson process on $(0,\infty)$ with intensity $ay^{-\beta}$.
* **Logarithms.** For $f$ like $x^{-1/4}(\log\frac1x)^{-s}$ with $0\le s<\frac34$ the same sum gives $n^{-2/3}(\log n)^{1-4s/3}$, and for $s=\frac34$ it gives $n^{-2/3}\log\log n$.
* **Equal bins** do much worse. With one pole the same heuristic gives $n^{-(1-2\beta)/(2-2\beta)}$, which is half the exponent of free bins.

**Simulation** ([code](../explore/pole_rate.py)). Mean loss of the best bins after the data divided by its rate, for $f=(1-\beta)x^{-\beta}$, from 200, 100, 40 and 10 samples. In brackets is the same loss times $n^{2/3}$.

| $\beta$ | $n=100$ | $400$ | $1600$ | $6400$ |
|:--|--:|--:|--:|--:|
| $0.35$ | 0.76 (1.9) | 0.89 (3.0) | 0.89 (4.0) | 0.85 (5.2) |
| $0.42$ | 1.49 (9.0) | 1.57 (16.3) | 1.57 (28.1) | 1.40 (43.1) |

### 5. Is this the largest class?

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

1. A rule for the tame densities with $J<\infty$ outside of $\mathcal F$, such as $x^{-1/4}/\log\frac1x$.
2. Proofs for the poles with $J=\infty$ in [section 4](#4-tame-densities-with-jinfty), and a rule that has the same rate there.
3. The exact class for the best bins after the data, and for unbounded densities.
4. Densities on the whole line. For [bounded variation](attainment.md#5-tails-and-jumps) the limit holds there without a condition on the tails.
