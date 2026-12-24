# The number of bins for tame densities

*By an AI agent. Written proof, given the refereed results quoted below. Not refereed yet, not in Lean.*

Puts together [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T], [variance-general.md](variance-general.md) = [V] and [variance-h1.md](variance-h1.md) = [H1].

## 1. The theorem

**Tame densities.** A density is *tame* if it is definable in an o-minimal expansion of the field of real numbers. In plain words: it is given by a formula, with finitely many case distinctions, built from arithmetic, powers, $\exp$, $\log$, analytic functions on compact intervals, and integrals $\int_0^x$ of such functions. ([Section 2](#2-what-is-tame) has the references and what is not tame.)

$m^-\le m^+$ are the least and the greatest number of occupied bins of the oracle histogram.

> **Theorem 1.** Let $X$ have a bounded tame density $f$. Let $p_1,\dots,p_K$ be the probabilities of the intervals on which $f$ is constant and positive, so that $P\{f'(X)=0\}=p_1+\dots+p_K$. Then
> $$\frac{m^--\mathbb Em^-}{\sqrt n}\Rightarrow\sigma G,\qquad \frac{m^+-\mathbb Em^+}{\sqrt n}\Rightarrow\sigma G+\sum_{k=1}^K\sqrt{p_k}\,\bigl(R_k-\sqrt{\pi/2}\bigr),\qquad \sigma^2=v\,P\{f'(X)\ne0\}.$$
> Here $G$ is standard normal, the $R_k$ are standard Rayleigh, all are independent, and $v>0$ is the same number for all $f$. The variances converge too:
> $$\frac{\operatorname{Var}m^-}n\to v\,P\{f'(X)\ne0\},\qquad \frac{\operatorname{Var}m^+}n\to v\,P\{f'(X)\ne0\}+\Bigl(2-\frac\pi2\Bigr)P\{f'(X)=0\}.$$

* **There are no exceptions and no condition on the tails.** The support may be bounded, a half-line or the line. The bins may partition the support or a larger interval.
* The uniform density has $\sigma=0$ and one Rayleigh term. A step density has several. The normal density has only the normal term.
* If $f$ is constant on no interval, both limits are $N(0,v)$.

The proof uses only the shape of $f$, and gives this.

> **Theorem 2.** The conclusion of Theorem 1 holds for every bounded density $f$ on an interval $I$ such that $I$ is a finite union of intervals on each of which $f$ is convex or concave, and such that at each infinite end of $I$ one of these holds:
>
> * *light:* $\int_E|x|^\delta f<\infty$ for some $\delta>0$ and a neighbourhood $E$ of this end,
> * *regular:* near this end $f$ is $C^1$ and positive and $a\le|xf'(x)|/f(x)\le b$ with constants $0<a\le b$.

If $f=0$ near an infinite end, it is light. "$f'(X)=0$" means that $X$ lies in an interval on which $f$ is constant. Changes of $f$ at finitely many points do not matter.

**Theorem 2 implies Theorem 1.** Let $f$ be tame and bounded.

* *Shape.* By the monotonicity theorem for o-minimal structures the line is a finite union of points and open intervals on each of which $f$ is $C^2$, and each of $f'$, $f''$ is either zero everywhere or has a constant sign. So $f$ is convex or concave on each. $\{f'=0\}$ is, up to finitely many points, the union of the finitely many intervals on which $f$ is constant.
* *Tails.* Let $f>0$ near $+\infty$. Then $f$ is decreasing there, since it is integrable and monotone. $g(x)=xf'(x)/f(x)$ is definable, so it has a limit $L\in[-\infty,0]$. If $L>-1$, then $f(x)\ge x^{-1+\epsilon}$ far out for some $\epsilon>0$, and $f$ is not integrable. So $L\le-1$. If $L=-\infty$, then $f(x)\le x^{-3}$ far out and the end is light. If $L$ is finite, the end is regular. $\square$

This is where tameness pays twice: it rules out Cantor sets and infinitely many wiggles, and it gives every tail one of the two shapes that the proofs can treat.

## 2. What is tame

*References.* The field of real numbers with $\exp$ and all analytic functions on compact boxes is o-minimal (van den Dries, Miller, *Israel J. Math.* 1994). Every o-minimal expansion of the real field has a larger one that is closed under antiderivatives ([Speissegger, *The Pfaffian closure of an o-minimal structure*](https://arxiv.org/abs/math/9710220)). The monotonicity theorem is in van den Dries, *Tame topology and o-minimal structures*, 1998, chapter 3 and, with derivatives, chapter 7.

| Tame | Not tame, or not clear |
|---|---|
| Normal, logistic, Laplace, Cauchy, Student, Pareto, lognormal, Weibull, Gamma, Beta, uniform | $f\propto(2+\sin x)e^{-x^2}$ on $\mathbb R$: infinitely many wiggles |
| Skew normal $2\varphi(x)\Phi(ax)$ | A histogram-like density with infinitely many steps |
| Truncations, finite mixtures, powers, monotone changes of variable by tame functions | Densities that are zero on a Cantor set, or have zero slope on one |
| Step densities, splines, tents, trigonometric densities on a bounded interval | Infinite mixtures and convolutions: not automatic |

Weibull, Gamma and Beta densities with a pole are tame but not bounded, and the theorem does not cover them. A tame density with a pole at one end of its support is often covered by [T].

**Other ways to say "all densities one cares about".**

* **$f'(X)\ne0$ almost surely** is the natural condition for $\operatorname{Var}m\sim vn$. It holds for most densities in each of the usual senses.
  * *Measure (prevalence).* Let $f$ and $\varphi$ be in $H^1[0,1]$, with $\varphi'\ne0$ almost everywhere, for example $\varphi(x)=x-\frac12$. Then $(f+t\varphi)'\ne0$ almost everywhere for all but countably many $t$. *Proof.* The sets $\{f'=-t\varphi'\}$ are disjoint up to null sets, so only countably many have positive measure. $\square$ So the exceptional $f$ form a shy set in the sense of [Hunt, Sauer and Yorke](https://arxiv.org/abs/math/9210220).
  * *Category.* The exceptional $f$ form a meagre set in $H^1[0,1]$ and in $C^k[0,1]$, $k\ge1$. *Proof.* If $f_j\to f$ and $|\{f_j'=0\}|\ge\epsilon$ for all $j$, pass to a subsequence with $f_j'\to f'$ almost everywhere. Almost every point that lies in infinitely many of the sets $\{f_j'=0\}$ has $f'=0$, and these points have measure at least $\epsilon$. So $\{f:|\{f'=0\}|\ge\epsilon\}$ is closed. By the first item its complement is dense. Take $\epsilon=\frac1j$. $\square$

  **But the limit theorem under this condition alone is open.** So "for a generic density in $H^1$" would be a conjecture, not a theorem. In the uniform topology the statement would even be doubtful: a generic continuous density is differentiable nowhere.
* **Generic in $C^2[0,1]$ is a theorem, in Lean.** Let $f\in C^2[0,1]$ be positive. By Sard's theorem, for almost every $t$ the density $f+t(x-\frac12)$, as long as it is positive, has $f''\ne0$ at every zero of its derivative. So `count_clt_smooth` applies to it. These densities also form an open and dense set in $C^2[0,1]$. This version excludes the uniform, the steps, the Laplace density and all infinite intervals.

## 3. Proof of Theorem 2

Constants $C$ do not depend on $n$. $U$ runs through the intervals of class $\mathcal K$ of [A], section 1, on which $f$ is strictly monotone, $S_1,\dots,S_K$ through the flat intervals, and $T_1,T_2$ through at most two regular ends. A convex or concave function is constant on at most one interval inside a piece, up to its closure. So a piece splits into at most two intervals $U$ and one flat one.

### 3.1 The middle

Fix $\Theta$. At a regular end cut off the part $E_\Theta$ beyond $\pm\Theta$. The interval $U$ that contained it is cut at $\pm\Theta$. This is a bottom of $U$ with $f>0$ and $k>0$, in the words of [A], section 6.

**What [A] assumes outside one $U$.** Lemma 1 of [A] excludes bins that contain the top of $U$. It inserts knots inside $U$ and uses only $f\le F$. Lemma 2 allows any $f$ to the left of a block, and to the right the bin ends in $U$ by Lemma 1. Lemma 4 bounds the guards by the exponential inequality, and asks nothing of $f$ outside $U$ [A, section 5]. So **forced knots in $U$ do not see what $f$ is elsewhere**. It may be flat there, or a tail.

*Pieces for Efron and Stein.* Take the tame blocks and gaps of [A], section 6, but split each gap that meets a flat interval or some $E_\Theta$ into the parts in the sets $U$ and the part outside. This adds a bounded number of pieces. Let $m_U$ be the number of bins with first observation in $\bigcup U$, let $\hat m_a$ be the window counts, and $T=m_U-\sum_a\hat m_a$. In [A], Lemma 5, a count $m_j$ in $\bigcup U$ changes, when piece $i$ is resampled, only if no block between $i$ and $j$ decouples. This is also true if piece $i$ is a flat interval or $E_\Theta$. The size of the count in piece $i$ itself does not occur. So
$$
\operatorname{Var}T\le Cn\Bigl[P\bigl(\textstyle\bigcup U\setminus\bigcup I_a\bigr)+\frac1L\Bigr]+o(n). \tag{3.1}
$$
$C$ depends on the number of the $U$ only, and **not on $\Theta$**. The rate of the $o(n)$ may depend on $\Theta$. Light ends are treated as in [A], section 14.

### 3.2 The regular ends

By [T], Proposition 7, the number $m_{E}$ of bins with first observation in $E_\Theta$ has
$$
\operatorname{Var}m_E\le C\,\bigl(nP(E_\Theta)+1\bigr),\qquad C\text{ free of }\Theta. \tag{3.2}
$$
This proposition asks for regularity on the end only. Everything outside it is one piece about which nothing is assumed. It needs a fixed compact interval $K_i$ inside the end that no bin contains, off an event of probability $Cn^{-9}$. $f$ is $C^1$ there with $f'\ne0$, so [V, Lemma 5] gives this. The bins that start in the block that contains $\pm\Theta$ have a count of $L^2$ norm $O_\Theta(n^{1/3})$.

### 3.3 The flat intervals

By [V], section 7, Lemma 10 and items 1 to 5, in both models
$$
\frac{m^+_{S_k}}{\sqrt{np_k}}-\Phi(W|_{S_k})\to0\ \text{ in probability, in the iterated limits there,} \tag{3.3}
$$
with $\Phi$ a functional of the bridge of $W$ on $S_k$ whose limit is the local time at $0$ of a Brownian bridge, a Rayleigh variable. And $m^-_{S_k}\le3$. Lemma 10 is stated for a flat interval of any density: it uses that $f$ is not constant on a neighbourhood of an end of $S_k$, and nothing else outside. If the bins partition an interval that ends at an end of $S_k$, this end is a knot, and the lemma is easier. Squares are uniformly integrable by [V, Lemma 1].

### 3.4 The limit

**Poisson model.** $m^\pm=\sum_a\hat m_a+T+\sum_km^\pm_{S_k}+m_E+O(\text{terms of norm }o(\sqrt n))$.
The window counts $\hat m_a$ depend on the data in the windows, and the bridges in (3.3) on the data in the flat intervals. These are disjoint, so the two groups are independent. By [H1, section 6]
$$
n^{-1/2}\sum_a(\hat m_a-\mathbb E\hat m_a)\Rightarrow N\Bigl(0,\frac{v_L}L\lim P\bigl(\textstyle\bigcup I_a\bigr)\Bigr)
$$
with second moments. Let $n\to\infty$, then $L\to\infty$ and $G\uparrow$, then $\Theta\to\infty$. By (3.1) and (3.2) $T$ and $m_E$ contribute $O(\sqrt{\epsilon n})$ in $L^2$ with $\epsilon\to0$. The variance of the normal part tends to $vP(\bigcup U)=v\,P\{f'(X)\ne0\}$. The flat part gives $\sum\sqrt{p_k}R_k$. This is Theorem 2 in the Poisson model.

**Fixed $n$, some $U$ present.** Let $\mathcal K$ contain the counts $\nu_a$ of the windows, all data in the flat intervals, and $N$. Given $\mathcal K$ the $\hat m_a$ are independent with the laws of [H1, Lemma 5], the same in both models. By [H1, section 6] the conditional law of $n^{-1/2}\sum(\hat m_a-\mathbb E\hat m_a)$ tends to the normal law above, in probability. The limit does not depend on $\mathcal K$. **So this sum is asymptotically independent of the flat data.** Given $N=n$ the bridges on different flat intervals are independent, and (3.3) holds for fixed $n$ [V, section 7].
For $T$ cut at a density point $x_0$ of $G$, as in [A], section 7. Each side uses data of probability at most $1-c(x_0)$, so conditioning costs a constant factor. Flat intervals and $E_\Theta$ lie on one side of $x_0$ and are pieces there. For $m_E$ use [T], section 6, "Fixed $n$": one-sided problems, for each end separately.

**Fixed $n$, no $U$.** Then $f$ is a step density. [step-counts.md](step-counts.md) has this case for bins that partition the support, and [V, Theorem 1] for the line. $\blacksquare$

## 4. What is open

* All of $H^1[0,1]$ with $f'\ne0$ almost everywhere. See [variance-all.md](variance-all.md), sections 10 and 12.
* Unbounded tame densities. Poles at one end of the support are covered by [T] if they are regular and the rest satisfies (C). Poles inside the support are not covered. I expect that "bounded" can be dropped from Theorem 1.
* Densities with $f'=0$ on a set of positive probability without intervals: the limit has another form, see [cantor-densities.md](cantor-densities.md).
