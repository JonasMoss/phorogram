# The number of bins for tame densities

*By an AI agent. Written proof, given the results quoted below. [Refereed](../reviews/normal-limit-referee.md) by a second agent: correct after repairs. The repairs were reread and found correct. Section 2.3 was refereed in a second round, and its wording follows that report. **Theorem 1 is in Lean**, poles included, by the proof in section 5: [`normalLimit_tame`](../lean/TameBins/NormalAudit.lean). Theorem 2 for densities that are not in the class `Shape` and Proposition 3 are not in Lean. The word "bounded" was removed from Theorem 1 later, see [unbounded-densities.md](unbounded-densities.md), which has its own referee report.*

Puts together [variance-all.md](variance-all.md) = [A], [variance-tails.md](variance-tails.md) = [T], [variance-general.md](variance-general.md) = [V] and [variance-h1.md](variance-h1.md) = [H1].

## 1. The theorem

**Tame densities.** Fix an o-minimal expansion $\mathcal R$ of the field of real numbers. A density is *tame* if it is definable in $\mathcal R$. The standard choice is the Pfaffian closure of the real field with $\exp$ and all analytic functions on compact boxes. The theorem holds for every $\mathcal R$.

For example, $f$ is tame for the standard choice if it is given by a formula built in finitely many steps from arithmetic, real powers, $\exp$, $\log$, analytic functions restricted to a compact interval, integrals $\int_0^x$ of functions of one variable already built, and case distinctions by equations and inequalities between such functions. ($\sin$ on a bounded interval is allowed, $\sin$ on $\mathbb R$ is not.) Implicit functions and more are allowed too. [Section 2](#2-what-is-tame) has the references.

$m^-\le m^+$ are the least and the greatest number of occupied bins of the oracle histogram.

> **Theorem 1.** Let $X$ have a tame density $f$. Change $f$ at finitely many points so that it is right-continuous, and let $p_1,\dots,p_K$ be the probabilities of the maximal intervals on which $f$ is constant and positive, so that $P\{f'(X)=0\}=p_1+\dots+p_K$. Then
> $$\frac{m^--\mathbb Em^-}{\sqrt n}\Rightarrow\sigma G,\qquad \frac{m^+-\mathbb Em^+}{\sqrt n}\Rightarrow\sigma G+\sum_{k=1}^K\sqrt{p_k}\,\bigl(R_k-\sqrt{\pi/2}\bigr),\qquad \sigma^2=v\,P\{f'(X)\ne0\}.$$
> Here $G$ is standard normal, the $R_k$ are standard Rayleigh, all are independent, and $v>0$ is the same number for all $f$. The variances converge too:
> $$\frac{\operatorname{Var}m^-}n\to v\,P\{f'(X)\ne0\},\qquad \frac{\operatorname{Var}m^+}n\to v\,P\{f'(X)\ne0\}+\Bigl(2-\frac\pi2\Bigr)P\{f'(X)=0\}.$$

* **There are no exceptions, and no condition on the tails or on poles.** For bounded $f$ the proof is in this note. For unbounded $f$ it is in [unbounded-densities.md](unbounded-densities.md), refereed too. If $f\notin L^2$, the loss is $\int H^2-2\int Hf$. The support may be bounded, a half-line or the line. The bins may partition the smallest interval that contains the support, or a larger interval.
* The uniform density has $\sigma=0$ and one Rayleigh term. A step density has several. The normal density has only the normal term.
* If $f$ is constant on no interval, both limits are $N(0,v)$.
* **The gap.** If $\mathcal R$ is the standard choice, or if $f$ is bounded and $\mathbb E|X|^\delta<\infty$ for some $\delta>0$, then
$$\frac{m^+-m^-}{\sqrt n}\Rightarrow\sum_{k=1}^K\sqrt{p_k}\,R_k ,$$
jointly with the limit of $m^-$, and with the same $R_k$ independent of $G$. So on the scale $\sqrt n$ the number of bins is ambiguous on the flat pieces only. This has its own proof, [count-gap.md](count-gap.md).
* **Visible bins.** Under the same condition count only the bins that a plot shows, so that adjacent bins of equal height are one. This number is the same for all oracle histograms up to $o(\sqrt n)$, and
$$\frac{m^{\rm vis}-\mathbb Em^-}{\sqrt n}\Rightarrow\sigma G .$$
So the Rayleigh terms count invisible edges, and nothing else. (Corollary in [count-gap.md](count-gap.md), checked by a second agent.)
* **Without flat pieces** $m^+=m^-$ can still fail, but only by $o(\sqrt n)$ under the same condition. Symmetry does it for small $n$: symmetric triangles and quadratics close to uniform have ties with positive probability for even $n$ (Proposition 3 there, not refereed). [free-cuts.md](free-cuts.md) explains when this happens, with the Beta family as the example.

The proof uses only the shape of $f$, and gives this.

> **Theorem 2.** The conclusion of Theorem 1 holds for every bounded density $f$ on an interval $I$ such that $I$ is a finite union of intervals on each of which $f$ is convex or concave, and such that at each infinite end of $I$ one of these holds:
>
> * *light:* $\int_E|x|^\delta f<\infty$ for some $\delta>0$ and a neighbourhood $E$ of this end,
> * *regular:* near this end $f$ is $C^1$ and positive and $a\le|xf'(x)|/f(x)\le b$ with constants $0<a\le b$. (Then $f'$ has one sign there, and $f$ decreases towards the end, since it is integrable.)

If $f=0$ near an infinite end, it is light. "$f'(X)=0$" means that $X$ lies in an interval on which $f$ is constant. Changes of $f$ at finitely many points do not matter.

**Theorem 2 implies Theorem 1 for bounded $f$.** Let $f$ be tame and bounded.

* *Shape.* By the monotonicity theorem for o-minimal structures the line is a finite union of points and open intervals on each of which $f$ is $C^2$, and each of $f'$, $f''$ is either zero everywhere or has a constant sign. So $f$ is convex or concave on each. $\{f'=0\}$ is, up to finitely many points, the union of the finitely many intervals on which $f$ is constant.
* *Tails.* Let $f>0$ near $+\infty$. Then $f$ is decreasing there, since it is integrable and monotone. $g(x)=xf'(x)/f(x)$ is definable, so it has a limit $L\in[-\infty,0]$. If $L>-1$, then $f(x)\ge x^{-1+\epsilon}$ far out for some $\epsilon>0$, and $f$ is not integrable. So $L\le-1$. If $L=-\infty$, then $f(x)\le x^{-3}$ far out and the end is light. If $L$ is finite, the end is regular. $\square$

This is where tameness pays twice: it rules out Cantor sets and infinitely many wiggles, and it gives every tail one of the two shapes that the proofs can treat.

## 2. What is tame

*References.* The field of real numbers with $\exp$ and all analytic functions on compact boxes is o-minimal (van den Dries, Miller, *Israel J. Math.* 1994). Every o-minimal expansion of the real field has a larger one in which solutions of Pfaffian equations with definable $C^1$ coefficients are definable ([Speissegger, *The Pfaffian closure of an o-minimal structure*](https://arxiv.org/abs/math/9710220)). Antiderivatives are such solutions: $y'=g(x)$ with $g$ definable, which is $C^1$ off finitely many points. The monotonicity theorem is in van den Dries, *Tame topology and o-minimal structures*, 1998, chapter 3 and, with derivatives, chapter 7. At most the abstracts of these sources were opened. The rest is quoted from memory.

### 2.1 Examples

| Tame | Not tame, or not clear |
|---|---|
| Normal, logistic, Laplace, Cauchy, Student, Pareto, lognormal, Weibull, Gamma, Beta, uniform | $f\propto(2+\sin x)/(1+x^2)$ on $\mathbb R$: infinitely many wiggles |
| Skew normal $2\varphi(x)\Phi(ax)$ | A histogram-like density with infinitely many steps |
| Truncations, finite mixtures, powers and monotone changes of variable, all in the same $\mathcal R$ | Densities that are zero on a Cantor set, or have zero slope on one |
| Step densities, splines, tents, trigonometric densities on a bounded interval | Infinite mixtures and convolutions: not automatic |

**One structure for all.** $\mathcal R$ is fixed because there is no largest o-minimal expansion (Rolin, Speissegger and Wilkie, *J. Amer. Math. Soc.* 2003, abstract only). So for two densities that are tame in different structures the theorem says nothing about their mixture.

**Theorem 2 covers more.** $f\propto(2+\sin x)e^{-x^2}$ on $\mathbb R$ is not tame, since $\frac{f'}f+2x=\frac{\cos x}{2+\sin x}$ has infinitely many isolated zeros. But $f$ is monotone for $|x|\ge1$ and convex for $|x|>\frac32$, so Theorem 2 applies.

Weibull, Gamma and Beta densities with a pole are tame but not bounded. They are covered by [unbounded-densities.md](unbounded-densities.md).

### 2.2 Generic densities

* **$f'(X)\ne0$ almost surely** is the natural condition for $\operatorname{Var}m\sim vn$. It holds for most densities in each of the usual senses.
  * *Measure (prevalence).* Let $f$ and $\varphi$ be in the vector space $H^1[0,1]$, with $\varphi'\ne0$ almost everywhere, for example $\varphi(x)=x-\frac12$. Then $(f+t\varphi)'\ne0$ almost everywhere for all but countably many $t$. *Proof.* The sets $\{f'=-t\varphi'\}$ are disjoint up to null sets, so only countably many have positive measure. $\square$ So the exceptional $f$ form a shy set in the sense of [Hunt, Sauer and Yorke](https://arxiv.org/abs/math/9210220). (They are a Borel set by the next item.) $x-\frac12$ has mean zero, so the same holds in the plane $\int f=1$, in which the positive densities are an open set.
  * *Category.* The exceptional $f$ form a meagre set in $H^1[0,1]$ and in $C^k[0,1]$, $k\ge1$. *Proof.* If $f_j\to f$ and $|\{f_j'=0\}|\ge\epsilon$ for all $j$, pass to a subsequence with $f_j'\to f'$ almost everywhere. Almost every point that lies in infinitely many of the sets $\{f_j'=0\}$ has $f'=0$, and these points have measure at least $\epsilon$. So $\{f:|\{f'=0\}|\ge\epsilon\}$ is closed. By the first item its complement is dense. Take $\epsilon=\frac1j$. $\square$

  **But the limit theorem under this condition alone is open.** So "for a generic density in $H^1$" would be a conjecture, not a theorem. In the uniform topology the statement would even be doubtful: a generic continuous density is differentiable nowhere.
* **Generic in $C^2[0,1]$ is a theorem.** Let $f\in C^2[0,1]$ be positive. By Sard's theorem, for almost every $t$ the density $f+t(x-\frac12)$, as long as it is positive, has $f''\ne0$ at every zero of its derivative. So `count_clt_smooth` applies to it. These densities form an open and dense subset of the positive densities in $C^2[0,1]$. The limit theorem for them is in Lean. That they are generic is the written argument here. This version excludes the uniform, the steps, the Laplace density and all infinite intervals.

### 2.3 The theorem is pointwise in $f$

$v$ is the same for all $f$, but the convergence in law is not uniform, not even over linear densities. For $\operatorname{Var}m/n$ the same follows only if $v\ne2-\frac\pi2$, which is not proved.

> **Proposition 3.** Let $f_t(x)=1+t(x-\frac12)$ on $[0,1]$. There are $t_n\downarrow0$ such that for $f=f_{t_n}$ and both $m=m^\pm$
> $$\frac{m-\mathbb Em}{\sqrt n}\Rightarrow R-\sqrt{\pi/2},\qquad\frac{\operatorname{Var}m}n\to2-\frac\pi2 .$$
> For each fixed $t\in(0,2)$ the limit is $N(0,v)$.

*Proof.* Fix $n$, and couple the samples from $f_t$ so that they converge to a uniform sample as $t\to0$. For the uniform density the only optimal histogram is $H=1$, with $A(x)=x$. It meets the empirical distribution function at the points $\frac kn$ with exactly $k$ observations to the left. Almost surely none of these is an observation, and $m^+$ is the number of $k\in\{1,\dots,n\}$ for which this holds. Minimizers for $f_t$ have $A_t\to A$ uniformly, over all minimizers, because the class is closed. The number of occupied bins is the number of different values $k\in\{1,\dots,n\}$ of the left count at the knots. Let $\frac kn$ be one of the points above, $k<n$. $A_t-\frac kn$ changes sign near it, inside the gap, so there is a meeting with left count $k$. $f_t$ is strictly monotone, so by Lemma 1 of [cantor-densities.md](cantor-densities.md) this meeting is a knot or lies in an empty bin, whose ends are knots with left count $k$. The point $1$ is a knot with left count $n$. Knots are meetings, and for small $t$ all meetings are near the points $\frac kn$ above or near the ends. So no other values $k\ge1$ occur. So $m^\pm(f_t)\to m^+(1)$ almost surely. All counts are at most $n$, so law and moments converge too. Choose $t_n$ so small that they are within $\frac1n$, and use Theorem 1 for the uniform density. $\square$

## 3. Proof of Theorem 2

Constants $C$ do not depend on $n$. $U$ runs through the intervals of class $\mathcal K$ of [A], section 1, on which $f$ is strictly monotone, $S_1,\dots,S_K$ through the maximal flat intervals with $f>0$, and $T_1,T_2$ through at most two regular ends. A convex or concave function is constant on at most one interval inside a piece, up to its closure. So a piece splits into at most two intervals $U$ and one flat one. Intervals with $f=0$ hold no observations. No bin is charged to them, and they join the gaps.

### 3.1 The middle

Fix $\Theta$. At a regular end cut off the part $E_\Theta$ beyond $\pm\Theta$. The interval $U$ that contained it is cut at $\pm\Theta$. This is a bottom of $U$ with $f>0$ and $k>0$, in the words of [A], section 6.

**What [A] assumes outside one $U$.** Lemma 1 of [A] excludes bins that contain the top of $U$. It inserts knots inside $U$ and uses only $f\le F$. Lemma 2 allows any $f$ to the left of a block, and to the right the bin ends in $U$ by Lemma 1. Lemma 4 bounds the guards by the exponential inequality, and asks nothing of $f$ outside $U$ [A, section 5]. So **forced knots in $U$ do not see what $f$ is elsewhere**. It may be flat there, or a tail.

*Pieces for Efron and Stein.* Take the tame blocks and gaps of [A], section 6, but split each gap that meets a flat interval or some $E_\Theta$ into the parts in the sets $U$ and the part outside. This adds a bounded number of pieces. Let $m_U$ be the number of bins with first observation in $\bigcup U$, let $\hat m_a$ be the window counts, and $T=m_U-\sum_a\hat m_a$. In [A], Lemma 5, a count $m_j$ in $\bigcup U$ changes, when piece $i$ is resampled, only if no block between $i$ and $j$ decouples. This is also true if piece $i$ is a flat interval or $E_\Theta$. The size of the count in piece $i$ itself does not occur. So
$$
\operatorname{Var}T\le Cn\Bigl[P\bigl(\textstyle\bigcup U\setminus\bigcup I_a\bigr)+\frac1L\Bigr]+o(n). \tag{3.1}
$$
$C$ and the $o(n)$ may depend on $\Theta$, which is fixed here.

*Light ends* are treated as in [A], section 14. Theorem 4 there asks for a moment at both ends and for no flat interval, but its proof needs less. The moment enters only through $z_0$ and $k(z_0)$, for one end at a time. The bound $nP(B)\le C_0\log n$ for unbounded bins uses nothing about $f$. The left guard, which reaches into the end, is an event for $W$ in the time $V$ and does not see $f$.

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
with second moments. Let $n\to\infty$, then $L\to\infty$ and $G\uparrow$, then $\Theta\to\infty$. For fixed $\Theta$ the bound (3.1) divided by $n$ tends to $0$ in the first two limits. The bound (3.2) divided by $n$ is $CP(E_\Theta)$ in the limit and tends to $0$ in the third, because $C$ is free of $\Theta$. The variance of the normal part tends to $vP(\bigcup U)=v\,P\{f'(X)\ne0\}$. The flat part gives $\sum\sqrt{p_k}R_k$. This is Theorem 2 in the Poisson model.

**Fixed $n$, some $U$ present.** Let $\mathcal K$ contain the counts $\nu_a$ of the windows, all data in the flat intervals, and $N$. Given $\mathcal K$ the $\hat m_a$ are independent with the laws of [H1, Lemma 5], the same in both models. By [H1, section 6] the conditional law of $n^{-1/2}\sum(\hat m_a-\mathbb E\hat m_a)$ tends to the normal law above, in probability. The limit does not depend on $\mathcal K$. **So this sum is asymptotically independent of the flat data.** Given $N=n$ the bridges on different flat intervals are independent, and (3.3) holds for fixed $n$ [V, section 7].
For $T$ cut at a density point $x_0$ of $G$, as in [A], section 7. ($x_0$ is a density point of one set $G_0$, chosen first. All later $G$ contain $G_0$.) Each side uses data of probability at most $1-c(x_0)$, so conditioning costs a constant factor. Flat intervals and $E_\Theta$ lie on one side of $x_0$ and are pieces there. For $m_E$ use [T], section 6, "Fixed $n$": one-sided problems, for each end separately.

**Fixed $n$, no $U$.** There is no regular end, since $f'\ne0$ there. So almost surely all observations lie in $\bigcup S_k$, and $m^\pm=\sum_km^\pm_{S_k}$ exactly. (3.3) and [V, Lemma 1] hold for fixed $n$ directly. Given $N=n$ the scaled bridges of $W$ on the $S_k$ are independent in the limit. So $m^+/\sqrt n\Rightarrow\sum\sqrt{p_k}R_k$. Squares are uniformly integrable, so means and variances converge. And $m^-\le3K$. $\blacksquare$

## 4. What is open

* All of $H^1[0,1]$ with $f'\ne0$ almost everywhere. See [variance-all.md](variance-all.md), sections 10 and 12.
* The gap $m^+-m^-$ in o-minimal structures other than the standard one, if the density is not analytic near an end or a pole where $\int\sqrt{|f'|}=\infty$.
* Densities with $f'=0$ on a set of positive probability without intervals. The formula for the variance is wrong for some of them: [cantor-densities.md](cantor-densities.md) has a strictly increasing $f\in C^1[0,1]$ for which $\operatorname{Var}m/n$ tends to $v$ along one sequence and to $(1-p)v+p(2-\frac\pi2)$ along another, $p=P\{f'(X)=0\}$. The limit is normal along both.

## 5. The proof in Lean

`normalLimit` in [NormalLimitAll.lean](../lean/TameBins/NormalLimitAll.lean) proves the conclusion of Theorem 1 for the class `Shape`: off finitely many points $f$ is zero, constant, or $C^2$ with $f'\ne0$ and convex or concave, and $t|f'|/f$ has a limit at each end. Tame densities are in it (`tame_shape`). The proof has fewer cases than sections 2 and 3.

**Three kinds of pieces** (`RestSmall`). The line is cut into windows $[u_i,w_i]$ inside the curved pieces, the flat intervals $J_k$, and short arms at the ends of the curved pieces. For every $\varepsilon$ the count is the sum of the counts of the separate problems on the windows and on the $J_k$, up to a variable with variance at most $\varepsilon n$. The errors of the pieces are added in $L^2$, so no independence of the pieces is needed.

* *Windows* (`windowClose`). At distance $n^{-1/4}$ from $u$ and $w$ there are cuts, off an event of probability $o(n^{-1})$. A cut is a knot of every best histogram, by Theorem 5 of [gap-lean.md](gap-lean.md) and because every best histogram has knots near by. Between the cuts the best histogram is best for the window. The four short remaining intervals have $O(n^{5/12})$ bins in $L^2$. That all best histograms share some knots with probability tending to 1 would not be enough: on the bad event the error can be $n$.
* *Flat intervals.* [flat-rayleigh.md](flat-rayleigh.md).
* *Arms* (`Rest.armSmall`). [tame-variance-soft.md](tame-variance-soft.md).

**The limit in one window, with the data outside** (`Normal.window_normal`). Let $T$ be the count of a window with probability $q$. For all $t$ and all functions $|\Phi_n|\le1$ of the data outside of the window
$$\mathbb E\bigl[e^{it(T-\mathbb ET)/\sqrt n}\,\Phi_n\bigr]-e^{-vqt^2/2}\,\mathbb E\Phi_n\to0,\qquad \operatorname{Var}T/n\to vq .$$
*Idea.* An affine map takes the window to $[0,\frac12]$ and its density to a part of a density of [clt-lean.md](clt-lean.md). Use the Fourier inversion (8.2) there. In the Poisson model the data outside are independent, and they enter as a factor of absolute value at most 1. The covariance of $T$ and the sample size is $o(n)$, so the limit does not depend on the number of data outside.

**The sum** (`sum_lim`, `count_lim`). Take off one window after the other, with the other windows and the flat intervals in $\Phi_n$. So no joint limit theorem is needed. Second moments: if $S_n$ and $Y_n$ are nearly independent, $S_n\pm Y_n$ both have limits in law, second moments cannot fall below those of the limit, and by the parallelogram identity their sum converges. So both converge (`Lim.add`).
