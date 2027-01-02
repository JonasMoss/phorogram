# Learning the knots from the sample

*Written by an AI agent. Other AI agents refereed the proofs and found no wrong step that matters for a theorem. Their objections are worked in, but these repairs have not been reread. No human has read this. The literature check was a short search, so nothing here is claimed to be new.*

## The answer

The [oracle with hindsight](hindsight.md) picks the knots that are best for this very sample, and it knows $f$. Can a rule that sees only the sample do as well?

* **Yes, for one density at a time.** First make a *pilot*, a good estimate $g$ of $f$ with any method. Then take the spline that is closest to $g$, with its heights still from the sample. If the loss of the pilot is of smaller order than the oracle's, the rule loses nothing in the limit.
  Such pilots exist for every density in $H^s$ that is not a polynomial of degree below $s$. They also exist with jumps and kinks, unless $f$ is made of pieces of such polynomials. At a weak pole we need a little more elsewhere: a Hölder condition on $f^{(s)}$, with any exponent.
* **Only the derivative $f^{(s)}$ matters**: $f'$ for histograms, $f''$ for lines. The pilot may be wrong by any polynomial of degree below $s$, and it may be a bad estimate of $f$. It is enough that its derivative of order $s$ is consistent, at any speed, if the cells are not allowed to be too long. Between "good level, no derivative" and "good derivative, no level" there is a whole scale of conditions, one for each fractional order.
* **This one derivative cannot be avoided.** Take the sample and the spline of *any* rule that matches the oracle, also one that never computed a pilot. Given a compact set that contains $f^{(s)}$, one can read it off wherever it is not zero. And whoever has $f^{(s)}$ can, with one more step, beat the oracle's spline.
  So for smooth $f$ learned knots are for those who want a spline with few pieces for its own sake.
* **The knots should not be chosen by how well they fit the data.** With a price per piece, and the best price for the density, the loss was 4 to 8 times the oracle's for lines.
* **It takes many observations.** For separate lines and smooth $f$ the rule has 1.3 to 1.5 times the loss of the oracle at $n=10^5$, and 2 to 2.5 times at $n=10^3$. At a jump it is still 3 times at $n=10^6$.

| | Result | Status |
|:--|:--|:--|
| [Proposition 1](#1-stay-close-to-a-pilot) | The rule is as good as its pilot allows, for any set of candidates | Lean |
| [Theorem 2](#2-pilots-that-are-good-enough) | For $f\in H^s$ a cross-validated pilot matches the oracle | Paper |
| [Theorem 3](#2-pilots-that-are-good-enough) | With singular points, a pruned tree matches it, or comes within a power of $\log n$ | Paper |
| [Theorem 4](#3-only-the-derivative-of-order-s-matters) | What a pilot must know, from the level of $f$ to $f^{(s)}$ | Paper |
| [The limit on the cells](#3-only-the-derivative-of-order-s-matters) | It is needed, how tight it must be, and how the sample can choose it | Paper, the need in Lean for separate pieces |
| [Theorem 5](#4-a-rule-that-matches-the-oracle-knows-the-derivative) | A rule that matches the oracle knows $f^{(s)}$ | Paper |
| [Proposition 6](#5-the-pilot-is-better-than-the-spline) | Whoever can estimate $f^{(s)}$ can beat the spline | Lean |
| [Proposition 7](#6-rules-without-a-pilot) | Rules without a pilot have an implied one | Lean |
| [Theorem 8](#6-rules-without-a-pilot) | Such a rule can match the oracle | Paper, separate pieces |
| [Section 7](#7-how-it-goes-with-real-sample-sizes) | Finite samples | Simulation |

## Setting

The setting is that of [the entry on hindsight](hindsight.md#setting). Families of order $s$ are separate pieces and smooth splines, for $s\ge1$. $\hat g_V$ is the least squares fit in the space $V$, and $L(V)=\int(\hat g_V-f)^2$. $L_*$ is the infimum of $L$ over all finite sets of knots.
Singular points and their order $a$ are defined [here](knots.md#singular-points). $\|\cdot\|$ is the norm in $L^2[0,1]$, and $\log$ means at least $1$.

**The rule.** Let $g$ be a pilot, made from the same sample. Take knots $V$ such that
$$\|\hat g_V-g\|^2\le\inf_{V'}\|\hat g_{V'}-g\|^2+\tfrac1n .$$
Rational knots suffice, so we may take the first such $V$ in a fixed list. With candidate cuts on a grid, dynamic programming finds the exact minimum for separate pieces.

## 1. Stay close to a pilot

> **Proposition 1** (**Lean**, [`rule_loss`](../oracle/lean/SplineRule/Pilot.lean), and for the two families `rule_separate` and `rule_smooth`). *For every sample, every class of spaces $V$ and every $g\in L^2$, the rule has*
> $$\sqrt{L(V)}\le\sqrt{L_*}+2\|g-f\|+n^{-1/2},$$
> *where $L_*$ is the infimum over the same class.*

*Proof.* For each $V'$ in the class, $\|\hat g_V-f\|\le\|\hat g_V-g\|+\|g-f\|\le\|\hat g_{V'}-g\|+n^{-1/2}+\|g-f\|\le\|\hat g_{V'}-f\|+2\|g-f\|+n^{-1/2}$. $\square$

It does not matter that $g$ comes from the same sample, or how many candidates there are. For histograms there is also [`use_twice`](../oracle/lean/Survey/Attainment.lean) (**Lean**). Nothing in the argument is about histograms or splines.

**Consequence** (**Paper**). Square, take means and use Cauchy–Schwarz. If $\mathbb E\|g-f\|^2=o(\mathbb EL_*)$ and $n\,\mathbb EL_*\to\infty$, then $\mathbb EL(V)/\mathbb EL_*\to1$.

## 2. Pilots that are good enough

**For smooth densities: one order higher, equal cells.** Let $g_q$ be the least squares fit of order $s+1$ with separate pieces on $q$ equal cells. Choose $q$ among the powers of two up to $n$ by leave-one-out cross-validation in squared error.

> **Theorem 2** (**Paper**). *Let $f\in H^s$ be a density that is not a polynomial of degree below $s$. With this pilot the rule has $\mathbb EL(V)/\mathbb EL_*\to1$, for separate pieces and for smooth splines. So for separate pieces of any order, and for continuous lines,*
> $$n^{2s/(2s+1)}\,\mathbb EL(V)\to C^*J_s .$$

*Idea.* The best spline of order $s$ has squared bias of order $q^{-2s}$. With one degree more it is $o(q^{-2s})$ for each fixed $f\in H^s$, at the same order of noise. Cross-validation loses at most a factor and $O(\log n/n)$. ([Proof](#proof-of-theorem-2))

**With singular points: a pruned tree.** Equal cells lose the rate there, and so does a pilot on equal cells. The pilot must find the place. Take a dyadic tree: cut $[0,1]$ in halves, then some of the halves, and so on.
In each leaf fit a polynomial of degree $s$. Choose the tree $T$ that minimizes $-\|\hat g_T\|^2$ plus a price for the leaves. There are two versions, with a large constant $\kappa$ that depends on $s$ only. $N_I$ is the number of observations in $I$.

* *Flat price*, for bounded densities: $\kappa\hat M/n$ per leaf. The leaves have length at least $h_0$, a power of two between $\frac{\log^2n}n$ and $\frac{2\log^2n}n$, and $\hat M$ is the largest $N_I/(nh_0)$ over the cells of this length.
* *Local price*, for poles: $\kappa\frac{\log n}{n|I|}\bigl(\frac{N_I}n+\frac{\log n}n\bigr)$ for the leaf $I$, which has length at least $n^{-2}$. This is $\log n$ times the noise of the leaf.

> **Theorem 3** (**Paper**). *Let $f$ be a density with finitely many singular points, in $H^s$ away from them, and let $f^{(s)}$, taken away from them, not be zero almost everywhere. For both families:*
>
> 1. ***Bounded.*** *If all orders are $a\ge0$, so jumps, kinks and zeros, the flat price gives $\mathbb EL(V)/\mathbb EL_*\to1$.*
> 2. ***Weak pole.*** *Let there be one singular point $x_0$, of order $-\frac1{2s+2}\le a<0$. Assume that for some $\alpha\in(0,1]$*
> $$|f^{(s)}(x)-f^{(s)}(y)|\le C\,|x-y|^\alpha\,|x-x_0|^{a-s-\alpha}\qquad\text{if }|x-y|\le\tfrac12|x-x_0|. \tag{2}$$
> *Then the local price gives $\mathbb EL(V)/\mathbb EL_*\to1$.*
> 3. ***Steep pole.*** *If (2) holds and instead $-\frac12<a<-\frac1{2s+2}$, it gives $\mathbb EL(V)\le C'(\log n)^{\frac{1+2a}{1+a}}\,\mathbb EL_*$.*

*Idea.* The tree needs about $\log n$ leaves to close in on a singular point. Elsewhere it gains from the extra degree, as before. There are only $4^m$ dyadic trees with $m$ leaves, so a flat price without $\log n$ stops the noise. With the local price there is a loss of a power of $\log n$, but the pilot is ahead by a power of $n$, or at $a=-\frac1{2s+2}$ by a power of $\log n$.
At a steep pole the loss comes from the pole itself, where a higher degree does not help. So there the pilot is no longer ahead. ([Proof](#proof-of-theorem-3))

* **The dividing line** $a=-\frac1{2s+2}$ is where $J_s$ becomes infinite. Above it the limit is again $C^*J_s$ for separate pieces and continuous lines, with one singular point, by [Theorem 2 on hindsight](hindsight.md#2-the-limit).
* **One density at a time.** How large $n$ must be depends on $f$. For histograms no rule can do this uniformly over densities with bounded slope ([Lean](../oracle/entries/attainment.md)). That the same holds for $s\ge2$ is a **Conjecture**.

**Do we need fractional splines for the pilot?** No. Theorem 2 and part 1 of Theorem 3 ask for no smoothness beyond what the oracle needs. In part 2 a Hölder exponent $\alpha$ is enough, as small as we like. And polynomials of degree $s$ already use every smoothness between $s$ and $s+1$, whole or fractional: on a cell of length $u$ their error is of order $u^{s+\alpha}$.
A pilot made of splines of fractional degree would work too, but it gains nothing in order.

**With few pieces.** Suppose one wants at most $K$ knots, with $K\to\infty$ but $K=o(n^{1/(2s+1)})$, and $f\in H^s$ is as in Theorem 2. Then the loss of the best choice is at least of order $K^{-2s}$, from the bias alone ([Lemma 2](knots.md#three-lemmas)).
An ordinary spline of the *same* order with about $n^{1/(2s+1)}$ equal cells has the smaller order $n^{-2s/(2s+1)}$, and can be the pilot. So matching the oracle with few pieces needs no higher degree (**Paper**, from Proposition 1).

## 3. Only the derivative of order s matters

**One identity.** Let $R=F_n-\hat g_V\,dx$ be what the fit leaves over, as a signed measure, and integrate it $s$ times:
$$G_V(x)=\int_0^x\frac{(x-y)^{s-1}}{(s-1)!}\,R(dy).$$

> **Lemma 1** (**Lean**, [`gap_zeros`, `loss_eq_crit`](../oracle/lean/SplineRule/Parts.lean), for $s\ge1$ and observations in $[0,1)$). *For both families $G_V$ is zero at all knots and, with its first $s-1$ derivatives, at $0$ and $1$. For $g\in H^s$*
> $$\|\hat g_V-g\|^2=\underbrace{\|\hat g_V\|^2+2(-1)^s\int G_V\,g^{(s)}}_{=:\,K_{g^{(s)}}(V)}+\text{terms without }V .$$

*Proof.* $R$ is orthogonal to $V$. The polynomials of degree below $s$ are in $V$, which gives the zeros at $1$. So is $y\mapsto(z-y)_+^{s-1}$ for a knot $z$, which gives $G_V(z)=0$. Integrate $\int g\,dR$ by parts $s$ times. $\square$

So a pilot acts on the choice of knots through $g^{(s)}$ alone. For lines this is $g''$. The pilot $g$ and the pilot $g+p$ with a polynomial $p$ of degree below $s$ choose the same knots, so neither the level nor the lower derivatives have to be right (**Lean**, [`closest_iff_crit`, `closest_add_poly`](../oracle/lean/SplineRule/Parts.lean)). For $s=1$ this is the [slope rule for histograms](../oracle/notes/knot-density-slope.md).

**How good must it be?** The error $e=g-f$ may be large if it is nearly a polynomial of degree below $s$ over the length of a cell. To measure this, let
$$\kappa_w(e)=\inf_{u\in H^s}\bigl\{w^s\|u^{(s)}\|+\|e-u\|\bigr\}.$$
Fix $\beta_n\to\infty$ with $w=\beta_nn^{-1/(2s+1)}\to0$, and let $\mathcal V_w$ be the spaces of the family whose cells have length at most $w$.

> **Theorem 4** (**Paper**). *Let the family and $f$ be as in [Theorem 2 on hindsight](hindsight.md#2-the-limit). Let $g\in L^2$ be made from the sample, and let $V\in\mathcal V_w$ have $\|\hat g_V-g\|^2\le\inf_{\mathcal V_w}\|\hat g_{V'}-g\|^2+o(n^{-2s/(2s+1)})$. If*
> $$n^{\frac{2s}{2s+1}}\,\mathbb E\,\kappa_w(g-f)^2\to0,\qquad\text{then}\qquad n^{\frac{2s}{2s+1}}\,\mathbb EL(V)\to C^*J_s .$$

*Idea.* Where the error is smooth use Lemma 1, where it is small use the triangle inequality. For cells of length at most $w$ the function $G_V$ is small for all $V$ at once. ([Proof](#proof-of-theorem-4))

> **Corollary (one condition for each fractional order).** *Let $0\le\sigma\le s$. It is enough that*
> $$\beta_n^{2\sigma}\,n^{\frac{2(s-\sigma)}{2s+1}}\;\mathbb E\inf_p\|g-f-p\|_{H^\sigma}^2\to0,$$
> *where $p$ runs over the polynomials of degree below $s$.*

This is the interpolation inequality $\kappa_w(e)\le Cw^\sigma\|e\|_{H^\sigma}$. For $f\in H^s$ the scale is as follows. With a singular point of order $a$ only $\sigma<a+\frac12$ is of use, since for larger $\sigma$ the pilot would have to contain the very same singular term.

| | What the pilot must get right | How fast |
|:--|:--|:--|
| $\sigma=0$ | The level of $f$, up to $p$ | Faster than the oracle, $o(n^{-2s/(2s+1)})$ |
| $0<\sigma<s$ | A fractional derivative of order $\sigma$ | $o(n^{-2(s-\sigma)/(2s+1)})$, up to $\beta_n$ |
| $\sigma=s$ | $f^{(s)}$ | Any speed, if $\beta_n$ grows slowly enough |

**A poor pilot can be good enough.** Take the smooth spline of order $s+1$ on $q$ equal cells, with $q$ about $\log n$. For $f\in H^s$ its derivative of order $s$ converges to $f^{(s)}$ in $L^2$. So it gives the oracle's constant if $\beta_n$ grows slowly. But its own loss is usually only a power of $1/\log n$, far worse than that of the spline it helps to choose.

**The limit on the cells** (**Paper**, if we do not say otherwise, with proofs in [a note of its own](explore/learning/cap.md)). Write $\delta=\|g^{(s)}-f^{(s)}\|$.

* *It is needed for every $s$.* Let $f$ be a polynomial of degree $s$, and let the pilot have $g^{(s)}=0$ on a stretch of length $\eta$ at an end of $[0,1]$ and be right elsewhere. Without a limit, all best choices of knots have a loss of order at least $\eta^{2s+1}$. This holds for every sample with separate pieces, and with probability tending to one for smooth splines if $\eta^{2s+1}n^{2s/(2s+1)}\to\infty$. For separate pieces of every order this is in **Lean** ([`flat_loss`, `limit_needed`](../oracle/lean/SplineRule/CapNeeded.lean)).
* *The condition $\beta_n^s\delta\to0$ is exact* for $\beta_n\le n^{1/(2s+1)^2}$, for separate pieces and continuous lines. If $\beta_n^s\delta_n$ does not tend to zero, some pilot with error at most $\delta_n$ misses the oracle's constant. So no limit that depends on $n$ alone serves all consistent pilots.
* *Sometimes no limit is needed:* for separate pieces if $f^{(s)}$ has one sign, $|f^{(s)}|$ lies between two positive constants, and $\delta=o(n^{-s/(2s+1)^2})$.
* *The sample can choose it.* Compare $g$ with a second pilot that has a good level, and take the largest $\beta$ for which they agree well enough. Then every pilot with $\mathbb E\delta^2\to0$ gives the oracle's constant, for separate pieces and continuous lines. But the second pilot alone would do too.

## 4. A rule that matches the oracle knows the derivative

Is there a way around $f^{(s)}$? For a fixed $f$ one can always estimate it, so "if a good rule exists then $f^{(s)}$ can be estimated" says nothing. The question is about the spline that the rule returns.

Let $E_\sigma(V)=K_\sigma(V)-\inf K_\sigma$ for $\sigma\in L^2$, with the infimum over all cuts. It is computed from the sample, and it says how far $V$ is from the best choice if the derivative were $\sigma$. By Lemma 1, $E_{f^{(s)}}(V)=L(V)-L_*$.

> **Theorem 5** (**Paper**, both families, any order $s\ge1$). *Let $f\in H^s$ be a density and $\mathcal K\subset L^2[0,1]$ compact. For all $\delta,\eta>0$ there is a $c>0$ such that with probability tending to one the following holds for all $V$ in the family and all $\sigma\in\mathcal K$:*
> $$|\{f^{(s)}\ne0,\ |\sigma-f^{(s)}|\ge\delta\}|\ge\eta\quad\Longrightarrow\quad E_{f^{(s)}}(V)+E_\sigma(V)\ge c\,n^{-\frac{2s}{2s+1}}.$$
> *The same holds for $V\in\mathcal V_w$ with both infima over $\mathcal V_w$, if $wn^{1/(2s+1)}\to\infty$.*

So no cuts are nearly best for $f^{(s)}$ and for a wrong derivative too. Call a rule *sharp* if $n^{2s/(2s+1)}(L(V)-L_*)\to0$ in probability.

> **Corollary.** *Let $V_n$ come from a sharp rule, whatever it computes, and let $f^{(s)}\in\mathcal K$.*
>
> 1. *Let $\hat\sigma_n\in\mathcal K$ minimize $\sigma\mapsto E_\sigma(V_n)$, up to $o(n^{-2s/(2s+1)})$. Then $\hat\sigma_n\to f^{(s)}$ in measure on $\{f^{(s)}\ne0\}$, in probability.*
> 2. *If the rule fits to a pilot with derivative $\hat\sigma_n\in\mathcal K$, so that $n^{2s/(2s+1)}E_{\hat\sigma_n}(V_n)\to0$ in probability, with the infimum over all cuts or over $\mathcal V_w$ as above and $V_n\in\mathcal V_w$, then $\hat\sigma_n$ converges in the same sense.*
> 3. *If $f^{(s)}\ne0$ almost everywhere, the convergence is in $L^2$.*

*Proof.* In 1, $E_{\hat\sigma_n}(V_n)\le E_{f^{(s)}}(V_n)+o(n^{-2s/(2s+1)})$, and the right side is $o(n^{-2s/(2s+1)})$ in probability. So both terms in Theorem 5 are too small unless $\hat\sigma_n$ is close to $f^{(s)}$. The same for 2. On a compact set convergence in measure gives convergence in $L^2$. $\square$

*Idea of Theorem 5.* In a short window the noise may by chance swing between two curves, one with derivative $f^{(s)}$ and one with derivative $\sigma$. Some cuts then give a fit close to the first curve, and others a fit close to the second. No fit is close to both, so each choice is wrong for one of them. Such windows are rare, but they are a fixed share of all windows. ([Proof](#proof-of-theorem-5))

* **For $s=1$** this is in **Lean** ([`slope_needed`](../oracle/lean/SlopeNeeded/Compact.lean), [`slope_iff`](../oracle/lean/SlopeNeeded/Iff.lean), [`hindsight`](../oracle/lean/SlopeNeeded/Rules.lean)). The proof here is the same, with moments up to degree $s-1$ in place of masses.
* **Only $f^{(s)}$.** Nothing is learned about the lower derivatives, by Lemma 1. Where $f^{(s)}=0$ the theorem says nothing.
* **The compact set is needed.** Without it a choice of pieces can be its own pilot: a steep function that is close to $\hat g_V$ makes $V$ best, and tells nothing about $f$.
* **Smooth splines**, $s\ge2$. There a change of knots in one window changes the fit everywhere. So first put a full break on each side of the window. Its effect dies off geometrically in the number of knots, so its price does not depend on the length of the window, while the gain grows with it. The [proof](explore/learning/smooth-splines.md) has a note of its own.

**How wrong may the derivative be?** **Simulation** in the [local model](hindsight.md#2-the-limit): the pieces are chosen for $t f^{(s)}$ in place of $f^{(s)}$. The entry is the extra loss as a share of the oracle's. Cells are at most 12 natural lengths ([numbers](sim/learning/wrong.txt), [code](sim/learning/wrong.cpp)).

| $t$ | 0.5 | 0.75 | 0.9 | 1.1 | 1.25 | 1.5 | 2 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Histogram | 22 | 0.95 | 0.11 | 0.07 | 0.28 | 0.59 | 0.97 |
| Separate lines | 46 | 0.44 | 0.05 | 0.03 | 0.09 | 0.19 | 0.29 |

Lines forgive more than histograms, and too much curvature is better than too little. At $t\le\frac12$ there is a collapse. Without noise the criterion is $(1-2t)\|P\tau\|^2$ with $\tau=x^s/s!$. So for $t<\frac12$ fewer pieces always look better, and at $t=\frac12$ all cuts tie and the noise decides. Only the limit on the cells stops this.

## 5. The pilot is better than the spline

In Theorems 2 and 3, apart from steep poles, $\mathbb E\|g-f\|^2=o(\mathbb EL_*)$. So the estimate we started from is better than the one we end with. By Theorem 4 we could start from something weaker. But whatever finds $f^{(s)}$ can be improved by one step.

> **Proposition 6** (**Lean**, [`oneStep_rate`](../oracle/lean/SplineRule/OneStepMean.lean)). *Let $f\in H^s$ be a density, and let $g\in H^s$ be made from the sample, with $\mathbb E\|g^{(s)}-f^{(s)}\|^2\to0$. Let $P_K$ be the projection on separate pieces of order $s$ on $K$ equal cells, and $\hat g_K$ the least squares fit there. Then there are $K_n$ such that*
> $$h=g+\hat g_{K_n}-P_{K_n}g\qquad\text{has}\qquad n^{\frac{2s}{2s+1}}\,\mathbb E\|h-f\|^2\to0 .$$
> *If $f$ is not a polynomial of degree below $s$, then also $\mathbb E\|h-f\|^2/\mathbb EL_*\to0$, for both families* ([`oneStep_beats`](../oracle/lean/SplineRule/Lower.lean)).

*Proof.* With the noise $\xi$ we have $\hat g_K-P_Kf=P_K\xi$, so $h-f=(I-P_K)(g-f)+P_K\xi$, and the two parts are orthogonal. The first has squared norm at most $K^{-2s}\|g^{(s)}-f^{(s)}\|^2$. The second has mean square at most $s^2K/n$, since $v(x)^2\le s^2K\int v^2$ for all separate pieces $v$ on these cells. So for all $n$ and $K$ ([`oneStep_mean`](../oracle/lean/SplineRule/OneStepMean.lean))
$$\mathbb E\|h-f\|^2\le K^{-2s}\,\mathbb E\|g^{(s)}-f^{(s)}\|^2+\frac{s^2K}n .$$
Take $K_n=\varepsilon_nn^{1/(2s+1)}$, rounded up, with $\varepsilon_n\to0$ so slowly that $\varepsilon_n^{-2s}\,\mathbb E\|g^{(s)}-f^{(s)}\|^2\to0$. For the last part, $\mathbb EL_*\ge cn^{-2s/(2s+1)}$ by [Theorem 1 (a) on hindsight](hindsight.md#1-the-rate-does-not-change). $\square$

So $h$ beats the best spline of order $s$ for the sample, with one linear step and no search for knots. The choice of $K_n$ needs a bound on the speed at which $g^{(s)}$ converges.

**Together with Theorem 5: behind every sharp rule there is something better.** Let $f^{(s)}\ne0$ almost everywhere and $f^{(s)}\in\mathcal K$. Take the spline of any sharp rule, read off $\hat\sigma_n$ as in the corollary, and integrate it $s$ times to get $g$. Since $\mathcal K$ is bounded, $\mathbb E\|\hat\sigma_n-f^{(s)}\|^2\to0$, and Proposition 6 applies (**Paper**). One has to know $\mathcal K$ for this, and for $K_n$ a bound on the speed of $\hat\sigma_n$.

**When is it still worth learning the knots?**

* **Few pieces are wanted** for their own sake: to describe $f$, to store it, or to say where it bends.
* **Steep poles.** There the rule has the oracle's rate, up to a power of $\log n$, and a higher degree does not improve it.
* **Jumps, at moderate $n$.** In the simulation below the spline does better than its tree at the jump for large $n$, since its cuts need not be dyadic. With the equal-cell pilot and smooth $f$ it never does.

## 6. Rules without a pilot

Theorem 5 says that a sharp rule acts as if it had a pilot. Here is a kind of rule that has none, and where one can see the implied one. Let $Q$ be a projection on smoother functions, for example the polynomials of degree $s$ on $m$ equal blocks. Score a spline by its own smooth part:
$$S(V)=\|\hat g_V\|^2-(1+\epsilon)\|Q\hat g_V\|^2=\|\hat g_V-Q\hat g_V\|^2-\epsilon\|Q\hat g_V\|^2 .$$
So the spline should stay close to its own smooth part, and the last term keeps it from being flat.

> **Proposition 7** (**Lean**, [`implied_pilot`](../oracle/lean/SplineRule/Pilot.lean)). *Let $Q$ be an orthogonal projection, $\epsilon>-1$, and let $V$ minimize $S$ over some class. Then $V$ is the member of the class that is closest to the pilot $g=(1+\epsilon)Q\hat g_V$.*

*Proof.* Let $q=Q\hat g_V$. For $V'$ in the class $\|Q\hat g_{V'}\|^2\ge2\int\hat g_{V'}q-\|q\|^2$, with equality at $V$. So $U(V')=\|\hat g_{V'}\|^2-2(1+\epsilon)\int\hat g_{V'}q+(1+\epsilon)\|q\|^2\ge S(V')\ge S(V)=U(V)$. And $U(V')=\|\hat g_{V'}-(1+\epsilon)q\|^2$ up to a constant. $\square$

The converse fails: a spline can be closest to its own implied pilot without minimizing $S$. The rule can be sharp only if the implied derivative is right, and this forces $\epsilon\to0$.

*Proof of the last claim* (**Paper**), for separate pieces with a cut at each block end, bounded $\epsilon$, $f\in H^s$ not a polynomial of degree below $s$, and $m\to\infty$ with $m=o(n^{1/(2s+1)})$. On the blocks $\|(Q\hat g_V-Qf)^{(s)}\|\le Cm^s\|\hat g_V-f\|$, which tends to zero in probability for a sharp rule. And $(Qf)^{(s)}\to f^{(s)}$. So the implied derivative $\hat\sigma$ satisfies $\hat\sigma-(1+\epsilon)f^{(s)}\to0$, and it is tight in $L^2$. The rule is best for $\hat\sigma$ among the cuts that include the block ends. Theorem 5 holds for this class too: only a vanishing share of the windows in its proof contains a block end, and we leave those out. So by the corollary $\hat\sigma$ tends to $f^{(s)}$ where this is not zero. So $\epsilon\to0$. $\square$

> **Theorem 8** (**Paper**, separate pieces of any order $s\ge1$). *Let $f\in H^s$ be a density, $Q$ the projection on polynomials of degree $s$ on $m$ equal blocks of length close to $\beta n^{-1/(2s+1)}$, and let $V$ minimize $S$ over all cuts that contain the block ends, up to $\frac1n$. Then*
> $$\lim_{\epsilon\to0}\,\limsup_{\beta\to\infty}\,\limsup_{n\to\infty}\;n^{\frac{2s}{2s+1}}\,\mathbb E\bigl(L(V)-L_*\bigr)=0 .$$

So there are $\beta_n\to\infty$ and $\epsilon_n\to0$ for which a rule without a pilot matches the oracle. They may depend on $f$. If $f^{(s)}$ is Hölder continuous and $|\{0<|f^{(s)}|\le\lambda\}|\le C\lambda^\varrho$ for some $\varrho>0$, then $\beta_n=\log n$ and $\epsilon_n=1/\log\log n$ will do.

*Idea.* On most blocks the cells are much shorter than the block, and then the implied derivative is right. A block that is left flat gains at most a multiple of the noise, and loses $\epsilon$ times a large number unless $f^{(s)}$ is small there. Such blocks are rare, or $f^{(s)}$ is nearly zero on them and being flat does no harm. The [proof](explore/learning/no-pilot.md#2-the-conjectured-rule) has a note of its own.

* **Prescribed cuts in place of $\epsilon$.** One can take $\epsilon=0$ and cut each block in $t$ equal parts first, with $t\to\infty$ slowly. This is sharp too, also if the sample chooses $m$ and $t$, and then for all $f\in H^s$ ([Theorem 1 there](explore/learning/no-pilot.md#1-prescribed-cuts-inside-the-blocks), **Paper**). But choosing $m$ amounts to cross-validating an explicit pilot that would be good enough by itself.
* **Continuous lines** are covered if the cells have a limited length and $Q$ is a projection on smooth splines of order $s+1$ ([Theorem 3 there](explore/learning/no-pilot.md#3-a-cap-on-the-cells-also-for-smooth-splines), **Paper**).
* **Histograms** have [more rules of this kind](../oracle/entries/attainment.md#6-other-ways-to-attain-the-risk).

**Simulation.** Mean loss divided by the oracle's, with a cut at each end of a block. *True* takes the derivative for each block from $f$, *explicit* from the sample, and *own* has no pilot and $\epsilon=0.2$. Each has the best number of blocks for that row, found with $f$ known, so a real rule does worse ([numbers](sim/learning/implicit.txt), [code](sim/learning/implicit.cpp)).

| | $n$ | Histogram: true | explicit | own | Lines: true | explicit | own |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Beta(4,4) | $10^3$ | 1.77 | 2.05 | 1.90 | 2.22 | 2.63 | 2.77 |
|  | $10^4$ | 1.48 | 1.72 | 1.65 | 1.78 | 1.85 | 1.90 |
|  | $10^5$ | 1.25 | 1.40 | 1.44 | 1.61 | 1.62 | 1.65 |
|  | $10^6$ | 1.17 | 1.21 | 1.28 | 1.48 | 1.49 | 1.53 |
| Two peaks | $10^3$ | 1.64 | 1.98 | 2.10 | 2.07 | 2.50 | 2.67 |
|  | $10^4$ | 1.58 | 1.66 | 1.59 | 2.38 | 2.53 | 2.52 |
|  | $10^5$ | 1.51 | 1.56 | 1.46 | 2.22 | 2.77 | 2.74 |
|  | $10^6$ | 1.65 | 1.67 | 1.39 | 1.98 | 2.38 | 2.49 |

* **The rule without a pilot is about as good as the one with a pilot by blocks**, at $\epsilon=0.2$.
* **Small $\epsilon$ is risky.** With $\epsilon=0.05$ the loss is often much larger, for the histogram and two peaks 2.3 to 5 times the oracle's. Then a block may be left flat. So $\epsilon$ must go to zero slowly.
* **Mostly both are worse than the two-step rule** with a cross-validated pilot, but not for Beta$(4,4)$ with few observations. They pay for one number per block and for the forced cuts, as the column *true* shows. The number of blocks was at most 30, and this limit was reached for two peaks.

## 7. How it goes with real sample sizes

**Simulation.** Separate lines. The entry is mean loss divided by the mean loss of the oracle, for the same samples. Cuts are on a grid of 400 to 1200 places. The number of samples is 300, 200, 100 and 20 for the four sizes, and the standard errors are mostly 3 to 10 percent, but up to 15 percent for the tree at $n=10^6$, and 24 percent for the tree pilot at the kink with $n=10^5$, where one bad sample decides ([all numbers](sim/learning/table.txt), [code](sim/learning/learn.cpp)).

| Density | $n$ | Best knots before the data, $f$ known | Equal-cell pilot | Rule with it | Tree pilot | Rule with it | Best fit with a price |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Beta(4,4) | $10^3$ | 2.51 | 2.35 | 2.52 | 5.13 | 5.04 | 7.58 |
|  | $10^4$ | 2.26 | 1.76 | 1.87 | 2.33 | 2.51 | 7.10 |
|  | $10^5$ | 2.08 | 1.05 | 1.27 | 2.06 | 1.92 | 5.87 |
|  | $10^6$ | 2.11 | 0.84 | 1.14 | 1.60 | 1.73 | 5.82 |
| Two peaks | $10^3$ | 1.72 | 1.92 | 2.05 | 2.95 | 2.81 | 5.51 |
|  | $10^4$ | 1.94 | 1.29 | 1.60 | 2.98 | 2.85 | 5.16 |
|  | $10^5$ | 1.94 | 1.41 | 1.53 | 2.01 | 2.09 | 5.02 |
|  | $10^6$ | 1.96 | 1.21 | 1.42 | 2.04 | 1.98 | 5.01 |
| Kink | $10^3$ | 2.19 | 2.97 | 2.94 | 1.95 | 2.10 | 5.83 |
|  | $10^4$ | 2.14 | 2.78 | 2.75 | 2.08 | 1.99 | 6.21 |
|  | $10^5$ | 2.06 | 2.69 | 2.67 | 1.87 | 1.58 | 5.34 |
|  | $10^6$ | 1.96 | 2.62 | 2.53 | 1.34 | 1.38 | 5.36 |
| Jump | $10^3$ | 1.72 | 6.40 | 6.58 | 6.93 | 6.62 | 3.75 |
|  | $10^4$ | 1.68 | 12.0 | 12.4 | 6.05 | 6.02 | 4.23 |
|  | $10^5$ | 1.80 | 24.9 | 26.1 | 5.46 | 4.49 | 4.80 |
|  | $10^6$ | 1.82 | 43.5 | 46.9 | 4.83 | 3.04 | 4.69 |

* **Two smooth densities:** Beta$(4,4)$, and a mixture of a wide and a narrow normal. *Kink* is $e^{-4|x-1/2|}$, and *jump* is a wave that drops to a third at $0.4$.
* **The equal-cell pilot** is a smooth spline of order $3$, cross-validated. **The tree** is dyadic with quadratics in the leaves, and the price is 3 times the estimated noise of a leaf. This is a practical version without the logarithm, and not one of the trees of Theorem 3.
* **The last column** is least squares with a price per piece. It is the better of two kinds of price, one equal for all pieces and one in proportion to the noise, each at the best of seven levels *for that density and $n$*. So a real rule does worse.

**What it shows.**

* **The rule is about as good as its pilot until the pilot overtakes the oracle.** Then it stays above $1$ and falls slowly. The tree at the jump is the exception.
* **Learning beats the best fixed knots** from about $n=10^4$ if the pilot suits the density, but not yet at the jump. At $n=10^3$ it is at best a tie with someone who knows $f$ but not the sample.
* **The equal-cell pilot fails at the jump**, as it must: the ratio grows from 7 to 47. At the kink it loses only the factor $n^{1/20}$ in rate, which one cannot see here.
* **The tree mends this, but late.** At the jump the rule improves on its tree at $n=10^6$, since its cuts need not be dyadic.
* **For histograms** the picture is the same and the gains come sooner: 1.03 to 1.12 with the equal-cell pilot at $n=10^6$ for the first three densities.

**Why fitting with a price does badly.** The search over all places for a cut finds chance clusters. To stop it, the price must grow like $\log n$, and then there are too few pieces. For histograms this is a theorem in Lean, with the [critical price](../oracle/entries/width-and-price.md).
For $s\ge2$ we have a [heuristic](explore/transfer.md#critical-price-per-knot) only: a critical price of the same kind, where the loss changes by the factor $2s+1$ (**Conjecture**).

## Proofs

Write $r=s+1$ for the order of the pilots. On an interval $I$ the normalized Legendre polynomials $\phi_0,\dots,\phi_{r-1}$ satisfy $\phi_k^2\le(2k+1)/|I|$, so $\sum_k\phi_k^2\le r^2/|I|$.

### Proof of Theorem 2

*Bias.* On a cell of length $h=1/q$ there is a polynomial of degree $s$ whose squared distance to $f$ is at most $Ch^{2s}\int_I(f^{(s)}-m_I)^2$, with $m_I$ the mean of $f^{(s)}$ on $I$. The sum over cells is $\omega_q\,q^{-2s}$, where $\omega_q\to0$, since step functions are dense in $L^2$.

*Noise.* It is at most $r^2q/n$ in mean.

*Cross-validation.* The projection on the pieces has norm $1$ and a kernel $K$ with $\int K(x,t)^2dx=K(t,t)\le r^2q$. For such kernels the selected estimate has risk at most $4$ times that of any candidate, plus $C/n$ times the number of candidates, with $C$ depending on $f$ and $r$ only.
This is in **Lean** ([`cv_risk`](../oracle/lean/GeneralPilot/CV.lean)) for densities in $H^1$, and $H^s\subset H^1$. There are at most $1+\log_2n$ candidates.

*Together.* $\mathbb E\|g-f\|^2\le4(\omega_qq^{-2s}+r^2q/n)+C\log n/n$ for each power of two $q\le n$. Take $q$ of order $\eta_nn^{1/(2s+1)}$ with $\eta_n\to0$ so slowly that $\omega_q\eta_n^{-2s}\to0$. So $\mathbb E\|g-f\|^2=o(n^{-2s/(2s+1)})$.
By [Theorem 1 on hindsight](hindsight.md#1-the-rate-does-not-change), $\mathbb EL_*$ has the order $n^{-2s/(2s+1)}$. Proposition 1 gives the ratio, and [Theorem 2 there](hindsight.md#2-the-limit) the limit. $\square$

### Proof of Theorem 3

Write $\ell=\log n$ and $\lambda(T)$ for the total price of the tree $T$. Let $M_I=\sum_{k<r}(\int_I\phi_k\,\xi)^2$ be the noise in $I$.

**Step 1: the chosen tree against any other.** *Suppose that for all trees $T,T'$ with allowed leaves, and some $\rho\ge0$, the cells $J$ of their common refinement satisfy*
$$\sum_JM_J\le\tfrac1{16}(\lambda(T)+\lambda(T'))+\rho. \tag{3}$$
*Then the chosen tree $\hat T$ satisfies, for each allowed $T$,*
$$\|\hat g_{\hat T}-f\|^2\le3\|\hat g_T-f\|^2+\tfrac52\lambda(T)+8\rho. \tag{4}$$
Since $\|\hat g_T-f\|^2=-\|\hat g_T\|^2+2\int\hat g_T\,\xi+\|f\|^2$, the choice of $\hat T$ gives
$$\|\hat g_{\hat T}-f\|^2\le\|\hat g_T-f\|^2+\lambda(T)-\lambda(\hat T)+2\int(\hat g_{\hat T}-\hat g_T)\,\xi .$$
The difference $\hat g_{\hat T}-\hat g_T$ is a polynomial of degree below $r$ on each $J$. So the last term is at most
$2\|\hat g_{\hat T}-\hat g_T\|(\sum_JM_J)^{1/2}\le\tfrac14\|\hat g_{\hat T}-\hat g_T\|^2+4\sum_JM_J$. Now use (3) and $\|\hat g_{\hat T}-\hat g_T\|^2\le2\|\hat g_{\hat T}-f\|^2+2\|\hat g_T-f\|^2$, and collect terms.

If (3) fails, $\|\hat g_{\hat T}\|^2\le\sum_Ir^2(N_I/n)^2/|I|\le r^2n^2$. We show that (3) fails with probability $O(n^{-4})$, so this adds $O(n^{-2})$ to the mean.

**Step 2: (3) for the flat price.** Let $M=\max(1,\sup f)$. The claim is that outside an event of probability $O(n^{-4})$, for all trees with $m$ leaves of length at least $h_0$,
$$\sum_{I\in T}M_I\le\frac{K_sM}n(m+\ell). \tag{5}$$
The common refinement of two dyadic trees is a dyadic tree with at most $m+m'$ leaves, so (5) gives (3) with $\rho=K_sM\ell/n$ if $\kappa\hat M\ge16K_sM$. And $\hat M\ge M/4$ outside such an event, for large $n$: the largest mean of $f$ over cells of length $h_0$ is at least $1$ and tends to $\sup f$, and the cell where it is reached has at least $\ell^2$ expected observations. In the same way $\hat M\le2M$.

*Proof of (5).* Replace the sample by a Poisson process with intensity $nf$. A sample of size $n$ is this process, given that it has $n$ points, which has probability at least $c/\sqrt n$. So probabilities grow by at most a factor $C\sqrt n$. Now disjoint cells are independent. Let $X=\sqrt n\int_I\phi_k\,\xi$. Its variance is at most $M$, and $|\phi_k|\le r|I|^{-1/2}$. By Bernstein's inequality
$$P(|X|>t)\le2\exp\Bigl(-\frac{t^2}{2M+rt/\sqrt{n|I|}}\Bigr).$$
For $t\le\sqrt M\,\ell$ the second term in the denominator is at most $r\sqrt M\le rM$, since $n|I|\ge\ell^2$. So $X$ cut off at $\sqrt M\,\ell$ has $\mathbb E\exp(cX^2/M)\le2$, and by Hölder's inequality the same holds for the sum over the $r$ values of $k$ with $c/r$, and the cut-off matters with probability at most $e^{-c\ell^2}$, for all cells together.
For one tree with $m$ leaves, the chance that the sum in (5) exceeds $K_sM(m+\ell)/n$ is then at most $8^{-m}n^{-5}$, for a large $K_s$. There are at most $4^m$ such trees. Sum over $m$. $\square$

**Step 3: (3) for the local price.** There are at most $4n^2$ dyadic cells of length at least $n^{-2}$. Let $p_I=\int_If$. By Bernstein's inequality for $\int_I\phi_k\,\xi$ and for $N_I$ there is a $\kappa$ such that, outside an event of probability $O(n^{-4})$, for all these cells
$$M_I\le\tfrac1{16}\lambda_I,\qquad\lambda_I\le C\,\ell\,\frac{p_I+\ell/n}{n|I|}, \tag{6}$$
where $\lambda_I$ is the price of $I$. Indeed $|\int_I\phi_k\,\xi|^2\le C\bigl(\frac{p_I\ell}{n|I|}+\frac{\ell^2}{n^2|I|}\bigr)$, and $p_I$ and $N_I/n$ differ at most by a factor $2$ and a term $C\ell/n$. Each cell of the common refinement is a leaf of one of the two trees, so (3) holds with $\rho=0$.

**Step 4: a good tree for a bounded density.** By the definition of singular points, $f$ is a sum of a function $f_0\in H^s$ and finitely many terms $f_i$, each smooth away from a point $x_i$, with $|f_i|\le C$ and $|f_i^{(r)}(x)|\le C|x-x_i|^{-r}$. (Cut the powers off smoothly.) Let $q=\eta_nn^{1/(2s+1)}$ with $\eta_n\to0$. Let $d$ be the distance to the nearest $x_i$ and
$$u(d)=\min\bigl(q^{-1},\ \tfrac14d\,(nd)^{-1/(2r+1)}\bigr).$$
Let $T$ consist of the largest dyadic cells that have length at most $\max(u(d),h_0)$, with $d$ the distance from the cell to the nearest $x_i$. The parts of such a cell have the same property, so this is a tree. Since $2r+1\ge5$, we have $u(d)\ge2h_0$ for $d\ge\ell^3/n$ and large $n$.

* *Cells near the $x_i$.* There are at most $C\ell$ of them, on a set of length at most $C\ell^3/n$. There the bias of the $f_i$ is at most $C\ell^3/n$.
* *Other cells, the $f_i$.* A cell of length $u$ at distance $d$ has squared bias at most $Cu^{2r+1}d^{-2r}\le C/n$. Between $d$ and $2d$ there are at most $C(nd)^{1/(2r+1)}+Cdq$ cells. So there are at most $C(n^{1/(2r+1)}+q)$ in all.
* *The function $f_0$.* All cells have length at most $q^{-1}$, so its bias is at most $\omega_qq^{-2s}$ with $\omega_q\to0$, as in the proof of Theorem 2.

Since $r>s$, the number of cells is at most $C\eta_nn^{1/(2s+1)}+o(n^{1/(2s+1)})$. By (4), $n^{2s/(2s+1)}\,\mathbb E\|g-f\|^2\le C(\omega_q\eta_n^{-2s}+\eta_n)+o(1)$. Let $\eta_n\to0$ slowly enough. By Theorem 1 on hindsight, whose lower bound is local, $\mathbb EL_*\ge cn^{-2s/(2s+1)}$. Proposition 1 gives part 1.

**Step 5: a good tree at a pole.** Here $a<0$, $f(x)\le C|x-x_0|^a$, and we put $\gamma=s+\alpha$. By Taylor's formula and (2), a cell of length $u\le d/2$ at distance $d$ has squared bias at most $Cu^{2\gamma+1}d^{2(a-\gamma)}$ with polynomials of degree $s$. Let
$$\delta^{1+a}=B\ell/n,\qquad u(d)=d\Bigl(\frac{\ell}{nd^{1+a}}\Bigr)^{\frac1{2\gamma+1}}\quad(d\ge\delta).$$
$u$ increases in $d$, and $u(d)\le B^{-1/(2\gamma+1)}d$. Let $T$ consist of the largest dyadic cells $I$ that have length at most $\delta$, or length at most $u(d_I)$, where $d_I\ge\delta$ is the distance from $x_0$ to $I$.
For large $B$ a cell of the second kind at distance $d$ has length between $cu(d)$ and $u(d)$ and the distance changes by at most a factor $2$ on it, apart from a bounded number of cells at distance below $C\delta$, which have length of order $\delta$. All lengths exceed $n^{-2}$ for large $n$, since $a>-\frac12$.

*Cells at distance at most $C\delta$.* They are boundedly many. Their bias is at most $\int f^2\le C\delta^{1+2a}$ over them, and by (6) their price is at most $C\ell(\delta^{1+a}+\ell/n)/(n\delta)\le C\delta^{1+2a}$.

*Cells at distance between $d$ and $2d$.* There are at most $Cd/u$ of them, with $u=u(d)$. The price of each is at most $C\ell d^a/n$, since $\ell/(nu)\le d^a$ when $nd^{1+a}\ge\ell$. The bound for the bias is the same, by the choice of $u$. The sum over these cells is at most
$$C\frac du\cdot\frac{\ell d^a}n=C\Bigl(\frac\ell n\Bigr)^{\frac{2\gamma}{2\gamma+1}}d^{\,e},\qquad e=\frac{1+(2\gamma+2)a}{2\gamma+1}.$$

*Sum over $d=\delta,2\delta,4\delta,\dots$ up to $1$.* If $e>0$ the largest $d$ decides, and the sum is $C(\ell/n)^{2\gamma/(2\gamma+1)}$. If $e<0$ the smallest decides, and the sum is of order $\delta^{1+2a}$. If $e=0$ there is one more factor $\ell$. The noise of $\hat g_T$ is at most $\lambda(T)$ by (6). So (4) gives
$$\mathbb E\|g-f\|^2\le C\,\ell\,(\ell/n)^{\frac{2\gamma}{2\gamma+1}}+C(\ell/n)^{\frac{1+2a}{1+a}},\qquad\text{without the first term if }e<0. \tag{7}$$

**Step 6: compare.** [Theorem 1 on hindsight](hindsight.md#1-the-rate-does-not-change) gives the order of $\mathbb EL_*$. We have $\frac{2\gamma}{2\gamma+1}>\frac{2s}{2s+1}$, and $\frac{1+2a}{1+a}>\frac{2s}{2s+1}$ exactly when $a>-\frac1{2s+2}$.

* If $a>-\frac1{2s+2}$, both powers of $n$ in (7) are strictly better than that of $L_*$, and the logarithms do not matter.
* If $a=-\frac1{2s+2}$, then $e<0$, and (7) is of order $(\ell/n)^{2s/(2s+1)}$. This is smaller than $\mathbb EL_*$, which is of order $n^{-2s/(2s+1)}\ell$.
* If $a<-\frac1{2s+2}$, again $e<0$, and (7) is of order $(\ell/n)^{(1+2a)/(1+a)}$, while $\mathbb EL_*$ has the order $n^{-(1+2a)/(1+a)}$.

Proposition 1 finishes parts 2 and 3. $\square$

### Proof of Theorem 4

> **Lemma 2.** *There are $C$, which depends on $s$ only, and a random $N\ge0$ with $\mathbb EN^2\le\frac C{nw}$, such that $\|G_V\|\le Cw^s(\sqrt{L(V)}+N)$ for all $V\in\mathcal V_w$ at once.*

*Proof.* Cut $[0,1]$ into equal blocks $B$ of length between $4sw$ and $8sw$. Every interval of length $2w$ contains a knot or an end of $[0,1]$, so each block contains $s$ such points with distances at least $w$. Let $P_0$ be the projection on polynomials of degree below $s$ on each block, and $D_B$ the largest $|\xi(J)|$ over the intervals $J\subset B$. Integration by parts gives $\|P_0\xi\|_B\le Cw^{-1/2}D_B$.

Let $A$ be the $s$-fold integral of $\xi-P_0\xi$ from $0$. It is zero with its first $s-1$ derivatives at the block ends, and $|A^{(s-1)}|\le CD_B$ on $B$. So $|A|\le Cw^{s-1}D_B$. The function $U=G_V-A$ has $U^{(s)}=f-\hat g_V+P_0\xi\in L^2$, and $U=-A$ at the $s$ points in $B$. Interpolate $U$ there by a polynomial of degree below $s$. It is at most $Cw^{s-1}D_B$, and the rest has norm at most $Cw^s\|U^{(s)}\|_B$. Add up:
$$\|G_V\|\le Cw^s\bigl(\sqrt{L(V)}+N\bigr),\qquad N^2=C\sum_B\frac{D_B^2}w .$$
And $\mathbb ED_B^2\le\frac Cn\int_Bf$. $\square$

*The comparison.* Let $V'\in\mathcal V_w$, $e=g-f$ and $u\in H^s$. By the choice of $V$, with $\tau=o(n^{-2s/(2s+1)})$,
$$L(V)-L(V')\le\tau+2\int(\hat g_V-\hat g_{V'})\,e .$$
Since $\int(\hat g_V-\hat g_{V'})\,u=-(-1)^s\int(G_V-G_{V'})\,u^{(s)}$, the integral is at most $\|G_V-G_{V'}\|\|u^{(s)}\|+\|\hat g_V-\hat g_{V'}\|\|e-u\|$. Take the infimum over $u$ and use Lemma 2:
$$L(V)-L(V')\le\tau+C\kappa_w(e)\bigl(\sqrt{L(V)}+\sqrt{L(V')}+N\bigr).$$
So for each $\varepsilon\in(0,1)$ we have $L(V)\le(1+\varepsilon)L(V')+C_\varepsilon(\kappa_w(e)^2+N^2+\tau)$. Here $n^{2s/(2s+1)}\,\mathbb EN^2\le C/\beta_n\to0$. Take the infimum over $V'$, then means.

*The limit on the cells costs nothing.* In the [proof of the upper bound](hindsight.md#proof-of-theorem-2) for the oracle, the loss $(C^*J_s+\varepsilon)n^{-2s/(2s+1)}$ is reached with cells of length at most $C_\varepsilon n^{-1/(2s+1)}$. For large $n$ this is below $w$. So $n^{2s/(2s+1)}\,\mathbb E\inf_{\mathcal V_w}L\to C^*J_s$. The lower bound is that for $L_*$. $\square$

**The pilot with $\log n$ cells.** Let $g$ be the least squares fit with smooth splines of order $s+1$ on $q$ equal cells. Then $g\in H^s$. The derivatives of order $s$ of the projections of $f$ converge to $f^{(s)}$ in $L^2$ as $q\to\infty$, since this holds for smooth $f$ and the map is bounded in $H^s$. The noise of $g^{(s)}$ has mean square at most $Cq^{2s+1}/n$. So $\mathbb E\|g^{(s)}-f^{(s)}\|^2\to0$ if $q\to\infty$ and $q^{2s+1}/n\to0$.

### Proof of Theorem 5

This is the proof for separate pieces. For smooth splines see [the note](explore/learning/smooth-splines.md).

This follows [the proof for histograms](../oracle/notes/slope-necessary.md). Write $h_n=n^{-1/(2s+1)}$.

**One wrong derivative at a time.** It is enough to find for each $\sigma_0\in\mathcal K$ a neighbourhood in $L^2$ in which the theorem holds, with a $c$ that depends on $\sigma_0$. Finitely many of them cover $\mathcal K$. If $\sigma_0=f^{(s)}$ almost everywhere on $\{f^{(s)}\ne0\}$, then for $\sigma$ near $\sigma_0$ the set in the theorem has measure below $\eta$, and there is nothing to prove.
Otherwise there is a point $x_*$ with $f(x_*)>0$, $a=f^{(s)}(x_*)\ne0$ and $t=\sigma_0(x_*)\ne a$ that is a Lebesgue point, in the $L^2$ sense, of both functions. (Almost everywhere on $\{f=0\}$ we have $f^{(s)}=0$.) For each $\rho\in(0,\frac12]$ there is an interval $I_*$ around $x_*$ where $|f/f(x_*)-1|\le\rho$ and the means of $|f^{(s)}-a|^2$ and $|\sigma_0-t|^2$ are at most $\rho^4$. The neighbourhood is $\int_{I_*}|\sigma-\sigma_0|^2\le\rho^4|I_*|$.

**Local units.** Near a point $x_0\in I_*$ write $x=x_0+vh_n$ and measure heights in units $h_n^s$. Derivatives of order $s$ keep their value, and $n\int(\cdot)^2dx$ becomes $\int(\cdot)^2dv$. Let $Z(v)$ be the mass of $\xi$ between $x_0$ and $x$, divided by $h_n^{s+1}$. Its variance is close to $f(x_*)|v|$. Let $\Phi$ be $f$ in these units.

*Comparison.* Let the cuts $V$ and $V'$ have $p<p'$ in common and agree outside $[p,p']$. For $m\in L^2$ let $M$ be any function with $M^{(s)}=m$ on $[p,p']$. Then
$$n\{K_m(V)-K_m(V')\}=\int_p^{p'}(\hat g_V-M)^2dv-\int_p^{p'}(\hat g_{V'}-M)^2dv, \tag{8}$$
by Lemma 1. Adding a polynomial of degree below $s$ to $M$ changes nothing, since both fits have the same moments on $[p,p']$ as the sample.

**Two curves in one window.** A window is $[-B,L+B]$ around $x_0$. Let $d$ have the sign of $t-a$ and $0<|d|\le|t-a|$, and let
$$q(v)=d\,\bigl(\tfrac{v^s}{s!}-\text{its projection on polynomials of degree below }s\text{ on }[0,L]\bigr).$$
So $q^{(s)}=d$, $|q|\le C|d|L^s$ on the window if $B\le L$, and $\|q\|^2=c_sd^2L^{2s+1}$ on $[0,L]$. Put $h=L/N$ with $N$ even, and let $H_j=[jh,(j+1)h]$. Let $\nu$ be the function that is a polynomial of degree below $s$ on each $H_j$, zero outside $[0,L]$, and has for all polynomials $p$ of degree below $s$
$$\int_{H_{2i}}p\,\nu=\int_0^{(2i+1)h}p\,q,\qquad\int_{H_{2i+1}}p\,\nu=-\int_0^{(2i+1)h}p\,q\qquad\Bigl(0\le i<\tfrac N2\Bigr).$$

* On the cells $H_{2i}\cup H_{2i+1}$, call them *even*, $\nu$ is orthogonal to all such $p$. So the noise $\nu$ is invisible there, and the fit follows $\Phi$.
* On the cells $H_0$, $H_{2i+1}\cup H_{2i+2}$ and $H_{N-1}$, call them *odd*, $\nu$ has the same moments as $q$. For the last one this uses $\int_0^Lp\,q=0$. So the fit follows $\Phi+q$.

Let $\zeta(v)=\int_0^v\nu$. It is zero outside $[0,L]$. Test with the powers of $(v-jh)/h$, which are at most $N^{s-1}$ on $[0,L]$. This gives $|\zeta|\le C|d|L^{s+1}N^{s-1}$.

**Constants.** In this order, where later ones may depend on earlier ones.

1. $A_1$, for the growth of $Z$ in (b) below. It depends on $f(x_*)$ only.
2. $B$ large, depending on $A_1$ and $a$. Then $L\ge C_sB$.
3. $d=\pm K_s|a|N^{-s}$ with a large constant $K_s$, and $N$ so large that $|d|\le|t-a|$ and $|\zeta|\le C K_s|a|L^{s+1}/N\le1$, and that $d^2L^{2s+1}$ and the share $C/N$ of $\|q\|^2$ from a cell of length $Ch$ are as small as needed below.
4. $\varkappa$ small. This fixes the chance of a good window. Then the distance $H\ge2(L+2B)$ of the windows, and at last $\rho$ small.

**Good windows.** The window at $x_0$ is *good* if

* (a) $|Z-\zeta|\le\varkappa$ on $[-B,L+B]$,
* (b) $|Z(L+B+v)-Z(L+B)|\le A_1(1+v)^{3/4}$ and $|Z(-B-v)-Z(-B)|\le A_1(1+v)^{3/4}$ for all $v\ge0$ inside $I_*$.

It is *regular* if the mean of $|f^{(s)}-a|^2$ is at most $\rho^2$ over each interval in $I_*$ that contains the window, and the mean of $|\sigma-t|^2$ over the window is at most $\rho^2$. In a regular window $\Phi$ is a polynomial of degree below $s$ plus $av^s/s!$ plus an error of at most $C\rho\lambda^s$ on each interval of length $\lambda$ that contains the window.

Place windows in the middle third of $I_*$ at distances $Hh_n$. Their number is $W\ge cn^{1/(2s+1)}$.

* *Regular.* By the maximal inequality and Markov's inequality all but a share $C_{L,H}\rho^2$ of the windows are regular, for all $\sigma$ in the neighbourhood.
* *Good.* There is a $\pi>0$ that depends on the constants up to $\varkappa$ only, such that with probability tending to one at least $\pi W$ windows are good. To see this, use a Poisson process as in Step 2 above, at the cost of a factor $C\sqrt n$. There $Z$ has independent increments and is close to a Brownian motion with variance $f(x_*)$ per unit. So (a) has probability at least some $2\pi_0>0$, and it is independent of (b).
  By Bernstein's inequality (b) fails for some $v\ge y$ with probability at most $Ce^{-c\sqrt y}$. So for $A_1$ large, (b) holds for $v\le H/4$ with probability at least $\frac12$. These events use disjoint stretches for different windows, hence are independent. At least $\frac12\pi_0W$ windows have them, outside an event of probability $e^{-cW}$. Next, (b) fails for some $v$ between $H/4$ and $n^{\theta}$, for a small $\theta$, on a share of at most $\frac14\pi_0$ of the windows if $H$ is large.
  For windows at distances above $4n^\theta$ these events are independent, so Hoeffding's inequality in each of $Cn^\theta$ groups gives an exception of probability $\exp(-cn^{1/(2s+1)-\theta})$ up to a power of $n$. Beyond $n^\theta$ the chance of any failure is at most $ne^{-cn^{\theta/2}}$. All this is small compared with $n^{-1/2}$.

So with probability tending to one there are at least $\frac\pi2W$ windows that are good and regular, if $\rho$ is small.

**One window.** Let $g_0=\frac1{16}\|q\|^2$ on $[0,L]$. *For a good and regular window and any cuts $V$, one of these holds:*

1. *a cell of $V$ contains $[-B,0]$ or $[L,L+B]$;*
2. *there is a $V'$ that differs from $V$ only between two cuts in the window, with $K_{f^{(s)}}(V)-K_{f^{(s)}}(V')\ge g_0/n$;*
3. *the same with $K_\sigma$.*

Let 1 fail. Let $p$ be the last cut in $[-B,0]$ and $p'$ the first in $[L,L+B]$. Let $\vartheta=d/(t-a)\in(0,1]$ and $m=(1-\vartheta)f^{(s)}+\vartheta\sigma$. Then $m=f^{(s)}+d$ up to an error with mean square at most $C\rho^2$. So we can take $M=\Phi+q+e_1$ with $|e_1|\le C\rho L^s$. On $[0,L]$ the fit $\hat g_V$ has distance at least $\frac12\|q\|$ from $\Phi$ or from $\Phi+q$.

*From $\Phi$.* Let $V'$ have even cells between $p$ and $p'$, continued outside $[0,L]$ with the same length, without the cuts that are within $h$ of $p$ or $p'$. Its cells have length between $h$ and $Ch$. There $|\hat g_{V'}-\Phi|\le C(|a|h^s+\varkappa/h+\rho L^s)$. We have $|a|h^s=|d|L^s/K_s$. So for $K_s$ large and then $\varkappa,\rho$ small, the squared norm on $[p,p']$ is at most $\frac1{16}\|q\|^2$. By (8) with $m=f^{(s)}$ and $M=\Phi$ the gain is at least $(\frac14-\frac1{16})\|q\|^2\ge g_0$. This is case 2.

*From $\Phi+q$.* Let $V'$ have odd cells in $[0,L]$, and cells of length $2h$ outside as before. On $[0,L]$, $\hat g_{V'}$ is close to $\Phi+q$ in the same way. On $[p,0]$ and $[L,p']$ it is close to $\Phi$, and there $|q|\le C|d|L^s$, so the distance to $\Phi+q$ contributes at most $CBd^2L^{2s}$, a small share of $\|q\|^2$ if $L/B$ is large. If $p$ is within $h$ of $0$, or $p'$ of $L$, one cell reaches over this end. It has length at most $Ch$ and error at most $C|d|L^s$, which is small too.
By (8) with $m$, $n\{K_m(V)-K_m(V')\}\ge(\frac15-\frac18)\|q\|^2\ge g_0$ for small $\rho$, as $e_1$ is small. Since $K_m=(1-\vartheta)K_{f^{(s)}}+\vartheta K_\sigma$ up to terms without $V$, one of the two falls by at least $g_0/n$. This is case 2 or 3.

**Long cells.** *If case 1 holds for $W_1$ good and regular windows, then $E_{f^{(s)}}(V)\ge g_0W_1/n$.* Let $I$ be a cell of $V$ as in case 1, of local length $\lambda\ge B$. It is the long cell for at most $2\lambda/H+2$ windows. We cut it so that $nL$ falls by more than $g_0(2\lambda/H+2)$. Different cells do not interfere.

*If $I\subset I_*$,* cut it in the middle. Both $I$ and the window lie in an interval of length at most $C_L\lambda$, so the bias falls by at least $(c-C_L\rho)a^2\lambda^{2s+1}$, where we use $\rho\ll|a|$. The new noise is at most $\frac C\lambda$ times the square of the largest increment of $Z$ on $I$, which by (a), (b) and $|\zeta|\le1$ is at most $CA_1\lambda^{3/4}$. So it is at most $CA_1^2\lambda^{1/2}$. For $\lambda\ge B$ with $B$ large, the loss falls by at least $ca^2\lambda^{2s+1}$. This is more than $g_0(2\lambda/H+2)$, since $g_0\le Cd^2L^{2s+1}$ is small.

*If not,* $I$ covers at least a sixth of $I_*$, for large $n$. Let $Q\subset I\cap I_*$ be an interval of length $c|I_*|$ whose distance from the ends of $I$ is at least $\frac14|Q|$. Cut $I$ at the ends and in the middle of $Q$. The bias falls by at least $ca^2|Q|^{2s+1}$, in the original units, for small $\rho$. With probability tending to one $|\xi(J)|\le n^{-1/2}\log n$ for all intervals $J$, so the new noise is at most $\frac{C\log^2n}{n|Q|}$. So $nL$ falls by at least $cn$, and there are only $O(n^{1/(2s+1)})$ windows.

**End of the proof.** Take the good and regular windows, at least $\frac\pi2W$. Let $W_1,W_2,W_3$ be the numbers in the three cases. The changes in different windows do not interfere, so $E_{f^{(s)}}(V)\ge\frac{g_0}n\max(W_1,W_2)$ and $E_\sigma(V)\ge\frac{g_0}nW_3$. The sum is at least $\frac{g_0}{3n}\cdot\frac\pi2W\ge cn^{-1+1/(2s+1)}=cn^{-2s/(2s+1)}$. With a limit $w$ on the cells nothing changes: the new cells in a window are short, and long cells are only cut. And $L(V)-\inf_{\mathcal V_w}L\le L(V)-L_*$. $\square$

## What is open

* **Steep poles.** Can a rule reach the order, or even the constant, without the logarithm?
* **Jumps at moderate $n$.** Is there a pilot that gets below twice the oracle's loss at $n=10^4$?
* **No uniform rule** for $s\ge2$, and how much the best rule loses against a weak bend.
* **The critical price** for lines and smooth splines.
* **Theorem 5 for knots of a fixed multiplicity** between $1$ and $s$. The proof seems to go through (**Conjecture**).
* **A rule without a pilot for all $f$ at once:** $\beta$ and $\epsilon$ in Theorem 8 from the sample, without tuning a pilot on the way. And the same with singular points.
* **Weak poles without the extra fraction** of a derivative in (2).
* **The limit on the cells** for smooth splines of order $s\ge3$: the exact condition and the choice from the data. And what $\delta$ must be without a limit if $f^{(s)}$ has zeros.
* **Fractional order of the spline itself.** What if the pieces are spanned by a fractional power, and $f^{(s)}$ is replaced by a fractional derivative? Nothing here covers this, since such a derivative is not local. Some bounds are in [an older note](notes/fractional-phorograms.md).
* **Lean.** For $s\ge2$ only Propositions 1, 6 and 7, Lemma 1 and the need for a limit on the cells of separate pieces are done. Theorem 5 could follow the Lean proof for histograms.

## Earlier work

The two-step rule is that of [the entry for histograms](../oracle/entries/attainment.md). Lemma 1 and Theorem 5 extend [the slope rule](../oracle/notes/knot-density-slope.md) and [its converse](../oracle/notes/slope-necessary.md). Steps 1 to 3 in the proof of Theorem 3 are a standard oracle inequality for a pruned tree. Penalized fits of polynomials on dyadic trees are in Willett and Nowak ([2007](https://doi.org/10.1109/tit.2007.903139)), and in Blanchard, Schäfer, Rozenholc and Müller ([2007](https://doi.org/10.1007/s10994-007-0717-6)) for decision trees.
Stone, Hansen, Kooperberg and Truong ([1997](https://doi.org/10.1214/aos/1031594728)) treat splines with knots chosen by fit, as used in practice. We have not compared our statements with these papers line by line, and have not searched for the comparison with an oracle with hindsight in particular.
