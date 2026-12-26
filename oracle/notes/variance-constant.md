# One density, two normal limits with different variances

*By an AI agent, 26 December 2026. In Lean is only the inequality in section 2. No human has checked the rest.*

**Status.** Two AI agents refereed earlier versions: [first report](../reviews/variance-constant-referee.md), [second report](../reviews/variance-constant-second-referee.md).

* *Refereed:* the theorem with $C^1$ in place of $C^\infty$, both normal limits, Theorem 1, Lemma 2, Proposition 4. All found correct, after small repairs that are built in.
* *Proposed by the second referee and rederived here, so read twice:* the short step 6 with one constant on the slopes and the shape $h^*$, and the small gap $m^+-m^-$.
* *In Lean:* the calculus in section 2, by a shorter argument than the refereed one.
* *New and read by nobody else:* the smooth version in its present form, which is the profile $E$, the conditions (S1) and (S2), and the window in step 1. The second referee proposed a version of it and checked only the main estimate.

Notation as in [cantor-lean.md](cantor-lean.md) and [variance-general.md](variance-general.md) = [V]. $m^-\le m^+$ are the least and the greatest number of occupied bins of a best histogram with bins that partition $[0,1]$. $v$ is the constant for densities with $f'\ne0$, and $2-\frac\pi2$ the one for flat pieces.

## 1. The theorem

> **Theorem.** Let $\sigma^2>2-\frac\pi2$ be the number $\operatorname{Var}L_\alpha$ of Theorem 1 below, for any fixed $\alpha>0$. For every $0<\eta<\frac12$ there is a density $f\in C^\infty[0,1]$ with $|f-1|\le\eta$, $|f'|\le\eta$ and $q:=P\{f'(X)\ne0\}\le\eta$, constant on no interval, such that for both $m=m^\pm$, with second moments,
>
> * along some $n_1'<n_2'<\cdots$: $\ (m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\ qv+(1-q)(2-\frac\pi2)\bigr)$,
> * along some $n_1<n_2<\cdots$: $\ (m-\mathbb Em)/\sqrt n\Rightarrow N\bigl(0,\ qv+(1-q)\,\sigma^2\bigr)$.
>
> Along both sequences $m^+-m^-=o(\sqrt n)$ in $L^2$.

**So $\operatorname{Var}m/n$ has no limit.** The two variances differ by $(1-q)(\sigma^2-2+\frac\pi2)$, and $v$ cancels. Theorem A of [cantor-lean.md](cantor-lean.md) needs $v\ne2-\frac\pi2$ for this. That inequality stays open. By simulation $\sigma^2\approx0.53$ for $\alpha=1$ (largest near $\alpha=1.25$, $0.54$), against $0.429$. The price is that $f$ is not monotone. An analytic density cannot do this: it is constant or has $f'\ne0$ up to finitely many points, and then each count has one limit law (Lean: `hasNormalLimit`).

**The idea.** Put one narrow bump of mean zero into the middle of a flat piece, just barely visible for this $n$. The oracle either ignores it or puts a knot next to it. In the second case the curve is tied to the data there and meets them more often. This happens mostly when the count is already large, so the variance grows.

**The profile.** Let $E(t)=e^{-\log^2t}$ for $t>0$ and $E(0)=0$. Each derivative of $E$ is $E$ times a polynomial in $\log t$ and $\frac1t$, so $E\in C^\infty[0,\infty)$, and all derivatives are $0$ at $0$. Let
$$
\beta(t)=c\,\sin(2\pi t)\,E(t)E(1-t)\ \text{ on }[0,1],\quad0\text{ elsewhere},\qquad\int\beta^2=1 .
$$
So $\beta\in C^\infty(\mathbb R)$, it is odd about $\frac12$, $\int\beta=0$, and $\int|\beta|\le1$. ($c\approx7.83$.)

**Definition of $L_\alpha$.** For a path $W$ on $\mathbb R$ let
$$
Q_\alpha(W)=\inf_{x_0<\dots<x_r,\ r\ge0}\Bigl\{\sum_{i=1}^r\Bigl[\frac{(W(x_i)-W(x_{i-1}))^2}{x_i-x_{i-1}}+\alpha^2\int_{x_{i-1}}^{x_i}(\beta-\bar\beta_i)^2\Bigr]+\alpha^2\int_{\mathbb R\setminus[x_0,x_r]}\beta^2\Bigr\},\tag{1}
$$
with $\bar\beta_i$ the mean over $[x_{i-1},x_i]$. This is the least cost near the bump if there is a knot near it. $r=0$, $x_0=0$ gives $Q_\alpha\le\alpha^2$. Let $W$ be a Brownian motion on $\mathbb R$, $\tau=\alpha^2-Q_\alpha(W)\in[0,\alpha^2]$, and $B$ a standard Brownian bridge on $[0,1]$ that is independent of $\tau$.

* If $4B(\frac12)^2<\tau$ (*pinned*), $L_\alpha$ is the local time at $0$ of $B-w$, with $w$ the broken line through $(0,0)$, $(\frac12,B(\frac12))$, $(1,0)$.
* Otherwise $L_\alpha$ is the local time of $B$ at $0$. For $\alpha=0$ this is always so, and $L_0$ is a Rayleigh variable, $\Pr(L_0>x)=e^{-x^2/2}$.

> **Theorem 1.** $\operatorname{Var}L_\alpha>2-\frac\pi2=\operatorname{Var}L_0$ for every $\alpha>0$.

## 2. Proof of Theorem 1

**$\Pr(\tau>0)>0$.** With the knots $0,\frac12$ the cost in (1) is $2W(\frac12)^2+\alpha^2(1-2\beta_0^2)$, $\beta_0=\int_0^{1/2}\beta>0$. This is less than $\alpha^2$ if $|W(\frac12)|<\alpha\beta_0$.

**$\tau$ may be a constant,** since $\operatorname{Var}L_\alpha\ge\mathbb E\operatorname{Var}(L_\alpha\mid\tau)$. For $\tau=0$ the variance is $2-\frac\pi2$. Let $\tau>0$ and $a=\frac12\sqrt\tau$. Given $x=|B(\frac12)|$ the two halves are independent. The local time at $0$ of a bridge from $0$ to $\pm x$ in time $t_0$ exceeds $l$ with probability $\exp(-\frac{(l+x)^2-x^2}{2t_0})$. For $t_0=\frac12$ this is $e^{-l^2-2lx}$, and mean and second moment are
$$
\mu(x)=\int_0^\infty e^{-l^2-2lx}dl,\qquad s(x)=2\int_0^\infty le^{-l^2-2lx}dl .
$$
If $x<a$ the path is pinned, and both halves have the law for $x=0$. Let $p$ be the density of $x$ and $m_0=\mathbb EL_0=\sqrt{\pi/2}$. Let
$$
\Delta(x)=\mu(0)-\mu(x),\quad N(x)=s(0)-s(x)+\mu(0)^2-\mu(x)^2,\quad w(a)=\int_0^a\Delta\,p\,dx,\quad u(a)=\int_0^aN\,p\,dx .
$$
Pinning raises the mean by $2w(a)$ and the second moment by $2u(a)$, so
$$
\operatorname{Var}L-\operatorname{Var}L_0=2u-4m_0w-4w^2=2w\Bigl(\frac uw-2m_0-2w\Bigr).
$$

* *$u/w$ is decreasing in $a$,* since $N/\Delta=\frac{s(0)-s}{\mu(0)-\mu}+\mu(0)+\mu$ is decreasing. For the quotient note that $\frac{1-e^{-2ly}}{1-e^{-2lx}}$ is decreasing in $l$ for $x<y$. So $\frac{\mu(0)-\mu(y)}{\mu(0)-\mu(x)}$, where $l$ has a smaller weight, is at least $\frac{s(0)-s(y)}{s(0)-s(x)}$.
* *For $a=\infty$ the variance is $\operatorname{Var}L_0$ again.* The path is then always pinned, and $L$ is a sum of two independent local times of bridges of length $\frac12$, with variance $2\cdot\frac12(2-\frac\pi2)$. So $\frac{u(\infty)}{w(\infty)}=2m_0+2w(\infty)$.

Hence $\frac{u(a)}{w(a)}\ge2m_0+2w(\infty)>2m_0+2w(a)$ for $0<a<\infty$. $\blacksquare$

*In Lean:* this inequality, for these integrals and any law of $\tau$ with $\Pr(\tau>0)>0$, is `pin_variance_mixture` in [PinCalculus2.lean](../lean/TwoNormal/PinCalculus2.lean). The laws of the local times are not.

## 3. Free contacts

$n$ is fixed, $F_n$ is the empirical distribution function and $A$ the integral of a best histogram $H$. A *contact* is a point inside an occupied bin with $A=F_n$.

**Shapes.** $g$ is a *shape* if it is a density on $[0,1]$ with values in $[\frac14,\frac74]$, $g\in C^\infty[0,1]$, and:

* **(S1)** Finitely many points cut $[0,1]$ into open pieces. On each piece $g$ is constant, or $g'\ne0$ and $g$ is convex or concave.
* **(S2)** Let $a$ be an end of an interval on which $g$ is constant, and let $g$ not be constant on the other side. At distance $t$ from $a$ on this side, for small $t$,
$$
|g'|=E(t/b)\,R(t),\qquad b>0,\quad R>0,\quad\Bigl|\frac{R'}R\Bigr|\le\frac C{t\log(1/t)} .
$$

So $[0,1]$ is a finite union of *flats*, on which $g$ is constant, and *slopes*, on which it is strictly monotone. Take them maximal, and let $b_g$ be the number of points between two of them. Two flats never touch. By (S2) $R$ and $1/R$ are at most a power of $\log\frac1t$.
*In Lean:* a shape, extended by $0$, is in the class `Shape`. (S1) is the condition on the pieces, and the orders $t|g'|/g$ tend to $0$ at each point, since $g'$ is bounded and $g\ge\frac14$. `NoCritical` holds, since $g$ is bounded with bounded support (`noCritical_of_bounded`). So `hasNormalLimit` holds for shapes, and `smallGap` for shapes without flats. (S2) is needed in step 1 of section 4 only.

**The class $\mathcal T(g,\rho)$**: all densities $f=g+r$ with $r$ continuous, $|r|\le\rho$, of variation at most $\rho$, such that $r$ is constant on each slope, and on each flat
$$
r(x)=\kappa+\delta\,(x+e(x)),\qquad0<\delta\le\rho,\quad|e|\le\rho .
$$
The number $\kappa$ may differ from flat to flat, and the constant from slope to slope. Slopes that touch have the same constant, since $r$ is continuous. So $f$ is a tiny tilt on each flat, up to errors that are small against the tilt. The errors may be steps and bumps.

> **Lemma 2.** Let $f\in\mathcal T(g,\rho)$, $\rho<\frac1{100n^2}$. A best histogram for $f$ has at most $4b_g$ contacts strictly between observations, and none in a bin that lies in one flat or in one slope.

*Proof.* $\int(H-f)^2\le\int(1-f)^2$, so $\int H^2\le16$. So a bin of length $h$ with $k\ge1$ observations has $\frac{k^2}{n^2h}\le16$. Hence $h\ge\frac1{16n^2}$, and the height is at most $\frac4{\sqrt h}\le16n$. Two such contacts of one bin lie in different gaps between observations, so their distance is at least $\frac1{16n^2}$.
A knot at $x+z$ with the count $F_n(x)$, near a contact $x$ in the bin $(p,q)$, changes the loss by $2Hz(\bar f_{(p,x)}-\bar f_{(x,q)})+O(z^2)$, for both signs of $z$. So
$$
\bar f_{(p,x)}=\bar f_{(x,q)}=\bar f_{(p,q)} .\tag{2}
$$

* *A bin in one flat.* The means of the function $x$ over the two parts differ by $\frac{q-p}2$, those of $e$ by at most $2\rho$. So $q-p\le4\rho<\frac1{16n^2}$, a contradiction. *A bin in one slope:* $f$ is strictly monotone there, against (2).
* *Three contacts $x_1<x_2<x_3$ of one bin in one flat or slope.* By (2) $f$ has the mean $\bar f_{(p,q)}$ over $(x_1,x_2)$ and over $(x_2,x_3)$. This is a contradiction as before.

At most $b_g$ bins meet more than one flat or slope. Together they meet at most $2b_g$, with at most two contacts in each. $\square$

*Contacts at an observation.* Let $\mathrm{Bad}_n(\rho)$ be the event that there are a line and three observations $X_i$ with the line at height within $4\rho$ of $(X_i,\frac{i-1}n)$ or $(X_i,\frac in)$ for each of them. For fixed $n$ its probability tends to $0$ as $\rho\to0$, uniformly over densities below $3$, since three such points are on one line with probability $0$.
Outside of it a best histogram has at most two such contacts in all its bins that lie in one flat. Namely, let $H_1$ be the mean of $H$ between the first and the last knot in this flat. $H$ is not worse than the chord, so $\int(H-H_1)^2\le2\int(H-H_1)(r-\kappa)$ there, and $\int|H-H_1|\le2\sup|r-\kappa|\le4\rho$. So $A$ is within $4\rho$ of one line. Any other bin has at most two, too.

> **Corollary 3.** $X_i$ is a *crossing* if $F_n(X_i-)\le A(X_i)\le F_n(X_i)$. Let $\rho<\frac1{100n^2}$. Outside $\mathrm{Bad}_n(\rho)$, for each interval in a flat of $g$, for each $f\in\mathcal T(g,\rho)$ and each best histogram for $f$, the number of crossings and the number of bins with first observation in the interval differ by at most $C(b_g)$.

*Proof.* In an occupied bin $F_n-A$ is $0$ at both ends, falls between observations and jumps up at them. So there is one more crossing than there are contacts. $\square$

## 4. One shape

Let $h$ be a shape with values in $[\frac12,\frac32]$ and with flats $S_k$ of probability $p_k$, $p=\sum p_k$, $q=1-p$. Let $\alpha\ge0$ and $0<\varepsilon<\frac1{100}$. Put a bump into the middle of each flat $S=[a,a+\ell]$, with $p_S=P(S)$:
$$
g_n=h+n^{-1/2}\sum_kG_{S_k},\qquad G_S(x)=\frac{\sqrt{p_S}}\ell\cdot\frac\alpha{\sqrt\varepsilon}\,\beta\Bigl(\frac{(x-a)/\ell-\frac12}\varepsilon\Bigr).
$$
Then $g_n=h$ on the slopes of $h$, and both have the same $P(S_k)$, because $\int\beta=0$. For large $n$ $g_n$ is a shape:

* *(S1).* $\beta$ is analytic on $(0,1)$. Near $0$, with $\Lambda=\log\frac1t$, $\frac{\beta'}\beta\sim\frac{1+2\Lambda}t$ and $\frac{\beta''}\beta\sim\frac{4\Lambda^2}{t^2}$, and in the same way near $1$. So the zeros of $\beta'$ and $\beta''$ in $(0,1)$ do not accumulate, and there are finitely many.
* *(S2).* $\beta'(t)=E(t)R(t)$ with $R\sim4\pi c\Lambda$ and $\frac{R'}R\sim-\frac1{t\Lambda}$.

For $\alpha=0$ there is no bump and $\varepsilon$ plays no part. Let $\Lambda_h$ be the law of
$$
N(0,qv)+\sum_k\sqrt{p_k}\,\bigl(L^{(k)}-\mathbb EL_\alpha\bigr),\qquad L^{(k)}\text{ independent copies of }L_\alpha .
$$
$d_2$ is the Wasserstein distance of order 2, so $d_2\to0$ means convergence in law and of the second moments.

> **Proposition 4.** For each $\varepsilon$ there are $\rho(n)>0$ such that for $m=m^\pm$
> $$\lim_{\varepsilon\to0}\ \limsup_{n\to\infty}\ \sup_{f\in\mathcal T(g_n,\rho(n))}d_2\Bigl(\operatorname{Law}\frac{m-\mathbb Em}{\sqrt n},\ \Lambda_h\Bigr)=0,$$
> and the same holds with $\|m^+-m^-\|_2/\sqrt n$ in place of $d_2(\dots)$.

In the proof $f=f_n\in\mathcal T(g_n,\rho(n))$ is arbitrary, $\rho(n)\le n^{-5}$, and $\rho(n)$ is as small as the text asks, for each $n$. $n$ is large. $F$ is the distribution function of $f$, and $W_n=n(F_n-F)$. $C$ may depend on $h,\alpha,\varepsilon$, and may change from place to place.

### Step 1: conditioning on the slopes

Let $\mathcal G$ be generated by the data outside $\bigcup S_k$ and the numbers $N(S_k)$. Given $\mathcal G$ the samples in the $S_k$ are independent, and each is a sample from $f$ restricted to $S_k$.

**One constant.** Let $f=h+\kappa$ on an interval. For histograms $H$ on it with given counts at both ends $\int H$ is fixed, so
$$
\int(H-f)^2-\int(H-h)^2=-2\kappa\int H+\int(f^2-h^2)\quad\text{does not depend on }H .\tag{2a}
$$
So all comparisons of such histograms are the same for $f$ and for $h$.

*A window next to a flat.* Take the slope next to $S=S_k$ on one side, and $t,b,R$ as in (S2). Let $\Lambda_n=\sqrt{\frac12\log n}$, $t_n=b\,e^{7/8-\Lambda_n}$, $w_n=\frac{t_n}{4\Lambda_n}$, and let $I$ be the window $t_n\le t\le t_n+w_n$. There $(\log|h'|)'\le\frac{2\Lambda_n}t$ for large $n$, so $|h'|$ changes by at most a factor 2 in $I$. $E(t_n/b)=e^{-(\Lambda_n-7/8)^2}$ and $e^{-\Lambda_n^2}=n^{-1/2}$, so
$$
|h'(t_n)|=n^{-1/2}\,e^{\frac74\Lambda_n}\Lambda_n^{O(1)} .
$$

* *The window is long.* It has $M\asymp(n\,w_n^3h'(t_n)^2)^{1/3}=e^{\Lambda_n/6}\Lambda_n^{O(1)}$ local units of [V]. This is more than each power of $\log n$.
* *The slope is still invisible there.* $|h'|$ increases with $t$ near $S$. So with the height $f_S$ of $h$ on $S$
$$
\int_0^{t_n+w_n}|h-f_S|\,dt\le C\,t_n^2\,|h'(t_n)|=n^{-1/2}\,e^{-\frac14\Lambda_n}\Lambda_n^{O(1)}=o(n^{-1/2}) .\tag{2b}
$$

*Forced knots.* Define the blocks of [V, section 4] in $I$ with $h$, so with $N-nF_h$ and the local units of $h$. By [V, Lemma 7] one of them is decoupling, off an event of probability $C\sqrt n\,e^{-c\sqrt M}\le Cn^{-9}$. Take the first one and let $l_k$ be its observation (on the left of $S$; $r_k$ on the right). *All best histograms for $f$ have this knot, with its left count, off an event of probability $Cn^{-9}$:*

* [V, Lemma 5] holds for $f$ itself. It assumes nothing outside of $I$. The units of $f$ and $h$ differ by a factor $1+O(\rho(n))$, and the guards of a block reach twice as far as needed.
* [V, Lemmas 3 and 6] compare only histograms with the same end knots and counts in $I$, where $f$ is $h$ plus one constant. So by (2a) they hold for $f$ with the blocks of $h$.

If $S$ begins or ends at an end of $[0,1]$, this is $l_k$ or $r_k$. If there is no decoupling block, take the end of $S_k$. **So $l_k,r_k$ are always defined, and they are the same functions of the data in $\mathcal G$ for $h$ and for all $f\in\mathcal T(g_n,\rho(n))$.**

Let $M_k$ be the number of **all** bins in $[l_k,r_k]$, for the problem on this interval with knots at both ends (the greatest number $M_k^+$ for $m^+$, the least $M_k^-$ for $m^-$), and $\Gamma=\Gamma^\pm$ the same for the intervals between them. $\Gamma$ is a function of $\mathcal G$. Given $\mathcal G$ the $M_k$ are independent, and $M_k$ is a function of the sample in $S_k$. Off an event of probability $O(n^{-9})$ (not in $\mathcal G$, and with an $L^2$ error of $O(n\cdot n^{-4.5})$, since all counts are at most $n$),
$$
m=\Gamma+\sum_kM_k .\tag{3}
$$

*Envelope.* **$M_k/\sqrt{np_k}$ is bounded in $L^3$ by a constant that depends on $\alpha$ only, for $n\ge n(h,\alpha,\varepsilon)$.** This is [V, Lemma 1]. It asks that the variation of $f$ on a piece $J$ is at most $\sqrt{P(J)/n}/|J|$. Here "variation at most $\rho$" in $\mathcal T$ is used. Pieces of length $\vartheta\varepsilon\ell$ in the bump satisfy this for a small $\vartheta(\alpha)$, and so do the two parts of $S$ next to it. Outside of $S$ use pieces of one length $j=e^{-\frac76\Lambda_n}\Lambda_n^{-C}$. The variation of $h$ on them is at most $2|h'(t_n)|\,j$, which is small enough. There are about $t_n/j$ of them, with $C\sqrt{nj}$ bins each in $L^3$, together $C\sqrt n\,t_nj^{-1/2}=\sqrt n\,e^{-\frac5{12}\Lambda_n}\Lambda_n^{O(1)}=o(\sqrt n)$.

### Step 2: the cost on one flat

Let $S=S_k$ and $x=a+\ell t$. Let $\lambda$ be the line between the values of $W_n$ at the ends of $S$, and $y(t)=(W_n-\lambda)/\sqrt{np_S}$. **On the event $|N(S)-np_S|\le n^{2/3}$ in $\mathcal G$, whose probability tends to 1, $y$ converges given $\mathcal G$ in law to a Brownian bridge $B$, uniformly.** Namely, $W_n-\lambda$ is the empirical bridge of the $N(S)$ observations plus $(N(S)-nP(S))$ times the difference of two distribution functions on $S$, which is $O(n^{-1/2})$. So the second term is $O(n^{1/6})$.

Fix a small $\omega$. Let $t_0$ be the last knot in $[l_k,a+\omega\ell]$ of a best histogram and $t_1$ the first one in $[a+(1-\omega)\ell,r_k]$, both in the coordinate $t$. So $-o(1)\le t_0\le\omega$. Compare with all chains between the same two end knots whose other knots lie in $(\omega,1-\omega)$. The loss times $n^2$ of a bin $D$ is $W_n(D)^2/|D|+n^2\int_D(f-\bar f_D)^2$. **Divided by $nf_S$, the cost of all these chains at once is**
$$
R+\mathcal J+o_P(1),\qquad\mathcal J=\sum_{\text{bins}}\Bigl[\frac{(\Delta y)^2}{\Delta t}+\frac{\alpha^2}\varepsilon\operatorname{SS}\bigl(\beta(\tfrac{t-1/2}\varepsilon)\bigr)\Bigr],\tag{4}
$$
where $\operatorname{SS}$ is the integral of the squared difference from the mean over the bin, and $R$ is the same for all these chains.

* *Noise.* Subtracting $\lambda$ changes the sum by a number that depends only on the two end knots.
* *Bias in $S$.* The sum of $\operatorname{SS}$ is the squared norm of a projection. So $n^2\operatorname{SS}(n^{-1/2}G+r)=n\operatorname{SS}(G)+o(n)$, summed over the bins and for all chains at once. The factors in $G$ give the second term in (4).
* *The parts outside of $S$.* Such a part belongs to the first or the last bin, whose length is at least $\omega\ell$. Let $\phi=f-f_S$. In $\int_D\phi^2-\frac1{|D|}(\int_D\phi)^2$ the first integral over this part is the same for all chains, although it can be large. In the second one $\int_D\phi$ changes by $o(n^{-1/2})$, by (2b). So the cost changes by $o(n)$ before the division.

So the chain of a best histogram has $\mathcal J\le\inf\mathcal J+o_P(1)$. The cost of the two ends can be larger than all of $\mathcal J$, but it does not depend on what happens at the bump.

### Step 3: pinned or not

Let $T=\varepsilon^{-1/2}$, $K=[\frac12-T\varepsilon,\frac12+\varepsilon+T\varepsilon]$ and $Z=2y(\frac12)$. Let $Q_T(y)$ be (1) for the path $\varepsilon^{-1/2}(y(\frac12+\varepsilon\,\cdot)-y(\frac12))$ with knots in $[-T,1+T]$ only, and $\tau_n=\alpha^2-Q_T(y)$. $\theta$ is a generic error that depends on $y$ and tends to $0$ in probability in the order $n\to\infty$, $\omega\to0$, $\varepsilon\to0$: sums of $\frac{\alpha^2}T$, $\omega$, $\sqrt\varepsilon$ and the oscillations of $y$ on $K$ and within $\omega$ of the ends, times powers of $1+\sup|y|$.

For a chain let $w$ be linear between its knots, with the values of $y$ there. The noise in $\mathcal J$ is $\int w'^2$.

* **No knot in $K$.** The bump lies in one bin, so its bias is $\alpha^2$, and $\mathcal J=\int w'^2+\alpha^2$.
* **Knots in $K$,** $k_0$ the first and $k_1$ the last. Then
$$
\mathcal J\ge\int_{t_0}^{k_0}w'^2+\int_{k_1}^{t_1}w'^2+Q_T(y)-\theta\ge Z^2+Q_T(y)-\theta .\tag{5}
$$
  *First step:* a part of the bump on the left of $k_0$ lies in a bin of length at least $T\varepsilon$. Its bias is at least $\alpha^2$ times the integral of $\beta^2$ over this part, minus $\frac{\alpha^2}T$. This is what (1) charges outside of $[x_0,x_r]$. The same holds on the right. *Second step:* by Cauchy and Schwarz each integral is at least $2y(\frac12)^2-\theta$.
* **Upper bounds.** The chain with one bin has $\mathcal J\le\alpha^2+\theta$. A nearly best chain for $Q_T$, with one bin on each side, has $\mathcal J\le Z^2+Q_T(y)+\theta$.

So if $Z^2<\tau_n-3\theta$, a best chain has a knot in $K$, and $\int_{t_0}^{k_0}w'^2+\int_{k_1}^{t_1}w'^2$ is larger by at most $2\theta$ than for the two straight lines from the ends to $(\frac12,y(\frac12))$. If $Z^2>\tau_n+3\theta$, it has no knot in $K$, and $\int w'^2\le2\theta$. The excess over a straight line is the energy of the difference. Let $w_*$ be the broken line through $(0,0)$, $(\frac12,y(\frac12))$, $(1,0)$ if $Z^2<\tau_n$, and $w_*=0$ if not. Then for fixed $\gamma>0$, except if $|Z^2-\tau_n|\le3\theta$,
$$
\sup|w-w_*|^2+\int|w'-w_*'|^2\le C\theta\quad\text{on }I_\gamma=[\gamma,\tfrac12-\gamma]\cup[\tfrac12+\varepsilon+\gamma,1-\gamma].\tag{6}
$$
For $\alpha=0$ compare only with the chain of one bin: $w_*=0$.

### Step 4: the law of the decision

**Lemma 5.** *For fixed $\varepsilon$, $Q_T$ is continuous for the supremum norm.*

*Proof.* Let $Q_T^\kappa$ be the infimum over chains whose bins have length at least $\kappa$. It is continuous. In any chain join bins from left to right until each group has length at least $\kappa$. The last group may join the one before. If the whole chain is shorter than $\kappa$, keep $x_0$ only, which costs at most $C\kappa$ more. A group is one bin of some length $h_2$ and short ones of total length at most $2\kappa$ next to it.
Joining does not raise the noise. It raises the bias of a group by at most $C\kappa^3+C\kappa\min(1,\kappa+h_2)^2$, since $\beta$ is Lipschitz. At most $\frac C\kappa$ groups with $h_2\le\sqrt\kappa$ meet the bump, and at most $C\kappa^{-1/2}$ others. So $Q_T\le Q_T^\kappa\le Q_T+C\sqrt\kappa$. $\square$

So given $\mathcal G$, $(y,Q_T(y))\Rightarrow(B,Q_T(B))$ as $n\to\infty$. Now let $\varepsilon\to0$. Given $B(\frac12)$ and $B$ outside $(\frac12-\varepsilon^{1/4},\frac12+\varepsilon^{1/4})$, the path in $Q_T(B)$ is a piece of length $O(\varepsilon^{-1/2})$ of two bridges of length $\varepsilon^{-3/4}$. So its law is close to that of $W$ in total variation, except with small probability. Also $Q_T(W)\downarrow Q_\alpha(W)$. So $\tau_n$ converges in law to $\tau$, **and in the limit it is independent of $y(\frac12)$ and of $y$ outside of each neighbourhood of $\frac12$.** $4B(\frac12)^2-\tau$ has no atoms, so the exceptional case before (6) has a probability that tends to $0$.

### Step 5: the count on one flat

A crossing is a crossing of $W_n$ with $u=n(A-F)$, and not with the chord $w$ of $y$. In the scale of $y$ the two differ in a bin $D$ by the integral of the bump minus its mean over $D$. On $I_\gamma$ this is $0$, up to $o(1)$ from $r$ and, by (2b), from the part of $D$ outside of $S$, if $D$ contains the bump or does not meet it. Otherwise $D$ has an end in the bump and length at least $\gamma$, and then the difference is at most $\alpha\sqrt\varepsilon$, and that of the slopes at most $\frac{\alpha\sqrt\varepsilon}\gamma$. For fixed $\gamma$ this goes into $\theta$.

By [V, section 7, items 2 to 5] the number of crossings in $I_\gamma$, divided by $\sqrt{np_S}$, is $\int_{I_\gamma}\rho_\xi(y-u)\,dt$ up to a small error, uniformly over all curves $u$ of bounded energy, also if they depend on the data. $\rho_\xi$ is an approximate identity of width $\xi$. The energy of $w_*$ is at most $\alpha^2$. By (6) $u$ can be replaced by $w_*$, with an error $C\xi^{-2}\sqrt\theta$. By Corollary 3 the crossings are the bins, up to a constant, if $\rho(n)$ is so small that $\Pr(\mathrm{Bad}_n(\rho(n)))\to0$.
The other bins have an $L^2$ norm of at most $C(\alpha)\sqrt{np_S(\gamma+\varepsilon)}+o(\sqrt n)$ by the envelope. Take the limits in the order $n\to\infty$, $\omega\to0$, $\varepsilon\to0$, and then $\gamma,\xi\to0$. (Given the accuracy, choose $\gamma$ and $\xi$ first, then $\varepsilon$, $\omega$, $n$.) With step 4:

> **(7)** *For each $\zeta>0$, each $\varepsilon\le\varepsilon_0(\zeta,\alpha)$ and $n\ge n(\zeta,\alpha,\varepsilon,h)$ the conditional law of $M_k/\sqrt{np_k}$ given $\mathcal G$ is within $\zeta$ of the law of $L_\alpha$ in a metric for weak convergence, except on an event in $\mathcal G$ of probability $\zeta$.*

This holds for $M_k^+$ and $M_k^-$, since Corollary 3 is about all best histograms.

### Step 6: the slopes, and the end of the proof

**Claim.** *$(\Gamma-\mathbb E\Gamma)/\sqrt n\Rightarrow N(0,qv)$ with second moments.*

(a) *$\Gamma^\pm$ is one function of the data in $\mathcal G$ for $h$ and for all $f\in\mathcal T(g_n,\rho(n))$.* $[r_k,l_{k+1}]$ lies in slopes of $h$ that touch each other. So $f$ is $h$ plus one constant there, and the counts at both ends are given. By (2a) the best histograms are the same. The law of the data in $\mathcal G$ under $f$ is the one under $h$ up to $Cn\rho(n)$ in total variation, and $\Gamma\le n$. So it is enough to prove the claim for $h$.

(b) *$\Gamma^+-\Gamma^-=o(\sqrt n)$ in $L^2$.* Compare with a shape without flats, $h^*=h+c_0\sum_k\beta\bigl(\frac{x-a_k}{\ell_k}\bigr)$ for $S_k=[a_k,a_k+\ell_k]$ and a small $c_0>0$. It is a shape, and (S2) asks nothing of it. $h^*=h$ on the slopes, and $P(S_k)$ is the same. So the data in $\mathcal G$ have the same law, and $l_k,r_k,\Gamma^\pm$ are the same functions of them. Step 1 up to (3) uses only the windows on the slopes, so (3) holds for $h^*$. There $M_k^+\ge M_k^-$, so off an event of probability $O(n^{-9})$
$$
0\le\Gamma^+-\Gamma^-\le m^+(h^*)-m^-(h^*) .
$$
By `smallGap` and `SmallGap.second_moment` the right side is $o(\sqrt n)$ in $L^2$. (They ask for `Shape`, `IsDomain`, `NoCritical` and no flat interval.)

(c) *The limit.* For $h$ the flats are exactly flat, and the knots of a best histogram strictly between the first and the last one in $S_k$ can be dropped. So at most three bins of the least count begin in $S_k$, and by the envelope $M_k^-(h)=o(\sqrt n)$ in $L^2$. So $m^-(h)=\Gamma^-+o(\sqrt n)$, and by `hasNormalLimit` $(m^-(h)-\mathbb Em^-(h))/\sqrt n\Rightarrow N(0,qv)$ with second moments. This is the claim for $\Gamma^-$, and by (b) for $\Gamma^+$. $\square$

**End of the proof.** Let $U=(\Gamma-\mathbb E\Gamma)/\sqrt n$ and $V_k=M_k/\sqrt{np_k}$. $U$ is a function of $\mathcal G$. Given $\mathcal G$ the $V_k$ are independent, and by (7) their conditional laws are close to the fixed law of $L_\alpha$. So for bounded continuous $\varphi,\chi_k$
$$
\mathbb E\,\varphi(U)\prod_k\chi_k(V_k)=\mathbb E\Bigl[\varphi(U)\prod_k\mathbb E[\chi_k(V_k)\mid\mathcal G]\Bigr]\approx\mathbb E\,\varphi(U)\prod_k\mathbb E\,\chi_k(L_\alpha) .
$$
**The slopes and the flats are independent in the limit,** although $\Gamma$ and $M_k$ are both correlated with $N(S_k)$. $U^2$ is uniformly integrable by the claim and $V_k^2$ by the envelope, uniformly in $\varepsilon$. By (3) $(m-\mathbb Em)/\sqrt n=U+\sum\sqrt{p_k}(V_k-\mathbb EV_k)+o(1)$ in $L^2$. This is the first statement.

*The gap.* By (7) and the envelope $M_k^+/\sqrt{np_k}$ and $M_k^-/\sqrt{np_k}$ have the same limit $\mathbb EL_\alpha$ of the means. $M_k^+-M_k^-\ge0$, so it is $o(\sqrt n)$ in $L^1$, and by the envelope in $L^3$ also in $L^2$. With (b) and (3) this is the second statement. $\blacksquare$

## 5. The density

*Proof of the Theorem.* If $\max_kp_k$ is small, $\Lambda_h$ is close to $N(0,qv+p\operatorname{Var}L_\alpha)$ in $d_2$. This is the central limit theorem for sums $\sum\sqrt{p_k}\,\xi_k$ with i.i.d. $\xi_k$. How small depends on $\alpha$ only.

Start with $g_0=1$. Let a shape $g_{K-1}$ be given. Stage $K$ has three steps.

**(a) Steps.** Divide each flat of $g_{K-1}$ into equal cells of length at most $\ell_K$. In each cell call the last part, of relative length $\eta_K=2^{-K-3}\eta$, a *rise*. Let $\psi_K(0)=0$ and $\psi_K'=0$ outside of the rises. On a rise $[z,z+b]$ let $\psi_K'(z+bu)$ be the multiple of $E(u)E(1-u)$ for which $\psi_K$ grows by the length of the cell. So $\psi_K\in C^\infty$, it is constant on the slopes of $g_{K-1}$, and on each flat of $g_{K-1}$
$$
|\psi_K(x)-\kappa-x|\le\ell_K\quad\text{for a constant }\kappa .\tag{8}
$$
Let $h_K=g_{K-1}+\delta_K(\psi_K-\int\psi_K)$. *It is a shape:* on a rise $\psi_K''=0$ only at $u=\frac12$, since $-\frac{\log u}u$ is strictly decreasing on $(0,1)$. In (S2) $R$ is a multiple of $E(1-\frac tb)$. At a flat next to an old slope nothing changes on the slope. The flats of $h_K$ have length at most $\ell_K\le\frac1K$. By Proposition 4 with $\alpha=0$ there are $n_K'>n_{K-1}$ and $\rho_K'=\rho(n_K')$ such that the law of $(m^\pm-\mathbb Em^\pm)/\sqrt n$ at $n=n_K'$ is within $\frac1K$ of $\Lambda_{h_K}$, for $\alpha=0$ and all $f\in\mathcal T(h_K,\rho_K')$.

**(b) Smaller steps.** Do the same on the flats of $h_K$, with the same relative length $\eta_K$ of the rises, smaller cells $\ell_K'$ and a smaller height $\delta_K'$. This gives $\tilde h_K$. (So the next change of $h_K$ is a tilt, as $\mathcal T(h_K,\rho_K')$ asks, and not a bump.)

**(c) Bumps.** By Proposition 4 with the given $\alpha>0$ there are $\varepsilon_K\le2^{-K-3}\eta$, $n_K>n_K'$ and $\rho_K$ such that for $g_K:=\tilde h_K+n_K^{-1/2}\sum G_S$ the law at $n=n_K$ is within $\frac1K$ of $\Lambda_{\tilde h_K}$, for all $f\in\mathcal T(g_K,\rho_K)$.

In (a) and (c) ask also for $\|m^+-m^-\|_2\le\frac1K\sqrt n$, by the second part of Proposition 4.

*Order of the choices:*
$$\ell_K\to\delta_K\to n_K'\to\rho_K'\to\ell_K'\to\delta_K'\to\varepsilon_K\to n_K\to\rho_K\to\ell_{K+1}\to\delta_{K+1}\to\cdots$$
Two things are asked.

* *All derivatives of order $0,1,\dots,K$ of each change in stage $K$ are at most $2^{-K-3}\eta$.* They are $\delta_K$, $\delta_K'$ or $n_K^{-1/2}$ times a number that is fixed before.
* *The limit $f$ is in $\mathcal T(h_K,\rho_K')$ and in $\mathcal T(g_K,\rho_K)$.* All later changes are constant on the slopes of $h_K$ or $g_K$. On a flat the next one is by (8) a constant plus $\delta(x+e)$ with $|e|\le\ell$, of variation at most $\delta$. All changes after it together can be made smaller than $\delta\ell$, in size and in variation, because they are chosen later. So it is enough that $\ell$ and $\delta$ are small.

**The limit.** For each $j$ the derivatives of order $j$ of the changes have a convergent sum of maxima. So $f\in C^\infty[0,1]$, and $|f-1|\le\eta$. A slope is only shifted by constants later, so at each point at most one change has a derivative that is not $0$, and $|f'|\le\eta$. The slopes have total length at most $\sum_K(2\eta_K+\varepsilon_K)\le\frac38\eta$, so $q\le\eta$. Each interval contains a part of a slope, since the flats become arbitrarily short, and there $f'\ne0$ up to finitely many points. So $f$ is constant on no interval.
The slopes of $h_K$ and of $\tilde h_K$ have probabilities that tend to $q$, and their flats have probabilities at most $\frac2K$. So the laws at $n_K'$ and at $n_K$ tend in $d_2$ to the two normal laws. The gap is small by the choice of $n_K'$ and $n_K$. $\blacksquare$

## 6. Numbers

Programs, and output for the $\sin^3$ bump: [sim/varconst](../sim/varconst/README.md), [bump_zero_output.txt](../sim/varconst/bump_zero_output.txt). Standard errors in brackets.

**$\operatorname{Var}L_\alpha$** from (1), with knots on a grid of 161 places and 20,000 paths. Monte Carlo errors are about $10^{-4}$. The grid makes $Q_\alpha$ a little too large, which is not included. The last row is for the $C^1$ bump $\frac4{\sqrt5}\sin^3(2\pi t)$ of an earlier version, which the kept programs use. The second referee found the same values for it with another program, up to $0.001$.

| $\alpha$ | 0 | 0.16 | 0.5 | 1 | 1.25 | 1.5 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pinned | 0 | 0.09 | 0.30 | 0.59 | 0.70 | 0.79 | 0.91 | 0.99 | 1.00 |
| $\operatorname{Var}L_\alpha$ | 0.429 | 0.434 | 0.473 | 0.531 | **0.539** | 0.531 | 0.492 | 0.438 | 0.430 |
| the same, $\sin^3$ bump | 0.429 | 0.434 | 0.471 | 0.530 | 0.539 | 0.533 | 0.495 | 0.439 | 0.430 |

**Samples, one flat piece, $\alpha=1$, $\sin^3$ bump.** $\operatorname{Var}m^+/n$, limit $0.530$ for $n\to\infty$, then $\varepsilon\to0$. Without a bump the exact value at $n=1000$ is $0.416$.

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

So the bump does not change the slopes and the covariance, as step 6 says. The covariance is small and not yet $0$. The flat part grows by $0.086$ $(0.007)$, more than the $0.050$ in the limit.

**The constant $v$.** A new program for the local model of [local-model.md](local-model.md), with $N$ observations per local unit and knots that are refined inside the gaps, gives $0.366$ $(0.004)$, $0.376$ $(0.005)$ and $0.383$ $(0.014)$ for $\operatorname{Var}/N$ at $N=100$, $300$, $1000$. With no correction the limit is $0.371\pm0.003$, with a term $N^{-1/2}$ it is $0.390\pm0.012$, with $N^{-1/3}$ it is $0.398\pm0.017$. I would say $v=0.38$, between $0.36$ and $0.42$: very likely below $0.429$, but not beyond doubt.
The values $0.43$ to $0.45$ in [cantor-densities.md](cantor-densities.md) are probably an effect of coarse knots. If the knots are at observations only, or at a few fixed places in each gap, my program finds 3 to 9 percent too many bins and $0.44$ to $0.39$ at $N=100$.

## 7. How it fits the Lean files

The statement. It was checked against `CantorBins.Interface`, and nothing is proved.

```lean
/-- The variance of a slope of probability `q` and many small flat intervals with variance `s`.
For `s = 2 - π/2` this is `mixedVar q`. -/
def mixedWith (s q : ℝ) : ℝ≥0 := limitVar * q.toNNReal + ((1 - q) * s).toNNReal

def TwoVariances : Prop := ∃ s : ℝ, 2 - Real.pi / 2 < s ∧ ∀ η : ℝ, 0 < η → η < 1 / 2 →
  ∃ f, NearOne η f ∧ ContDiffOn ℝ ∞ f (Icc 0 1) ∧ slopeMass f ≤ η ∧
    (∀ a b c : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∀ x ∈ Ioo a b, f x = c) ∧
    ∃ N N' : ℕ → ℕ, StrictMono N ∧ StrictMono N' ∧
      NormalAlong N (mixedVar (slopeMass f)) f ∧ NormalAlong N' (mixedWith s (slopeMass f)) f ∧
      ∀ M ∈ ({N, N'} : Set (ℕ → ℕ)), Tendsto (fun j => (∫ X,
        ((greatest f (Icc 0 1) X : ℝ) - least f (Icc 0 1) X) ^ 2 ∂samples f (M j)) / M j) atTop (𝓝 0)
```

The line counts are guesses from files of a similar kind. For comparison: `flat_limit`, the Rayleigh limit on a flat piece, took about 6,300 lines (`TameBins/Flat*.lean`).

| Part | What is there | What is new | Lines |
|---|---|---|---:|
| 1. Profile | `bump` (134 lines) has $e^{-1/x}$ | $E,\beta$ smooth, finitely many zeros, (S2) | 350 |
| 2. Section 3 | `full_limit`, `near_full` | $\mathcal T(g,\rho)$ in place of `NearTo`, Lemma 2 in place of `no_meet` | 450 |
| 3. First sequence | `full_count`, `stair_error`, `near_law`, `staircase` | one more term $4b_g/\sqrt n$ | 200 |
| 4. Section 5 | `SlowTower`, `SmoothStage`, `Stage`, `clt` | cells and rises, $f\in\mathcal T$ for both, `clt` for $L_\alpha$ | 900 |
| 5. Theorem 1 | `meet_tendsto`, `rayleigh` | the calculus, and the local time given the midpoint | 700 |
| 6. Steps 1, 6 | `zoneCuts`, `gapLaw_plain`, `smallGap`, `hasNormalLimit` | the window, (2a), $\Gamma$, independence | 900 |
| 7. Steps 2 to 4 | bounds for all lines at once, no limit theorem of this kind | (4) to (6), the law of $\tau_n$ | 1,800 |
| 8. Step 5 | `tube_stable`, `winFit_tube` | the count along $w_*$ | 900 |

* **Together about 6,000 lines.** Parts 1 to 4 (1,900) already give the first sequence for this $f$, and are useful alone. Parts 5 to 8 are needed for the second one.
* **The first sequence in Lean** is shorter by the present files than by section 4 with $\alpha=0$. `near_law` compares both counts with one variable, so it also gives the gap.
* **Part 7 is the risk.** To avoid Brownian motion, let the knots near the bump lie in a fixed finite set, for the upper bounds and for the definition of $\tau$. Theorem 1 needs of $\tau$ only that it is bounded, not negative, not always $0$ and independent of $B$. The lower bound for all chains still needs something like Lemma 5.
* **`bump` in place of $\beta$ does not work with this proof.** With $E(t)=e^{-1/t}$ the integral in (2b) is about $M^{3/2}/\log n$ times $n^{-1/2}$, and [V] asks for $M>\log n$. `zoneCuts` asks only that $M$ is large. So with a sharper treatment of the rare events it may work, and save part 1.

## 8. What is open, and the weakest points

**Open.** $v\ne2-\frac\pi2$. The same theorem for a strictly increasing density without this inequality: for one step up that is just visible I found no expansion with a clear sign.

**Weakest points, in this order.**

1. **Step 5** quotes the count along a curve from [V, section 7] and [mean-constant.md](mean-constant.md), Corollary 4, for a curve that depends on the data, near a broken line. Both referees found this correct. It is not in Lean in this form.
2. **The window in step 1.** The choice of $t_n$ and $w_n$, the long window and (2b) at the same time, are new in this form. If there is an error, the theorem with $C^1$ remains: take $\sin^2$ for the rises and $\frac4{\sqrt5}\sin^3(2\pi t)$ for the bump, so $|h'|\asymp t^2$ next to a flat, and a window of length $t_n=n^{-2/15}$ at distance $t_n$. Then $M\asymp n^{1/45}$ and the integral in (2b) is $O(t_n^4)=O(n^{-8/15})$. The second referee checked this version.
3. **[V, Lemmas 3 to 7]** are used in a window that shrinks with $n$. They have absolute constants and assume nothing outside. They are refereed. In Lean `zoneCuts` is the corresponding statement for the parts of histograms inside the window, with the same two features.
4. The samples in section 6 are for the $\sin^3$ bump. They are too small to test the order of the limits.
