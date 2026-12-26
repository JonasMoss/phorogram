# A density whose count variance has no limit, without knowing $v$

*By an AI agent, 25 December 2026. Not refereed, nothing here is in Lean. No human has checked it.*

Notation as in [cantor-lean.md](cantor-lean.md) and [variance-general.md](variance-general.md) = [V]. $m^-\le m^+$ are the least and the greatest number of occupied bins of a best histogram with bins that partition $[0,1]$. $v$ is the constant for densities with $f'\ne0$. $2-\frac\pi2\approx0.4292$ is the constant of flat pieces.

**The question** was whether $v\ne2-\frac\pi2$, since the theorem on two limits ([cantor-lean.md](cantor-lean.md), Theorem A) needs it to say that $\operatorname{Var}m/n$ has no limit. **This note goes around the question.** It adds a third local shape, a flat piece with one small bump that is just barely visible. Its constant is strictly larger than $2-\frac\pi2$, and this can be proved with two lines of calculus. Whether $v\ne2-\frac\pi2$ stays open.

## 1. Statements

$W$ is a standard Brownian motion on $\mathbb R$ with $W(0)=0$, and $\beta(t)=\sqrt3\,(1-|2t-1|)^+$, a tent on $[0,1]$ with $\int\beta^2=1$ and $\int\beta\le1$. For $\alpha>0$ let
$$
Q_\alpha=\inf_{x_0<\dots<x_r}\Bigl\{\sum_{i=1}^r\Bigl[\frac{(W(x_i)-W(x_{i-1}))^2}{x_i-x_{i-1}}+\alpha^2\int_{x_{i-1}}^{x_i}(\beta-\bar\beta_i)^2\Bigr]+\alpha^2\int_{\mathbb R\setminus[x_0,x_r]}\beta^2\Bigr\},\tag{1}
$$
over finite lists of knots, $r\ge0$. $\bar\beta_i$ is the mean of $\beta$ over $[x_{i-1},x_i]$. This is the least cost near the bump. $r=0$ and $x_0=0$ give $Q_\alpha\le\alpha^2$. Put $\tau=\alpha^2-Q_\alpha\ge0$.

Let $B$ be a standard Brownian bridge on $[0,1]$, independent of $\tau$. $L_\alpha$ is defined as follows.

* If $4B(\frac12)^2<\tau$ (*pinned*), $L_\alpha$ is the local time at zero of $B-w$, where $w$ is the broken line through $(0,0)$, $(\frac12,B(\frac12))$, $(1,0)$.
* Otherwise $L_\alpha$ is the local time of $B$ at zero.

> **Theorem 1.** $\operatorname{Var}L_\alpha>2-\frac\pi2$ for $0<\alpha\le0.16$.

By simulation of (1) this holds for all $\alpha$ tried, with the maximum $0.537$ near $\alpha=1$ (section 7).

> **Theorem 2.** There is an absolute $\eta_0>0$ with this property. For $0<\eta\le\eta_0$ there is a density $f$ on $[0,1]$, Lipschitz (so in $H^1[0,1]$), with $|f-1|\le\eta$, $|f'|\le\eta$ almost everywhere, constant on no interval, such that for $m=m^+$ and for $m=m^-$
> $$\liminf_{n\to\infty}\frac{\operatorname{Var}m}n<\limsup_{n\to\infty}\frac{\operatorname{Var}m}n .$$

Along one sequence the ratio tends to $qv+(1-q)(2-\frac\pi2)$ with $q=P\{f'(X)\ne0\}\le\eta$, as in [cantor-lean.md](cantor-lean.md). Along another one its lower limit is at least $(1-\eta)(2-\frac\pi2+c_0)$, with an absolute $c_0>0$.

**What is used about $v$:** only $v<\infty$. **What is used from other notes:** for Theorem 1 nothing. For Theorem 2 the normal limit and the gap law for fixed densities with flat pieces, a fact on full best histograms (`full_count`), all three in Lean, and from the paper [V] the envelope (Lemma 1), the forced knots (Lemmas 5 to 7) and the count along a given curve (section 7, items 1 to 5).

**Prices paid.** $f$ is not monotone, and it is Lipschitz but not $C^1$. A smooth version should work in the same way, but I did not write it.

## 2. Proof of Theorem 1

**$\tau>0$ almost surely.** $T\mapsto W(1+T)-W(-T)$ is recurrent, so there is $T>0$ at which it is $0$. The chain $x_0=-T$, $x_1=1+T$ costs $\alpha^2\bigl(1-\frac{(\int\beta)^2}{1+2T}\bigr)<\alpha^2$.

**The conditional law.** Given $B(\frac12)=\pm x$ the two halves are independent. The local time at zero of a bridge from $0$ to $\pm x$ in time $t_0$ exceeds $l$ with probability $\exp\bigl(-\frac{(l+x)^2-x^2}{2t_0}\bigr)$. For $t_0=\frac12$ this is $e^{-l^2-2lx}$. In the pinned case $B-w$ is a bridge from $0$ to $0$ on each half, and the probability is $e^{-l^2}$. Let
$$
\mu(x)=\int_0^\infty e^{-l^2-2lx}dl,\qquad s(x)=2\int_0^\infty l\,e^{-l^2-2lx}dl .
$$
So, given $x=|B(\frac12)|$ and $\tau$, $L_\alpha$ is a sum of two independent variables with mean $\mu(y)$ and second moment $s(y)$, where $y=0$ if $2x<\sqrt\tau$, and $y=x$ otherwise.

**The change of the variance.** Without a bump $L_0$ is the local time of the bridge, a Rayleigh variable, with mean $m_0=\sqrt{\pi/2}$ and second moment $2$. Let $E=\{2x<\sqrt\tau\}$ and
$$
A=\mathbb EL_\alpha-m_0=\mathbb E\bigl[2(\mu(0)-\mu(x));E\bigr],\qquad \varphi=2s+2\mu^2-4m_0\mu .
$$
Then $\operatorname{Var}L_\alpha=\mathbb EL_\alpha^2-(m_0+A)^2$, and $\varphi(x)$ is the conditional mean of $L_0^2-2m_0L_0$, so
$$
\operatorname{Var}L_\alpha-\Bigl(2-\frac\pi2\Bigr)=\mathbb E\bigl[\varphi(0)-\varphi(x);E\bigr]-A^2 .\tag{2}
$$

**Two bounds.** $\mu'=-s$ and $0<s\le1$, so $\mu(0)-\mu(x)\le x$. Next $s'=-4I$ with $I(x)=\int_0^\infty l^2e^{-l^2-2lx}dl\ge\frac{\sqrt\pi}4-2x\int_0^\infty l^3e^{-l^2}dl=\frac{\sqrt\pi}4-x$. So
$$
-\varphi'=8I-4s(m_0-\mu)\ \ge\ 2\sqrt\pi-8x-4\Bigl(m_0-\frac{\sqrt\pi}2+x\Bigr)=\sqrt\pi\,(4-2\sqrt2)-12x\ >\ 2.07-12x .
$$
For $0\le x\le0.08$ this is larger than $1$, so $\varphi(0)-\varphi(x)\ge x$.

**End.** Let $\alpha\le0.16$. On $E$ we have $x<\frac12\sqrt\tau\le\frac\alpha2\le0.08$. Let $e=\mathbb E[x;E]$. Then $e>0$, because $\tau>0$, and $e\le0.08$. By (2) and $A\le2e$
$$
\operatorname{Var}L_\alpha-\Bigl(2-\frac\pi2\Bigr)\ \ge\ e-4e^2\ \ge\ 0.68\,e\ >\ 0 .\qquad\blacksquare
$$

*Why the sign is clear.* To first order pinning adds $2x$ to the local time. It happens where $B(\frac12)$ is close to $0$, and there the local time is already larger than its mean ($\sqrt\pi$ against $\sqrt{\pi/2}$). So the variance grows by about $4x(\sqrt\pi-\sqrt{\pi/2})$ in the mean over $E$, and the correction is quadratic.

## 3. Free contacts

$n$ is fixed. $F_n$ is the empirical distribution function and $A$ the integral of a best histogram $H$. A *contact* is a point inside an occupied bin with $A=F_n$. The bins use every contact as a knot in $m^+$ for a flat density. The next lemma says that a very small tilt makes this necessary.

Let $g$ be a continuous piecewise linear density on $[0,1]$ with $\frac12\le g\le2$, linear with slope $\ne0$ on some intervals (*slopes*) and constant on the others (*flats*, taken maximal). $b_g$ is the number of its breakpoints. **The class $\mathcal T(g,\rho)$** consists of all densities $f=g+r$ with $r$ continuous, of variation at most $\rho$, $|r|\le\rho$, such that

* $r$ is constant on each slope,
* on each flat $S$ of $g$ there are $\kappa$ and $0<\delta\le\rho$ with $r(x)=\kappa+\delta\,(x+e(x))$, $|e|\le\rho$.

So $f$ is a tiny tilt on each flat, up to errors that are small against the tilt. The errors may be steps or bumps.

> **Lemma 3.** Let $f\in\mathcal T(g,\rho)$ with $\rho<\frac1{100n^2}$. A best histogram for $f$ has at most $4b_g$ contacts that lie strictly between observations, and none in a bin that lies in one flat or in one slope.

*Proof.* $\int(H-f)^2\le\int(1-f)^2$, so $\int H^2\le16$. For a bin of length $h$ with $k\ge1$ observations $\frac{k^2}{n^2h}\le16$. So $h\ge\frac1{16n^2}$, and the height is at most $\frac4{\sqrt h}\le16n$. Two contacts in the same bin that lie in different gaps between observations have distance at least $\frac1n/(16n)=\frac1{16n^2}$, and one gap has only one contact with a given bin.

Let $x$ be such a contact in the bin $(p,q)$. A knot at $x+z$ with the count $F_n(x)$ changes the loss by $2Hz\,(\bar f_{(p,x)}-\bar f_{(x,q)})+O(z^2)$, and $z$ may have both signs. So
$$
\bar f_{(p,x)}=\bar f_{(x,q)}=\bar f_{(p,q)} .\tag{3}
$$
*A bin in one flat.* The means of the function $x$ over $(p,x)$ and $(x,q)$ differ by $\frac{q-p}2$, and those of $e$ by at most $2\rho$. So (3) gives $q-p\le4\rho<\frac1{16n^2}$, a contradiction. *A bin in one slope:* $f$ is strictly monotone there, against (3).
*Three contacts $x_1<x_2<x_3$ of one bin in the same flat.* By (3) $\int_p^{x_i}(f-\bar f_{(p,q)})=0$, so $f$ has the same mean over $(x_1,x_2)$ and $(x_2,x_3)$. As before $x_3-x_1\le4\rho$, a contradiction. The same holds in a slope. So a bin has at most two contacts on each linear piece. The bins that meet more than one piece meet at most $2b_g$ pieces in all, each counted once for each bin. $\square$

*Contacts exactly at an observation.* For fixed $n$ there is an event $\mathrm{Bad}_n(\rho)$, that there are a line and three observations $X_i$ such that for each of them the line passes at height within $4\rho$ of $(X_i,\frac{i-1}n)$ or $(X_i,\frac in)$. Its probability tends to $0$ as $\rho\to0$, uniformly over densities below $3$: three such points with different $X_i$ are on one line with probability $0$.
Outside of it, a best histogram for $f\in\mathcal T(g,\rho)$ has at most two such contacts in all its bins that lie in one flat $S$. Namely, let $H_1$ be the mean of $H$ between the first and the last knot in $S$. The chord is not better than $H$, so $\int(H-H_1)^2\le2\int(H-H_1)(f-\kappa')$ over this stretch for each constant $\kappa'$, and $\int|H-H_1|\le2\sup_S|r-\kappa|\le4\rho$. So $A$ is within $4\rho$ of one line. A bin that meets several pieces has at most two such contacts, for the same reason.

> **Corollary 4.** Call the observation $X_i$ a *crossing* if $F_n(X_i-)\le A(X_i)\le F_n(X_i)$. If $\rho<\frac1{100n^2}$, then outside $\mathrm{Bad}_n(\rho)$ the number of bins with first observation in $I$ and the number of crossings in $I$ differ by at most $C(b_g)$, for each interval $I$ in a flat of $g$, and for all best histograms for all $f\in\mathcal T(g,\rho)$.

*Proof.* In an occupied bin $F_n-A$ is $0$ at both ends, falls between observations and jumps up at observations. So the number of crossings is one more than the number of contacts. $\square$

## 4. Two limits for one shape

Let $h$ be as $g$ in section 3, with flats $S_1,\dots,S_J$, $p_k=P(S_k)$, $p=\sum p_k$ and $q=1-p$.

> **Proposition 5 (no bumps).** There are $\rho(n)>0$ such that $\frac1n\operatorname{Var}m\to qv+p(2-\frac\pi2)$ for $m=m^\pm$, uniformly over $f\in\mathcal T(h,\rho(n))$.

*Proof.* This is the lemma `staircase` of [cantor-lean.md](cantor-lean.md), without the claim on normality and with $\mathcal T$ in place of "strictly increasing".

1. Fix $n$ and a sample. If $f\in\mathcal T(h,\rho)$ and $\rho$ is small, each list of contents that is best for $f$ is best for $h$ (`stable`). So $m^-(h)\le m^\pm(f)\le m^+(h)$.
2. Let $f_j\in\mathcal T(h,\rho_j)$, $\rho_j\to0$, with best histograms with the same contents. A subsequence has a limit $P$, best for $h$ with these contents. A contact of $P$ strictly between observations is transversal, so it is a limit of such contacts for $f_j$, inside of the same bin. By Lemma 3 $P$ has at most $4b_h$ of them. Add them all as knots. This does not change $H$, so the result is best for $h$, and it is full.
3. By `full_count` a full best histogram for $h$ has at least $m^+(h)-\epsilon\sqrt n$ bins, except with probability $\epsilon$, for $n\ge n(\epsilon)$. So, for $\rho$ small enough, depending on the sample, $m^\pm(f)\ge m^+(h)-\epsilon\sqrt n-4b_h$.
4. For fixed $n$ one $\rho(n)$ serves all samples outside an event of probability $n^{-4}$, where the counts are at most $n$. The laws of the samples from $f$ and $h$ differ by at most $n\rho(n)\le n^{-4}$. $(m^+(h)-m^-(h))^2/n$ is uniformly integrable (gap law, `gap_ui`), which takes care of the event of probability $\epsilon$. So $m^\pm(f)-m^+(h)=o(\sqrt n)$ in $L^2$. For $m^+(h)$ the variance is [V, Theorem 1], in Lean `hasNormalLimit`. $\square$

**Bumps.** Fix $\alpha\in(0,0.16]$. For $0<\varepsilon<\frac1{100}$ and a flat $S=[a,a+\ell]$ of $h$ with probability $p_S$ let
$$
G_S(x)=\frac{\sqrt{p_S}}\ell\cdot\frac\alpha{\sqrt\varepsilon}\,\beta\Bigl(\frac{(x-a)/\ell-\frac12}\varepsilon\Bigr),\qquad G=\sum_kG_{S_k},\qquad g_n=h+n^{-1/2}\Bigl(G-\int G\Bigr).
$$
For large $n$ this is again a density as in section 3. Its flats are the two parts of each $S_k$ on both sides of the bump.

> **Proposition 6 (bumps).** Let $c_0=\frac12\bigl(\operatorname{Var}L_\alpha-2+\frac\pi2\bigr)>0$. There is $\varepsilon_0>0$, which depends on $\alpha$ only, such that for each $h$ and each $\varepsilon\le\varepsilon_0$ there are $\rho(n)>0$ with
> $$\liminf_{n\to\infty}\ \inf_{f\in\mathcal T(g_n,\rho(n))}\frac{\operatorname{Var}m^\pm(f)}n\ \ge\ p\,\Bigl(2-\frac\pi2+c_0\Bigr).$$

## 5. Proof of Proposition 6

Let $\rho(n)\le n^{-3}$ be so small that $\Pr(\mathrm{Bad}_n(\rho(n)))\to0$. Take any $f=f_n\in\mathcal T(g_n,\rho(n))$. On the slopes of $h$ it differs from $h$ by constants of size $O(n^{-1/2})$. On a flat $S$ of $h$ it is a constant plus $n^{-1/2}G+r_n$ with $\sup|r_n|=o(n^{-1/2})$. $m$ is $m^+$ or $m^-$, with the tie rule of [V], which respects factorization at common knots. $W_n=n(F_n-F)$, where $F$ is the distribution function of $f$. $C$ may depend on $h$, $\varepsilon$, $\alpha$.

### Step 1: conditioning on the slopes

Let $\mathcal G$ be generated by the data outside $\bigcup S_k$ and by the numbers $N(S_k)$. Given $\mathcal G$ the samples in the $S_k$ are independent, and each is an independent sample from $f$ restricted to $S_k$.

On a slope next to $S_k$ the blocks of [V, section 4] have a length of order $n^{-1/3}$. By [V, Lemma 7] (fixed $n$, with the factor $\sqrt n$) one of the first $\log^3n$ inner blocks is decoupling, except with probability $C\sqrt n\,e^{-c(\log n)^{3/2}}$. This event is $\mathcal G$-measurable. By [V, Lemmas 5 and 6] all best histograms then have the same knot there, off an event of probability $Cn^{-9}$. (These lemmas use $f$ on this slope only, and there it is linear.)
So each $S_k$ has a knot $l_k$ on its left and $r_k$ on its right, at distance at most $n^{-1/3}\log^4n$, or an end of $[0,1]$. They are functions of $\mathcal G$, and they are knots of all best histograms, off an event of probability $O(n^{-9})$. There $m\le n$, so this event does not matter.

Let $M_k$ be the number of bins with first observation in $S_k$, computed from the problem on $[l_k,r_k]$ with knots at both ends. Given $\mathcal G$ it is a function of the sample in $S_k$. So the $M_k$ are independent given $\mathcal G$. By factorization
$$
m=\sum_kM_k+(\text{a function of }\mathcal G)+(\text{bins with first observation in }[l_k,r_k]\setminus S_k).
$$
The last number is $O(n^{1/3}\log^Cn)=o(\sqrt n)$ in $L^2$ by the envelope [V, (4)]. Hence
$$
\operatorname{Var}m\ \ge\ \mathbb E\operatorname{Var}(m\mid\mathcal G)\ \ge\ \Bigl(\Bigl(\sum_k\mathbb E\operatorname{Var}(M_k\mid\mathcal G)\Bigr)^{1/2}-o(\sqrt n)\Bigr)^2 .\tag{4}
$$
So it is enough to show, for one flat $S=S_k$ and $M=M_k$,
$$
\liminf_n\frac1{np_S}\,\mathbb E\operatorname{Var}(M\mid\mathcal G)\ \ge\ 2-\frac\pi2+c_0 .\tag{5}
$$

### Step 2: the cost on $S$

Write $x=a+\ell t$. On $S$ let $\lambda$ be the line between the values of $W_n$ at the two ends, and $y(t)=(W_n-\lambda)/\sqrt{np_S}$. Given $\mathcal G$, $y$ is up to $O(n^{-1/2})$ the normalized empirical process of $N(S)$ independent observations with a law that tends to the uniform one, with its ends tied to $0$. So **given $\mathcal G$, $y$ converges in law to a Brownian bridge $B$**, uniformly in the values of $\mathcal G$ with $N(S)\ge\frac12np_S$.

Fix a small $\omega$. Let $t_0$ be the last knot in $[l,a+\omega\ell]$ of the best histogram, and $t_1$ the first one in $[a+(1-\omega)\ell,r]$, both in the coordinate $t$. So $-o(1)\le t_0\le\omega$. The other knots between them lie in $(\omega,1-\omega)$. Compare with all other chains of this kind between the same two end knots. By the usual formula a bin $D$ costs $W_n(D)^2/|D|+n^2\int_D(f-\bar f_D)^2$. Divide by $nf_S$, where $f_S=p_S/\ell$ is the height of $h$ on $S$. **For all these chains at once the cost is**
$$
R+\mathcal J+o_P(1),\qquad \mathcal J=\sum_{\text{bins}}\Bigl[\frac{(\Delta y)^2}{\Delta t}+\frac{\alpha^2}\varepsilon\operatorname{SS}\bigl(\beta(\tfrac{t-1/2}\varepsilon)\bigr)\Bigr],\tag{6}
$$
where $\operatorname{SS}$ is the integral of the square of the function minus its mean over the bin, and $R$ is the same for all chains. Proof:

* *Noise.* Subtracting the line $\lambda$ changes the sum of $\frac{(\Delta y)^2}{\Delta t}$ by a number that depends on the two end knots only. The values of $y$ outside $[0,1]$ are defined by the same formula and tend to $0$, by continuity.
* *Bias on $S$.* $n^2\operatorname{SS}(n^{-1/2}G+r_n)=n\operatorname{SS}(G)+o(n)$, in the sum over all bins, since $\operatorname{SS}$ is the square of the norm of a projection. The factors in $G$ are chosen so that $n\operatorname{SS}(G)/(nf_S)$ is the second term in (6).
* *The parts outside $S$.* They have length $\lambda_n\le n^{-1/3}\log^4n$, and there $|f-f_S'|\le C\lambda_n$, where $f_S'=f_S+O(n^{-1/2})$ is the constant value on $S$ without $G$ and $r_n$. Such a part belongs to the first or the last bin, whose length is at least $\omega\ell$. In $\int\phi^2-\frac1{|D|}(\int\phi)^2$ with $\phi=f-f_S'$ the first integral over this part is the same for all chains, although $n^2$ times it can be of order $n$ and more. The contribution to $\int\phi$ is $O(\lambda_n^2+n^{-1/2}\lambda_n)=o(n^{-1/2})$, so it changes the second term by $o(n^{-1})$, that is $o(n)$ after the factor $n^2$. $\square$

So the best histogram has a chain with $\mathcal J\le\inf\mathcal J+o_P(1)$. **The large cost of the ends does not depend on what happens at the bump.** This is why no analysis of the ends is needed.

### Step 3: pinned or not

Let $T=\varepsilon^{-1/2}$ and $K=[\frac12-T\varepsilon,\frac12+\varepsilon+T\varepsilon]$, a window of length about $2\sqrt\varepsilon$ around the bump. Let $Q_{T}(y)$ be (1) with the path $\varepsilon^{-1/2}(y(\frac12+\varepsilon\,\cdot)-y(\frac12))$ and with knots in $[-T,1+T]$ only, and $Z=2y(\frac12)$. Below $\theta$ is a generic error that depends on $y$ and tends to $0$ in probability in the order $n\to\infty$, $\omega\to0$, $\varepsilon\to0$: sums of $\alpha^2/T$, and of $\omega$, $\sqrt\varepsilon$ and the oscillations of $y$ on $K$ and within $\omega$ of the ends, times powers of $1+\sup|y|$.

For a chain let $w$ be the function that is linear between its knots and equals $y$ there. The noise in $\mathcal J$ is $\int w'^2$.

* **(N) No knot in $K$.** One bin contains $K$. Since $\bigl(\int\beta\bigr)^2\le1$, its bias is at least $\alpha^2(1-\frac1{2T})$. So $\mathcal J\ge\int w'^2+\alpha^2-\theta$.
* **(Y) At least one knot in $K$.** Let $k_0\le k_1$ be the first and the last. Then
$$
\mathcal J\ \ge\ \int_{t_0}^{k_0}w'^2+\int_{k_1}^{t_1}w'^2+Q_T(y)-\theta\ \ge\ Z^2+Q_T(y)-\theta .\tag{7}
$$
  First inequality: the bins between $k_0$ and $k_1$ are the bins in (1). The part of the bump to the left of $k_0$, if there is one, lies in a bin of length at least $T\varepsilon$. Its bias is at least $\alpha^2$ times the integral of $\beta^2$ over this part, minus $\frac{\alpha^2}T$. This is what (1) charges outside $[x_0,x_r]$. The same holds on the right. Second inequality: by Cauchy and Schwarz the two integrals are at least $\frac{(y(k_0)-y(t_0))^2}{k_0-t_0}$ and $\frac{(y(t_1)-y(k_1))^2}{t_1-k_1}$, and both are $2y(\frac12)^2$ up to $\theta$.
* **Upper bounds.** The chain without inner knots has $\mathcal J\le\alpha^2+\theta$. A chain in $K$ that is nearly best in (1), with one bin on each side to $t_0$ and $t_1$, has $\mathcal J\le Z^2+Q_T(y)+\theta$.

So $\inf\mathcal J=\min(\alpha^2,Z^2+Q_T(y))$ up to $\theta$. Let $\tau_n=\alpha^2-Q_T(y)$. If $Z^2<\tau_n-3\theta$, the best chain has a knot in $K$, and the excess of $\int w'^2$ over the two straight lines is at most $2\theta$. If $Z^2>\tau_n+3\theta$, it has no knot in $K$, and $\int w'^2\le2\theta$. The excess over a straight line is the energy of the difference. So, **with $w_*$ the broken line through $(0,0)$, $(\frac12,y(\frac12))$, $(1,0)$ if $Z^2<\tau_n$, and $w_*=0$ if not,**
$$
\sup|w-w_*|^2+\int|w'-w_*'|^2\le C\theta\quad\text{on }[\gamma,\tfrac12-\gamma]\cup[\tfrac12+\varepsilon+\gamma,1-\gamma],\tag{8}
$$
for fixed $\gamma>0$ and small $\omega,\varepsilon$, except if $|Z^2-\tau_n|\le3\theta$.

### Step 4: the law of the decision

**Lemma 7.** *For fixed $\varepsilon$, $Q_T$ is continuous in the path for the supremum norm.*

*Proof.* Let $Q^\kappa_T$ be the infimum over chains whose bins have length at least $\kappa$, for small $\kappa$. It is continuous, uniformly on bounded sets of paths. Clearly $Q_T\le Q_T^\kappa$. In the other direction take a chain and join bins from left to right until each group has length at least $\kappa$ (the last group may join the one before; if the whole chain is shorter than $\kappa$, keep only $x_0$, which costs at most $C\kappa$ more). Then a group is a stretch of length less than $2\kappa$ and one more bin of some length $h_2$.
Joining does not raise the noise, by Cauchy and Schwarz. It raises the bias of a group by at most the bias inside the short stretch, at most $C\kappa^3$, plus $2\kappa\,\alpha^2$ times the square of the difference of the two means, which is at most $C(\kappa+h_2)$ and at most $C$, as $\beta$ is Lipschitz. At most $\frac C\kappa$ groups meet the bump. Those with $h_2\le\sqrt\kappa$ add at most $C\kappa\cdot\kappa$ each, and at most $C\kappa^{-1/2}$ groups are longer and add at most $C\kappa$ each. So $Q_T^\kappa\le Q_T+C\sqrt\kappa$. $\square$

So $(y,Q_T(y))\Rightarrow(B,Q_T(B))$ as $n\to\infty$, given $\mathcal G$. Let now $\varepsilon\to0$. Given $B$ outside $(\frac12-\varepsilon^{1/4},\frac12+\varepsilon^{1/4})$ and $B(\frac12)$, the path $\varepsilon^{-1/2}(B(\frac12+\varepsilon\,\cdot)-B(\frac12))$ on $[-T,1+T]$ is a piece of two bridges of length $\varepsilon^{-3/4}$ in this scale. The window has length $O(\varepsilon^{-1/2})$, which is much shorter, so its law is close to that of $W$ in total variation, except with small probability.
Also $Q_T(W)\downarrow Q_\alpha$ as $T\to\infty$. So $\tau_n$ converges in law to $\tau$, **and it becomes independent of $y$ outside each neighbourhood of $\frac12$ and of $y(\frac12)$.** The limit of $Z^2-\tau_n$ is $4B(\frac12)^2-\tau$ with independent terms. It has no atoms, so the exceptional case after (8) has a probability that tends to $0$.

### Step 5: the count

On the two intervals in (8) $f$ is flat up to $o(n^{-1/2})$. By Corollary 4 $M$ is there the number of crossings, up to $C$. By [V, section 7, items 2 to 5] the number of crossings of $W_n$ with a curve, divided by $\sqrt{np_S}$, is within a small error of $\int\rho_\eta(y-w)\,dt$, uniformly over all curves of bounded energy ($\rho_\eta$ is a fixed approximate identity of width $\eta$). By (8) $w$ may be replaced by $w_*$. The bins with first observation in the rest of $S$ have an $L^2$ norm of at most $C'\sqrt{np_S(\gamma+\varepsilon)}$ by the envelope [V, Lemma 1], with an absolute $C'$: pieces of $S$ whose length is a fixed fraction of $\varepsilon\ell$ near the bump, and of $\gamma\ell$ elsewhere, satisfy its hypothesis.
So $M/\sqrt{np_S}$ is within a small error, in probability, of a functional $\Lambda(y)$, where the error tends to $0$ in the order $n\to\infty$, $\omega\to0$, $\varepsilon\to0$, then $\gamma,\eta\to0$. In the same order $\Lambda(y)\Rightarrow L_\alpha$, by step 4 and the definition of $L_\alpha$.

*In other words: for each $\zeta>0$ there is $\varepsilon_0(\zeta)$ such that for each $\varepsilon\le\varepsilon_0(\zeta)$ and all large $n$ the conditional law of $M/\sqrt{np_S}$ given $\mathcal G$ is within $\zeta$ of the law of $L_\alpha$ in a metric for weak convergence, except on an event in $\mathcal G$ of probability $\zeta$.* The scaled problem on $S$ does not depend on $S$, so $\varepsilon_0(\zeta)$ depends on $\alpha$ and $\zeta$ only.

**End of the proof.** For independent copies $L,L'$ of $L_\alpha$ choose $R$ with $\frac12\mathbb E\min((L-L')^2,R)\ge\operatorname{Var}L_\alpha-\frac{c_0}2$. The left side is continuous in the law of $L$. If two copies of $M$ are independent given $\mathcal G$, then $\operatorname{Var}(M\mid\mathcal G)$ is half of the conditional mean of the square of their difference. So for small $\zeta$ and large $n$
$$
\frac1{np_S}\mathbb E\operatorname{Var}(M\mid\mathcal G)\ge\operatorname{Var}L_\alpha-c_0=2-\frac\pi2+c_0 .
$$
This is (5), and (4) gives the proposition. No upper bound and no uniform integrability is needed here. $\blacksquare$

## 6. The density

*Proof of Theorem 2.* Fix $\alpha=0.16$, $c_0$ and $\varepsilon_0$ as in Proposition 6. Let $\eta_0<\frac12$ satisfy $\eta_0\,(v+2-\frac\pi2+c_0)\le\frac{c_0}2$, and $0<\eta\le\eta_0$. Start with $g_0=1$. Suppose that $g_{K-1}$ is given, a continuous piecewise linear density. $F_{K-1}$ is the union of its flats. Stage $K=1,2,\dots$ has three steps.

**(a) Steps.** Divide each flat of $g_{K-1}$ into equal cells of length at most $\ell_K$. In each cell mark the last part, of relative length $\eta_K=2^{-K-3}\eta$, as a *rise*. $\psi_K$ is continuous, $\psi_K(0)=0$, with slope $\frac1{\eta_K}$ on the rises and slope $0$ elsewhere. So on each flat of $g_{K-1}$
$$
|\psi_K(x)-\kappa-x|\le\ell_K\quad\text{for a constant }\kappa,\qquad\psi_K\text{ is constant on each slope of }g_{K-1}.\tag{9}
$$
Let $h_K=g_{K-1}+\delta_K(\psi_K-\int\psi_K)$. Choose $n_K'\ge K$ so large that Proposition 5 holds for $h_K$ at $n=n_K'$ with error $\frac1K$, with some $\rho_K'=\rho(n_K')$.

**(b) Smaller steps.** Do the same once more, on the flats of $h_K$, with smaller cells $\ell_K'$ and a smaller height $\delta_K'$. The result is $\tilde h_K$. (This makes the next change of $h_K$ a tilt, as the class $\mathcal T(h_K,\rho_K')$ requires, and not a bump.)

**(c) Bumps.** Let $\varepsilon_K=2^{-K-3}\eta\,\varepsilon_0$ and $g_K=\tilde h_K+n_K^{-1/2}(G-\int G)$, with a bump of relative length $\varepsilon_K$ in the middle of each flat of $\tilde h_K$. Choose $n_K>n_K'$ so large that Proposition 6 holds for $\tilde h_K$ at $n=n_K$ with error $\frac1K$, with some $\rho_K=\rho(n_K)$.

**Order of the choices.**
$$\ell_K\to\delta_K\to n_K'\to\rho_K'\to\ell_K'\to\delta_K'\to n_K\to\rho_K\to\ell_{K+1}\to\delta_{K+1}\to\cdots$$
Each one is as small, or as large, as the earlier ones require. The requirements are:

* each change of the density has size and slope at most $2^{-K-3}\eta$. The slopes in (a) and (b) are $\delta/\eta_K$, and those in (c) are $n_K^{-1/2}$ times a number that depends on $\tilde h_K$ and $\varepsilon_K$,
* the limit $f$ is in $\mathcal T(h_K,\rho_K')$ and in $\mathcal T(g_K,\rho_K)$.

*The second requirement can be met.* All later changes are constant on the slopes of $h_K$ (of $g_K$). On a flat the next change is by (9) $\delta(x+e)$ plus a constant, with $|e|\le\ell$, and its variation is at most $\delta$. Here $(\ell,\delta)$ is $(\ell_K',\delta_K')$ for $h_K$ and $(\ell_{K+1},\delta_{K+1})$ for $g_K$. All changes after that can be made smaller than $\delta\ell$ together, in size and variation, since $n_K$, $\delta_{K+1}$ and so on are chosen later. So it is enough that $\ell$ and $\delta$ are small.

**The limit.** $f=\lim g_K$ exists uniformly, $|f-1|\le\eta$. A slope is never changed again, so at almost every point at most one of the changes has a slope, and $|f'|\le\eta$ almost everywhere. $f$ is Lipschitz.
The slopes have total length at most $\sum_K(2\eta_K+\varepsilon_K)\le\frac38\eta$ and $f\le\frac32$, so $q=P\{f'(X)\ne0\}\le\eta$. The flats of $g_K$ have lengths that tend to $0$. So each interval contains a part of a slope, and $f$ is constant on no interval.

**The variances.** By Proposition 5 $\operatorname{Var}m/n$ is at $n=n_K'$ at most $\eta v+2-\frac\pi2+\frac1K$. By Proposition 6 it is at $n=n_K$ at least $(1-\eta)(2-\frac\pi2+c_0)-\frac1K$. The difference is at least $c_0-\eta(v+2-\frac\pi2+c_0)-\frac2K\ge\frac{c_0}2-\frac2K$. $\blacksquare$

## 7. Numbers

All programs are new: [sim/varconst](../sim/varconst/README.md). Standard errors are in brackets.

### The constant of the bump

*From (1).* $W$ on a grid of 161 knots, dense near the bump and out to distance 400, 20,000 paths, and formula (2) with the exact conditional moments.

| $\alpha$ | 0.16 | 0.5 | 1 | 1.5 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Probability of pinned | 0.11 | 0.35 | 0.64 | 0.84 | 0.94 | 0.996 | 1.000 |
| $\operatorname{Var}L_\alpha$ | 0.436 | 0.483 | **0.537** | 0.523 | 0.479 | 0.434 | 0.429 |

The Monte Carlo errors are below $10^{-4}$. The grid for the knots makes $Q_\alpha$ a little too large, which is not included. For $\alpha\to0$ and $\alpha\to\infty$ the value is $2-\frac\pi2=0.429$, as it must be. The proof covers $\alpha\le0.16$, where the gain is only $0.007$. The best value in the table is a gain of about $0.108$, or 25 percent.

*From samples.* One flat piece $[0,1]$ with one bump of width $\varepsilon$, $n$ observations, knots found by dynamic programming with refinement.

| $n$ | $\alpha$ | $\varepsilon$ | Samples | $\operatorname{Var}m^+/n$ | Limit |
|---:|---:|---:|---:|---:|---:|
| 1000 | 0 | | 2000 | 0.410 (0.014), exact 0.416 | 0.429 |
| 1000 | 0.5 | 0.05 | 5000 | 0.473 (0.009) | 0.483 |
| 1000 | 1 | 0.05 | 5000 | 0.526 (0.010) | 0.537 |
| 1000 | 2 | 0.05 | 5000 | 0.477 (0.010) | 0.479 |
| 3000 | 1 | 0.05 | 4000 | 0.525 (0.011) | 0.537 |
| 3000 | 1 | 0.02 | 2500 | 0.531 (0.015) | 0.537 |

So the effect is large and visible at $n=1000$, and it agrees with (1).

### The constant $v$

The local model of [local-model.md](local-model.md): a Poisson process of rate $N$ on $[0,60]$, bin cost $\frac{h^3}{12}+\frac{(k-Nh)^2}{Nh}$. A new program, without code from the repository: dynamic programming over all observations (both counts) and one point in each gap, then 7 or 8 rounds in which the points in the gaps move to the crossings with the present curve. Five units at each end are left out. $V_{8}$ is the sum of the covariances of unit cells up to distance 8, and "total" is the variance of the count in the 50 units, divided by $50N$.

| $N$ | Windows | $V_4/N$ | $V_{8}/N$ | Total |
|---:|---:|---:|---:|---:|
| 100 | 10,000 | 0.361 (0.002) | 0.366 (0.004) | 0.365 (0.005) |
| 300 | 4,000 | 0.366 (0.004) | 0.376 (0.005) | 0.372 (0.008) |
| 1000 | 520 | 0.369 (0.008) | 0.383 (0.014) | 0.384 (0.024) |

* **At each of these $N$ the ratio is below $0.429$**, by 15, 10 and 3 standard errors.
* **The limit is less clear.** The values rise a little with $N$. A constant fits $V_8/N$ ($0.371\pm0.003$). With a correction $N^{-1/2}$ the limit is $0.390\pm0.012$, with $N^{-1/3}$ it is $0.398\pm0.017$. The form of the correction is not known. For flat pieces the same ratio is below its limit by about $0.42/\sqrt N$, with $N$ observations, so a correction of this kind is not absurd.
  I would say **$v=0.38$, between $0.36$ and $0.42$**. It is very likely below $0.429$, but the margin is only about two of the larger errors, and this includes a judgment on the extrapolation.
* **Why other programs gave $0.43$ to $0.45$.** The knots of a best histogram are often strictly inside of a gap between observations. A program with knots at observations only, or on a coarse set, gets a rougher curve that crosses the data more often. At $N=100$ and 600 windows the count is too large by about 9, 7, 4 and 3 percent, and $V_4/N$ is $0.439$, $0.422$, $0.402$ and $0.386$ $(0.013)$, for 0, 1, 3 and 7 fixed points in each gap. The refined value is $0.361$. This explains the size of the discrepancy. I did not rerun the program `profiles.cpp` itself.
* **The new program is not exact either.** Two runs from different starting points end at losses that differ by up to $0.01$, of a total of about $13$, and at counts that differ by about 6 in 415. The means agree. If this is independent noise, it adds about $0.003$ to $V/N$ at $N=100$ and $0.002$ at $N=300$. The certified values in local-model.md are $0.381$ $(0.010)$, $0.367$ $(0.008)$ and $0.357$ $(0.016)$ for the same $N$, which agrees.

## 8. How it fits the Lean files

The theorem to state is

> for every $\eta>0$ there is $f$ with `NearOne η f`, Lipschitz on $[0,1]$ and constant on no interval, such that $\frac1n\operatorname{Var}m^\pm$ has no limit in $\mathbb R$.

1. **Section 3.** `NearTo g δ f` asks that $f$ is strictly increasing, and this is used only through `no_meet` (no free contacts), as far as I see from the statements. Replace it by the class $\mathcal T(g,\rho)$, and `no_meet` by Lemma 3, which is a few lines. Then `near_full` gives a best list for $g$ with at most $4b_g$ contacts. Adding them as knots gives a full list, and `full_count` applies.
2. **Proposition 5** is then `stair_error` with one more term $4b_g/\sqrt n$. The lemma `clt` for small steps is not needed for the variance.
3. **Theorem 1** is calculus and one property of Brownian motion ($\tau>0$). To avoid Brownian motion one can use the vector of increments over a fixed finite grid of knots, because only $\tau\le\alpha^2$ and $\tau\not\equiv0$ matter for the sign.
4. **Proposition 6** is the new work, and it is the large part. It needs shared knots near the ends of the flats (`Zone.zoneCuts`), the count along a given curve (`flat_limit`, or the tube lemmas of `CountClt`), and steps 2 to 4 above. Only a lower bound for the variance is needed, so no moments.
5. **The tower** is simpler than `SlowTower`: no waves, and all functions are piecewise linear.

## 9. What is open, and the weakest points

**Open**

* **$v\ne2-\frac\pi2$ is not proved.** I have no exact formula for $v$ and no upper bound near $0.43$. Theorem 2 needs neither.
* The same for a *strictly increasing* density, or for a $C^1$ density. The bump is not monotone. For monotone shapes, for example one step that is just visible, I found no expansion with a clear sign. The cost of a bin that ignores a step grows with the length of the bin, so the decision is not made at one place, and for a small step the first order effect on the count seems to vanish. In [cantor-densities.md](cantor-densities.md), section 4, stairs show no visible difference from $0.43$.
* An upper bound for $\operatorname{Var}m/n$ at $n_K$, and the limit law there. It should be normal with variance near $qv+(1-q)\operatorname{Var}L_\alpha$.

**Weakest points, in this order**

1. **Section 5, step 5.** It quotes items 2 to 5 of [V, section 7] for the broken line in place of one line. The statement there is uniform over curves of bounded energy, so this should be harmless, but the order of the limits ($n$, $\omega$, $\varepsilon$, then $\gamma,\eta$) should be read again.
2. **Section 5, step 1.** It uses the forced knots of [V] for a density that depends on $n$. On the slopes it is the fixed linear function plus a constant that tends to $0$, and Lemmas 5 to 7 there use nothing else, but they were written for a fixed $f$.
3. **Section 5, step 2.** The claim that the cost of the ends is the same for all chains that are compared. It rests on fixing the two knots $t_0,t_1$ first.
4. **Proposition 5** relies on `full_count` and `gap_ui`. I read the statements in Lean and not the proofs.

The simulation with samples in section 7 is an independent check of Proposition 6 for one flat piece, but with forced knots at the ends and not with slopes.
