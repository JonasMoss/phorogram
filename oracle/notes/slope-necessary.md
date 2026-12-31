# A sharp histogram knows the slope

*By an AI agent. Theorem 1 for slopes in a compact set and the three corollaries are verified in [Lean](../lean/SlopeNeeded.lean), see [section 4](#4-in-lean). Theorem 1 for all slow slopes, with constants that depend on the regularity of the blocks only, is a paper proof. An AI [referee](../reviews/slope-necessary-referee.md) found it correct and complete. Section 5 (why the conditions are there) is on paper only. Section 6 is a [simulation](../sim/slope/necessary/gap.cpp).*

**Question.** Does a histogram rule need a pilot, at least of $f'$, to reach the oracle's constant?

**Answer.** Not as a step in the computation: the [penalized rule](penalized-sharp.md) and the [residual rule](../INTRINSIC-LEAN.md#the-rule-without-a-budget) have none. But every sharp rule *acts as if* it had one, and the pilot is right:

1. A sharp histogram is nearly the best one for the slope $f'$, and for no other slope that varies slowly compared with the bins, up to sets where $f'=0$ (Theorem 1).
2. So a rule that fits to a slowly varying slope $\hat s$ is sharp only if $\hat s\to f'$ in measure on $\{f'\ne0\}$ (Corollary 1). If $f'\ne0$ almost everywhere and $\hat s$ is tight in $L^2$, this is also enough, with a slowly growing bound on the bins (Corollary 2).
3. From the sample and the histogram of any sharp rule, whatever it computes, $f'$ can be read off on $\{f'\ne0\}$: ask for which slope in a compact set that contains $f'$ this histogram is best (Corollary 3).

"Slowly varying" cannot be dropped: every histogram is the best one for its own slope. The restriction to $\{f'\ne0\}$ seems to be needed too, but this is not proved (section 5).

**What would be an empty statement.** For fixed $f\in H^1[0,1]$ there are consistent estimates of $f'$, whether or not a rule uses them. So "if a sharp rule exists, then $f'$ can be estimated" says nothing. The statements here are about the histogram that the rule returns.

## 1. Setting

$f\in H^1[0,1]$ is a density, not uniform, $\varepsilon=n^{-1/3}$, $L(H)=\int(H-f)^2$. Histograms have the heights $N_I/(n|I|)$ and $G_H(x)=F_n(x)-\int_0^xH$. For $s\in L^2[0,1]$ let
$$
K_s(H)=\int H^2-2\int G_H\,s,\qquad D_s(H)=K_s(H)-\inf_{\mathcal H}K_s .
$$
$K_s$ is the criterion of a rule that fits to a pilot with slope $s$, and $L=K_{f'}+\text{const}$ ([identity](knot-density-slope.md#1-the-identity)). In the same way $K_s(H)=\|H-S\|^2+\text{const}$ for $S(x)=\int_0^xs$, where the constant depends on the sample and $s$ but not on $H$. So $D_s$ compares the distances of histograms from the pilot $S$, and Theorem 1 says: **no histogram is nearly the closest one both to $f$ and to $S$, unless $S'\approx f'$ where $f'\ne0$.** $\mathcal H=\mathcal H_n$ is the set of all histograms, or of those with bins of length at most $w_n$, where $w_n/\varepsilon\to\infty$. So $D_{f'}(H)=L(H)-\inf_{\mathcal H}L\le L(H)-L_*$. $\widehat H$ is *sharp* if $n^{2/3}(L(\widehat H)-L_*)\to0$ in probability. This is weaker than convergence in mean.

**Slow slopes.** Cut $[0,1]$ into blocks of length $A\varepsilon$. For $s\in L^2$ a block $\mathfrak B$ is *$\rho$-regular* if $\varepsilon^{-1}\int_{\mathfrak B}|s-\bar s_{\mathfrak B}|^2\le\rho^2$. Random slopes $\hat s_n$ are **slow** if for all $A,\rho>0$ the fraction of blocks that are not $\rho$-regular tends to zero in probability.

* If $\hat s_n$ lies in a fixed compact subset of $L^2[0,1]$, it is slow: the fraction is at most $CA\|\hat s_n-Q\hat s_n\|^2/\rho^2$ with $Q$ the block means, and $\sup_{\mathcal K}\|s-Qs\|\to0$. The same holds if for every $\eta>0$ there is a compact set that contains $\hat s_n$ with probability at least $1-\eta$. So every fixed slope and every sequence that converges in $L^2$ in probability is slow.
* Step functions on a grid of width $h_n$ are slow if $h_n/\varepsilon\to\infty$.
* The slope of a kernel estimate with bandwidth $b\asymp\varepsilon$ is not slow. Its noise is of order one and changes from bin to bin.

> **Theorem 1.** For all $\delta,\eta>0$ there are $c,A,\rho>0$, depending on $f,\delta,\eta$, such that for large $n$ (depending also on the sequence $w_n$) the following holds with probability at least $1-2\eta$. For **all** $H\in\mathcal H$ and **all** $s\in L^2[0,1]$ for which at most a fraction $\eta$ of the blocks of length $A\varepsilon$ is not $\rho$-regular,
> $$|\{f'\ne0,\ |s-f'|\ge2\delta\}|\ge8\eta\quad\Longrightarrow\quad D_{f'}(H)+D_s(H)\ \ge\ c\,n^{-2/3}.$$

$s$ and $H$ may depend on the sample in any way.

> **Corollary 1 (necessity).** Let $\hat s_n$ be slow and $\widehat H_n\in\mathcal H$ with $n^{2/3}D_{\hat s_n}(\widehat H_n)\to0$ in probability, so $\widehat H_n$ is a fit to the slope $\hat s_n$. If $\widehat H_n$ is sharp, then $\hat s_n\to f'$ in measure on $\{f'\ne0\}$, in probability.

> **Corollary 2 (equivalence).** Let $f'\ne0$ almost everywhere, and let $\hat s_n$ be tight in $L^2[0,1]$: for every $\eta>0$ there is a compact set that contains $\hat s_n$ with probability at least $1-\eta$ for large $n$. There are $\beta_n\to\infty$ such that the histograms with bins of length at most $\beta_n\varepsilon$ that minimize $K_{\hat s_n}$ up to $o(n^{-2/3})$ are sharp, **if and only if** $\|\hat s_n-f'\|_2\to0$ in probability.

> **Corollary 3 (every sharp rule has a pilot).** Let $\widehat H_n$ be any sharp rule and $\mathcal K\subset L^2[0,1]$ compact with $f'\in\mathcal K$. Let $\mathcal H$ be the set of all histograms and let $\hat s_n\in\mathcal K$ minimize $s\mapsto D_s(\widehat H_n)$ over $\mathcal K$, up to $o_P(n^{-2/3})$. Then $n^{2/3}D_{\hat s_n}(\widehat H_n)\to0$ and $\hat s_n\to f'$ in measure on $\{f'\ne0\}$, in probability.

$D_s(\widehat H_n)$ is computed from the sample and $\widehat H_n$ alone. In words: which slope would make this histogram a good choice? For a sharp rule the answer is $f'$.

*Proof of the corollaries.* 1. If not, there are $\delta,\eta>0$ and a subsequence with $P(|\{f'\ne0,|\hat s_n-f'|\ge2\delta\}|\ge8\eta)\ge8\eta$. A smaller $\eta$ keeps this true. By Theorem 1, $D_{f'}(\widehat H_n)+D_{\hat s_n}(\widehat H_n)\ge cn^{-2/3}$ with probability at least $5\eta$ along it. Both terms are $o_P(n^{-2/3})$, a contradiction.

2. If $\|\hat s_n-f'\|\to0$ in probability, there are $e_n\to0$ with $P(\|\hat s_n-f'\|^2>e_n)\to0$. Replace $\hat s_n$ by $f'$ on this event, which does not matter for convergence in probability. Take $\beta_n\to\infty$ with $\beta_n^4e_n\to0$ and use the [corollary on growing caps](knot-density-slope.md#2-a-consistent-slope-is-enough). It gives the oracle's limit for the mean, and this implies sharpness in probability, because $L-L_*\ge0$. $\beta_n$ depends on $f$ and on how fast $\hat s_n$ converges. Conversely use Corollary 1. On a compact set convergence in measure implies convergence in $L^2$.

3. $D_{\hat s_n}(\widehat H_n)\le D_{f'}(\widehat H_n)+o(n^{-2/3})=o_P(n^{-2/3})$, because $f'\in\mathcal K$. Use Corollary 1. $\square$

**Nearly sharp rules.** Theorem 1 is quantitative. If a fit to a slow slope has $L(\widehat H)-L_*<c\,n^{-2/3}$, then its slope is within $2\delta$ of $f'$ on $\{f'\ne0\}$, up to measure $8\eta$. The proof gives a tiny $c$. Section 6 has realistic numbers.

## 2. Why: one histogram cannot serve two slopes

$K_s(H)$ is affine in $s$. So $V(s)=\inf_{\mathcal H}K_s$ is concave, and on every sample
$$
\inf_{H\in\mathcal H}\{D_s(H)+D_t(H)\}=2V\Big(\frac{s+t}2\Big)-V(s)-V(t)\ \ge0 .\tag{1}
$$
Theorem 1 says that for $t=f'$ this is not only nonnegative but at least of order $n^{-2/3}$, the order of the risk itself.

The reason is the noise. In a window of a few bins let the path of $F_n$ oscillate between two parabolas, with second derivatives $a=f'$ and $s$. Edges where the path touches the first parabola give a histogram close to a line of slope $a$. Edges where it touches the second one give a line of slope $s$. Both are possible, so the sample does not decide. But no function is close to both lines. Such windows are rare, but they make up a positive fraction.

## 3. Proof of Theorem 1

**Local units.** At a point $x_0$ write $x=x_0+u\varepsilon$ and measure heights in units $\varepsilon$ relative to $f(x_0)$. Then a slope keeps its value, and $n\int(\cdot)^2dx$ becomes $\int(\cdot)^2du$. Let $\Phi_0(u)=(f(x_0+u\varepsilon)-f(x_0))/\varepsilon$ and
$$
Z(u)=\frac{(F_n-F)(x_0+u\varepsilon)-(F_n-F)(x_0)}{\varepsilon^2}.
$$
The local height of a bin is the increment of $Y(u)=Z(u)+\int_0^u\Phi_0$ divided by its local length.

*Comparison.* Let $H,H'$ have the edges $p<q$ in common and agree outside of $[p,q]$. For every $m\in L^2$ let $M(u)=\int_0^um(x_0+v\varepsilon)dv$. By parts, since $\int_p^q(H-H')=0$, for every constant $\gamma$
$$
n\{K_m(H)-K_m(H')\}=\int_p^q(H-M-\gamma)^2du-\int_p^q(H'-M-\gamma)^2du .\tag{2}
$$
For $m=f'$, $M=\Phi_0$.

**Constants.** They are chosen in this order. Let $S=\max(1,\sup f)$.

1. $0<\omega_0<\Lambda$ and $\mathrm{lo}>0$ such that $\{f'\ne0\}\setminus\{\omega_0\le|f'|\le\Lambda,\,f\ge\mathrm{lo}\}$ has measure at most $\eta/2$. This is possible since $f'=0$ almost everywhere on $\{f=0\}$.
2. $A_1\ge1$ depending on $S$, see the good windows below. $B\ge1$ with $\omega_0^2B^{5/2}\ge5\cdot10^4A_1^2$. $L=200B$.
3. We may assume $\delta\le10^{-6}\omega_0$, since a smaller $\delta$ makes the assumption on $s$ weaker. Let $g=\delta^2L^3/200$.
4. $h=L/N$ with $N$ even and large, then $\kappa\le1$, $\omega$ and $\rho$ small. How small is said where they are used.
5. $k$ (number of windows), then $D\ge4(L+2B)$ (their distance), then $A$ (block length).

Let $K$ be the set of $x_0\in(r,1-r)$ with $\omega_0\le|f'(x_0)|\le\Lambda$, $f(x_0)\ge\mathrm{lo}$ and
$$
|f(y)-f(x_0)-f'(x_0)(y-x_0)|\le\omega|y-x_0|\quad\text{for }|y-x_0|\le r .\tag{3}
$$
$f$ is differentiable almost everywhere. So for some $r>0$ the set $K$ has all of $\{f'\ne0\}$ up to measure $\eta$. For $x_0\in K$ let $a=f'(x_0)$. By (3) $\Phi_0(u)=au+e(u)$ with $|e(u)|\le\omega|u|$ for $|u|\varepsilon\le r$.

**Good windows.** Let $\tau\in\{+1,-1\}$. Let $\zeta_\tau$ be the path on $[-B,L+B]$ that is zero outside of $(0,L)$, is linear between the points $ih$, is zero at $ih$ for even $i$, and equals $\tau\frac\delta2u(u-L)$ at $u=ih$ for odd $i$. So it oscillates between $0$ and $\tau\frac\delta2u(u-L)$. The window at $x_0$ is *$\tau$-good* if

* (a) $|Z-\zeta_\tau|\le\kappa$ on $[-B,L+B]$,
* (b) $|Z(L+B+v)-Z(L+B)|\le A_1(1+v)^{3/4}$ and $|Z(-B-v)-Z(-B)|\le A_1(1+v)^{3/4}$ for all $v\ge0$ in the domain.

> **Lemma 1 (one window).** Let the window at $x_0\in K$ be $\tau$-good, $n$ large. Let $s\in L^2$ and $t\in\mathbb R$ with $\tau(t-a)\ge\delta$ and $\varepsilon^{-1}\int|s-t|^2\le\rho^2$ over the window. Let $H\in\mathcal H$. Then one of the following holds.
>
> 1. A bin of $H$ contains $[-B,0]$ or $[L,L+B]$.
> 2. There is $H'\in\mathcal H$ that differs from $H$ only between two edges in the window, with $K_{f'}(H)-K_{f'}(H')\ge g/n$.
> 3. The same with $K_s$ in place of $K_{f'}$.

*Proof.* Let 1 fail. Let $p$ be the last edge of $H$ in $[-B,0]$ and $q$ the first one in $[L,L+B]$. Let $\tau=1$, the other case is the same. Let $\theta=\delta/(t-a)\in(0,1]$ and $m=(1-\theta)f'+\theta s$. So $m$ is close to the constant $a+\delta$: in (2)
$$
M(u)=(a+\delta)u+e_1(u),\qquad|e_1|\le2\omega L+\rho\sqrt{2L}.
$$
Let $\psi(u)=(a+\delta)u-\frac{\delta L}2$, the derivative of $\frac a2u^2+\frac\delta2u(u-L)$. On $[0,L]$
$$
\|\Phi_0-\psi\|\ge\delta\|u-\tfrac L2\|-\omega L^{3/2}=\Big(\frac\delta{\sqrt{12}}-\omega\Big)L^{3/2}\ge\frac\delta4L^{3/2}.
$$
So $H$ has distance at least $\frac\delta8L^{3/2}$ on $[0,L]$ from $\Phi_0$ or from $\psi$.

*From $\Phi_0$.* Let $H'$ have, between $p$ and $q$, the edges $ih$ with $i$ even, except those within $h$ of $p$ or $q$. Its bins there have length between $h$ and $6h$. At all these edges and at $p,q$, $|Y-\frac a2u^2|\le\kappa+2\omega L^2$, because $\zeta_\tau=0$ there. So $|H'-\Phi_0|\le C(\Lambda h+(\kappa+\omega L^2)/h)$ on $[p,q]$. If $h$ is small, and then $\kappa,\omega$, the squared norm over $[p,q]$ is at most $\delta^2L^3/256$. By (2) with $m=f'$, $\gamma=0$, the gain is at least $\delta^2L^3(\frac1{64}-\frac1{256})\ge g$. This is case 2.

*From $\psi$.* Let $H'$ have, between $p$ and $q$, the edges $0$ and $L$, the points $ih\in(0,L)$ with $i$ odd, and the points $ih$ outside of $[0,L]$, except those within $h$ of $p$ or $q$. Then

* inside $[0,L]$, $Y$ at the edges is $\frac a2u^2+\frac\delta2u(u-L)$ up to $\kappa+2\omega L^2$, so $|H'-\psi|$ is small as before,
* on $[p,0]$ and $[L,q]$, $H'$ is close to $au$ in the same way, and $|\psi-au|\le\delta(\frac L2+B)=0.505\,\delta L$. The two pieces have total length at most $2B=\frac L{100}$. They contribute at most $0.0026\,\delta^2L^3$, plus small terms,
* if $p$ is within $h$ of $0$, or $q$ of $L$, there is one bin of length at most $6h$ over this end. There $|H'-\psi|\le C\delta L$ plus small terms, and the contribution is at most $C\delta^2L^2h$.

So $\|H'-\psi\|^2\le\frac{\delta^2L^3}{300}$ on $[p,q]$. With (2) for $m$ and $\gamma=-\frac{\delta L}2$, and $e_1$ small, $n\{K_m(H)-K_m(H')\}\ge\delta^2L^3(\frac1{64}-\frac1{300})-\dots\ge g$. $K_m$ is affine in $m$, so
$$
(1-\theta)\{K_{f'}(H)-K_{f'}(H')\}+\theta\{K_s(H)-K_s(H')\}\ge g/n ,
$$
and one of the two brackets is at least $g/n$. This is case 2 or 3.

In both constructions the new bins have length at most $6h\varepsilon\le w_n$ for large $n$. So $H'\in\mathcal H$. $\square$

The size of $t$ does not enter, only its distance to $a$. This is why $s$ needs no bound.

> **Lemma 2 (long bins).** There is $n_0$ such that for $n\ge n_0$ the following holds. Let $\mathcal W$ be a set of good windows at points of $K$ with distances at least $D\varepsilon$, and $H\in\mathcal H$ such that for all of them case 1 of Lemma 1 holds. Then $D_{f'}(H)\ge g|\mathcal W|/n$.

*Proof.* Let $I$ be a bin of $H$ with local length $\lambda$ that contains one of the two intervals of case 1 for some window of $\mathcal W$. So $\lambda\ge B$. There are at most $\frac{2\lambda}D+1\le\frac{2\lambda}B$ such windows for this $I$. I cut $I$ so that $nL$ falls by at least $g\frac{2\lambda}B$. Different $I$ do not interfere, and pieces of allowed bins are allowed. In local units the loss on a bin is the squared bias plus $(\Delta Z)^2$ over the length. Take one of the windows, with local units at its $x_0$.

*$\lambda\varepsilon\le r/4$.* Cut $I$ in the middle. Its points have distance at most $\lambda+L+B\le202\lambda$ from $0$. By (3) the means of $f$ over the two halves differ by at least $|a|\frac\lambda2-404\omega\lambda\ge\frac{|a|\lambda}4$, for small $\omega$. So the bias falls by at least $\frac\lambda4(\frac{a\lambda}4)^2\ge\frac{\omega_0^2\lambda^3}{64}$. By (a) and (b), $|Z|\le2+\frac{\delta L^2}8+A_1(1+\lambda)^{3/4}$ on $I$. The two new charges are at most
$$
\frac4\lambda\cdot4\Big(2+\frac{\delta L^2}8+A_1(1+\lambda)^{3/4}\Big)^2\le CA_1^2\lambda^{1/2}+\frac{48}\lambda\Big(\frac{\delta L^2}8\Big)^2,\qquad C\le340 .
$$
Here $\frac{\delta L^2}8=5000\,\delta B^2$. By the choice of $B$ and of $\delta\le10^{-6}\omega_0$ each term is at most $\frac{\omega_0^2\lambda^3}{140}$. So the loss falls by at least $\omega_0^2\lambda^3(\frac1{64}-\frac1{70})\ge\frac{\omega_0^2\lambda^3}{750}$, while $g\frac{2\lambda}B=8\cdot10^4\delta^2B^2\lambda\le10^{-7}\omega_0^2\lambda^3$.

*$\lambda\varepsilon>r/4$.* Let $a'=\frac r{16\varepsilon}$. On one side of $x_0$ the bin has length at least $a'\cdot\frac{15}8$, for large $n$. Let $Q\subset I$ have length $a'$, distance at least $\frac{a'}4$ from the ends of $I$, and distance at most $\frac{7a'}4$ from $x_0$ to all its points. Cut at the ends and the middle of $Q$. As before the bias falls by at least $\frac{\omega_0^2a'^3}{64}$, for small $\omega$. By (a) and (b) $|Z|\le C\varepsilon^{-3/4}$ everywhere, so the four new charges are at most $C\varepsilon^{-3/2}/a'=C\varepsilon^{-1/2}/r$. So the loss falls by at least $c\varepsilon^{-3}$, with $c$ depending on $r$ and $\omega_0$. That is more than $g\frac{2\lambda}B\le C\varepsilon^{-1}$ for large $n$. $\square$

> **Lemma 3 (good windows are everywhere).** One can choose $A_1$ depending on $S$ only, then for given $h,\kappa$ numbers $k$ and $D$, such that for large $n$ and any $2k$ points of $K$ in a block, with distances at least $D\varepsilon$ from each other, the following has probability at least $1-\eta^2$: among the first $k$ there is a $+$-good window, and among the last $k$ a $-$-good one.

*Proof.* *Poisson.* On a set of mass $q$ the sample differs from a Poisson process with intensity $nf$ by at most $q$ in total variation. Use this for the points at distance at most $n^{-1/12}$ from the block. Their mass tends to zero.

*Far away.* With probability tending to one $\sup|F_n-F|\le n^{-1/2}\log n$. Then all increments of $Z$ are at most $2n^{1/6}\log n$. At distance $n^{-1/12}$, $v$ is of order $n^{1/4}$ and $v^{3/4}$ of order $n^{3/16}$. So (b) holds beyond, for all windows at once.

*Growth.* For the Poisson process $Z$ has independent increments. The dyadic argument of Lemma 2 in [uniformity.md](uniformity.md) gives: (b) holds on one side up to $v=O(n^{1/4})$ with probability at least $\frac34$, if $A_1$ is large, depending on $S$ only. And (b) fails for some $v\ge D/4$ with probability at most $Ce^{-c\sqrt D}+o(1)$.

*One window.* By Lemma 1 of [uniformity.md](uniformity.md) (a) has probability at least some $p'>0$ for all large $n$, uniformly over $x_0\in K$ and for both $\tau$, because $f\ge\mathrm{lo}$ on $K$. For the Poisson process it is independent of (b), and the two sides of (b) are independent. So (a) and (b) for $v\le D/4$ have probability at least $p=\frac9{16}p'$ together. $p$ does not depend on $D$.

*Many windows.* The events in the last sentence use disjoint stretches for different windows, since $D\ge4(L+2B)$. They are independent. So the probability that one of the two signs has none is at most $2(1-p)^k$. Take $k$ such that this is at most $\eta^2/4$, and then $D$ with $4kCe^{-c\sqrt D}\le\eta^2/4$. $\square$

**End of the proof.** Let $Q$ be the mean over the blocks. A block is *eligible* if $|K\cap\mathfrak B|\ge\eta|\mathfrak B|$ and $\varepsilon^{-1}\int_{\mathfrak B}|f'-Qf'|^2\le\rho^2$. This does not depend on the sample. By $\|f'-Qf'\|\to0$ the second condition fails for a fraction $o(1)$ of the blocks. If $16\rho^2/\delta^2\le\frac14$, then in an eligible block $|f'-Qf'|\le\frac\delta4$ except on local length $\frac14$. So for $A$ large, depending on $\eta,D,k$, one can fix $2k$ points of $K$ in it with $|f'-Qf'|\le\frac\delta4$, with distances at least $D\varepsilon$ from each other and from the ends of the block.

By Lemma 3 and Markov's inequality, with probability at least $1-\eta-o(1)$ all but a fraction $\eta$ of the eligible blocks have good windows of both signs. Consider such a sample, and $s$ as in the theorem with $T=\{f'\ne0,|s-f'|\ge2\delta\}$, $|T|\ge8\eta$. Then $|T\cap K|\ge7\eta$. So the blocks with $|T\cap K\cap\mathfrak B|\ge\eta|\mathfrak B|$ make up a fraction of at least $6\eta$. At least a fraction $6\eta-\eta-\eta-o(1)\ge3\eta$ of all blocks is of this kind, eligible, $\rho$-regular for $s$, and has good windows of both signs.

In such a block let $t$ be the mean of $s$. There is a point in $T\cap K$ with $|f'-Qf'|\le\frac\delta4$ and $|s-t|\le\frac\delta4$, since these fail on local length at most $\frac12<\eta A$. So $|t-Qf'|\ge\frac32\delta$. At the $2k$ fixed points $f'$ is within $\frac\delta4$ of $Qf'$. So $t-f'(x_0)$ has the same sign $\tau$ at all of them and is at least $\delta$ in absolute value. Take a $\tau$-good window of the block.

This gives a set of $\mu\ge3\eta/(A\varepsilon)$ windows, one in each of these blocks, to which Lemma 1 applies. Let $\mu_1,\mu_2,\mu_3$ be the numbers of windows in its three cases. By Lemma 2 $D_{f'}(H)\ge g\mu_1/n$. The changes in different windows do not interfere. So all changes of case 2 together give $D_{f'}(H)\ge g\mu_2/n$, and those of case 3 give $D_s(H)\ge g\mu_3/n$. Hence
$$
D_{f'}(H)+D_s(H)\ge\frac g{2n}\,\mu\ge\frac{3\eta g}{2A}\cdot\frac1{n\varepsilon}=c\,n^{-2/3}.\qquad\square
$$

## 4. In Lean

[SlopeNeeded](../lean/SlopeNeeded.lean), with the statements written out in [SlopeNeededCheck](../lean/SlopeNeededCheck.lean):

* `slope_needed`: Theorem 1 for $s$ in a compact set $\mathcal K\subset L^2[0,1]$. For all $\delta,\eta>0$ there are $c,\beta>0$ such that for every $\nu>0$ and large $n$, with probability at least $1-\nu$: if $s\in\mathcal K$, $|\{f'\ne0,|s-f'|\ge\delta\}|\ge\eta$ and the bins have length at most $w$, $w\ge\beta n^{-1/3}$, then no histogram is within $cn^{-2/3}$ of the best one both for $f'$ and for $s$. $c$ and $\beta$ do not depend on $\nu$, and $w$ may depend on the sample.
* `needed`: Corollary 1 for tight slopes. `needed_risk`: the same for a rule whose mean risk has the limit of the oracle.
* `slope_iff`: Corollary 2. `hindsight`: Corollary 3.

Compactness makes the proof simpler than the one in section 3. Near a fixed wrong slope $s_0$ one point is enough: take $x_0$ where $s_0(x_0)\ne f'(x_0)\ne0$ and both functions are close to constants. In a small interval around $x_0$, of fixed length, there are of order $n^{1/3}$ good windows, and all $s$ with $\int|s-s_0|$ small are close to $s_0(x_0)$ in most of them (`local_needed`). This needs no blocks and no regularity. Finitely many such neighbourhoods, and one of slopes that agree with $f'$ on $\{f'\ne0\}$ up to a small set, cover $\mathcal K$. The price is that $c$ depends on $\mathcal K$ in a way that is not explicit. In section 3 it depends on $\rho$ and $A$ only.

## 5. Why the conditions are there

**Every histogram is its own pilot.** Let $\widehat H$ be any histogram and $S\in H^1$ the same function with each jump replaced by a steep line. For $s=S'$ integration by parts gives $K_s(H)=\|H-S\|^2+\text{const}$ on the given sample. So $D_s(\widehat H)\le\|\widehat H-S\|^2$, as small as we like. But $s=0$ outside a set as small as we like. If $\widehat H$ is sharp, then $D_{f'}(\widehat H)$ and $D_s(\widehat H)$ are both $o_P(n^{-2/3})$, and $s\to0$ in measure, not $f'$. So **"the pilot of a sharp rule has a consistent slope" is false without a condition on the pilot**. This $s$ is not slow: its mass sits at the jumps. In the same way Corollary 3 needs a restriction on $\mathcal K$.

**The pilot itself need not be consistent.** Let $x$ be the empirical histogram on a grid with $G$ cells, $n^{1/3}\ll G\ll n$, $q$ a pilot whose fit *on this grid* is sharp, and $\lambda_n\to0$ positive. The pilot $q'=\frac{1+x}2+\lambda_n(q-\frac{1+x}2)$ has exactly the same fits on the grid as $q$, on every sample ([pilot-ranking.md](pilot-ranking.md#even-consistency-of-the-pilot-is-unnecessary)). So its fit is sharp, but $q'\to\frac{1+f}2$ in $L^2$. This is about histograms on the grid only, a smaller class than $\mathcal H$ in Theorem 1.

**Where $f$ is flat the slope seems to be free (not proved).** Let $f$ be constant on an interval, and fit there to a slope $s=1$. Among long bins the criterion follows the convex minorant, which has few knots and little loss. In the simulation below the excess falls by almost half each time the bound on the bins is doubled. With a *fixed* bound $\beta\varepsilon$ a wrong slope costs a positive amount there, about $1/\beta$ in the simulation.

**The level is free.** $K_s$ does not change if a constant is added to the pilot. So a sharp rule needs no consistent pilot for $f$ itself, only for $f'$.

**What is not claimed.** No rate for $\hat s_n$. Nothing uniform in $f$: for that see [uniformity.md](uniformity.md), where no rule is uniformly sharp on a ball in $H^1$, by a similar argument with hidden signs. Nothing about rules that are only within a factor of the oracle, beyond the constant $c$.

**The heights matter.** The theorem is about histograms with empirical heights. An estimator with free heights is not bound by the oracle at all: a good pilot for $f$ has risk $o(n^{-2/3})$, below every histogram.

## 6. Numbers

Local model with true slope $1$, noise of variance one per unit, bins of at most 10 units, mesh $\frac1{128}$, four runs of 1,500 units (standard errors at most 3 percent, 6 percent for $t=0.9$). The oracle has loss $V=0.246$ per unit on this mesh. "Compromise" is (1) divided by $2V$: every histogram loses at least this fraction of $V$ for one of the two slopes $1$ and $t$.

| $t$ | 0.5 | 0.75 | 0.9 | 1.1 | 1.25 | 1.5 | 2 | 3 |
|---|---|---|---|---|---|---|---|---|
| Excess of the fit to $t$, over $V$ | 20 | 1.30 | 0.15 | 0.087 | 0.35 | 0.76 | 1.20 | 1.56 |
| Compromise | 2.7 | 0.28 | 0.035 | 0.024 | 0.11 | 0.26 | 0.47 | 0.69 |

So in this model a histogram that loses at most $0.1\,V$ for the true slope loses more than that for a slope that is wrong by 25 percent. The entries for $t=0.5$ depend on the bound of 10 units on the bins.

The same with true slope $0$ and a fit to slope $1$, mesh $\frac1{16}$, four runs of 4,000 units:

| Longest bin allowed | 5 | 10 | 20 | 40 | 80 | 160 |
|---|---|---|---|---|---|---|
| Excess loss per unit | 0.158 | 0.088 | 0.047 | 0.026 | 0.014 | 0.008 |

## 7. Open

1. Lean for slow slopes that are not tight, for example step functions on a grid with $h_nn^{1/3}\to\infty$ whose heights do not settle.
2. The line and the half-line. The argument is local, so I expect no change, but it is not written.
3. The constant $c$ to second order: the excess of a slope with small relative error is about $2.5(\sigma-1)^2$ in the model ([knot-density-slope.md](knot-density-slope.md#3-a-wrong-slope-and-why-the-taut-string-loses-a-factor-3)), and a lower bound of this form is not proved.
