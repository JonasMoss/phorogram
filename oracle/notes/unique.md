# Is the best histogram unique for large $n$?

*By AI agents. Refereed by a separate AI agent ([report](../reviews/unique-referee.md)): no fatal error, and its repairs are built in here. Nobody has checked the repairs of the proof of Theorem 3 a second time. **Theorem 1 is proved in Lean** (`one_histogram` in [OneFunction/Main.lean](../lean/OneFunction/Main.lean)). The rest is not, except for the lemmas that are cited from there. Theorem 3 rests on the block estimates of [variance-tails.md](variance-tails.md) and [count-gap.md](count-gap.md). Lemma H and Theorem 4 (linear zero) use only [ties.md](ties.md).*

**In one sentence.** For a positive $C^2$ density on $[0,1]$ the best histogram is unique as a function, with probability at least $1-Ce^{-cn^{1/6}}$, and if the density has finitely many turning points and is constant on no interval, then also its list of knots is unique, with probability at least $1-Ce^{-cn^{1/9}}$, so that $m^-=m^+$.

For zeros, poles and tails the question is reduced to a problem with finitely many observations. That problem is open in general. For a linear zero it is solved: for $f(x)=2x$ on $[0,1]$ the best histogram is almost surely unique at every $n$ (Theorem 4 in section 6).

Notation as in [gap-smooth.md](gap-smooth.md) = [GS], [count-gap.md](count-gap.md) = [CG], [free-cuts.md](free-cuts.md) = [FC], [ties.md](ties.md) = [Ties]. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms of $n$ observations. $A_P$ is the polygon through the points $(t,\frac in)$, $(t,i)$ the knots of $P$. So $A_P'=H_P$ is the histogram as a function. In a bin $B$ with height $H$ let $\bar f$ be the mean of $f$, $E(x)=H^2-2H\bar f+2Hf(x)$, and $G(x)=\int_l^x(\bar f-f)$, $l$ the left end of $B$. A knot is *stationary* if $E$ does not jump there.

## 1. Results

> **Theorem 1 (one function).** Let $f$ be a positive $C^2$ density on $[0,1]$. With probability at least $1-Ce^{-cn^{1/6}}$ all best histograms are the same function $H$.

Nothing else is asked. $f$ may be constant on intervals, or have infinitely many turning points. So for these densities all ambiguity comes from *free cuts*: knots between two bins of equal height. On this event $m^-$ is the number of bins that one sees in the plot of $H$, and $m^+-m^-$ is the greatest number of free cuts in $H$. This fits [FC], Theorem 8: there is a $C^\infty$ density, constant on no interval, with $m^+-m^-\ge k\sqrt{n_k}$. By Theorem 1 these are free cuts of one function.

> **Theorem 2 (one list of knots).** Let in addition $f$ be strictly monotone between finitely many turning points. Then with probability at least $1-Ce^{-cn^{1/9}}$ there is only one best histogram, also as a list of knots. In particular $\Pr(m^-=m^+)\to1$.

The turning points can have any order. As $m^+-m^-\le n$, also $\mathbb E(m^+-m^-)\le Cne^{-cn^{1/9}}\to0$. This replaces the bound $n^{1/2-\varepsilon}$ of [GS] for these densities. Symmetric $f$ are allowed. The exponent $\frac19$ is not optimal.

> **Theorem 3 (ends).** Let $f$ be tame, positive and $C^2$ inside an interval, and strictly monotone between finitely many turning points. Let each end of the interval be one of these: a finite end at which $f$ is positive and $C^2$ up to the end, or a pole or an infinite tail with (R) of [variance-tails.md] and $\theta=\frac{|x||f'|}f$ bounded away from $1$. Then for every $\eta>0$ there is $K$ such that for all large $n$, with probability at least $1-\eta$, all best histograms have the same knots, except beyond a common knot with at most $K$ expected observations beyond it, at each pole or tail. So the sequence $m^+-m^-$ is tight.

So for power tails and poles $m^+-m^-=O_P(1)$. The older results give $o(\sqrt n)$. Whether $\Pr(m^+=m^-)\to1$ depends only on the last few observations at the ends (section 6).

## 2. What is known for monotone pieces

* **Lemma A** ([GS] section 2, Lean `common_knots` in `Rigid`; for all densities `common_knots` in `TameBins/GapKnots`). Almost surely every knot with nonzero force of a best histogram is a knot of all best histograms, with the same count, if $f$ is continuous there.
* **Lemma B** ([GS] section 3, Lean `rigidity` in `Rigid`). Let $P,Q$ be best between the same knots at $a$ and $b$, with stationary inner knots, all heights at least $\frac12\mathfrak m$, and
$$I=\int_a^b\Bigl(|f'(x)|+\Bigl|\int_e^x|f''|\Bigr|\Bigr)dx\le c_0\mathfrak m,\qquad e\in\{a,b\}. \tag{2.1}$$
If $f$ is strictly monotone on $[a,b]$, then $P=Q$ there.
* **Shared knots** (Lean `shared_in_windows` in `Rigid/SharedKnots`; [GS] section 4). If $f$ is positive and Lipschitz on $[0,1]$ and $|f'|\ge\kappa>0$ on an interval $U$, then all best histograms have a common knot in $U$, off an event of probability $Ce^{-cn^{1/6}}$.

Together they give uniqueness for strictly monotone $f$ ([GS] Theorem 1, Lean `unique_best`).

**The point used below** (Lean `curves_agree` in `Rigid/Rigidity`)**.** Strict monotonicity enters the proof of Lemma B only in its last step (step 6). Steps 1 to 5 show $D=A_P-A_Q=0$. The Lean proof has the same structure: the hypothesis is used only after `hD`. So:

> **Lemma B'.** Lemma B without strict monotonicity: under (2.1) $A_P=A_Q$ on $[a,b]$. So $H_P=H_Q$ there.

I went through the five steps again for this. Step 1 uses the split identity and $|\bar f_1-\bar f_2|\le\int|f'|$. Steps 2 to 4 are integration by parts. Step 5 uses that adding a knot of $Q$ to $P$ does not lower the loss. None of them uses the sign of $f'$. Also $b-a$ does not occur in (2.1) except through $I$. So $[a,b]$ may contain a long interval on which $f$ is constant.

## 3. Proof of Theorem 1

Let $\mathfrak m=\min f$ and $W(x)=\int_0^x(|f'|+|f''|)$. If $W(1)=0$, then $f$ is constant and the shared knots $0$ and $1$ are enough below. Otherwise cut $[0,1]$ into $M$ cells at places where $W=\frac iMW(1)$. $W$ grows on every cell, so in every cell there is a compact interval $U$ inside the open cell with $f'\ne0$ on $U$. These intervals depend on $f$ and $M$ only. (A long interval on which $f$ is constant lies inside one cell.)

By section 2, off an event of probability $Ce^{-cn^{1/6}}$ each $U$ contains a shared knot. $0$ and $1$ are shared too. By the inequality of Dvoretzky, Kiefer and Wolfowitz there are at least $\frac34nP[a,b]$ observations between any two neighbours $a<b$ in this list of shared knots, off an event of probability $Ce^{-cn}$.

Let $a<b$ be neighbours in the list. $W$ grows by at most $\omega:=\frac2MW(1)$ on $[a,b]$. As $b-a\le1$, $I\le2\omega$, and $f$ varies by at most $\omega$ on $[a,b]$. Choose $M$ so large that $2\omega\le\min(c_0,\frac1{64})\mathfrak m$.

*Heights.* As in [GS], Lemma D: the mean of $H_P$ on $[a,b]$ is at least $\frac34\mathfrak m$. Heights of neighbouring bins differ by at most twice the difference of the means of $f$, and the sum of these differences is at most $4\int|f'|\le4I$. For small $c_0$ all heights are at least $\frac12\mathfrak m$.

*End.* (Lean: `one_histogram`.) Let $P,Q$ be best. Cut $[a,b]$ at all knots of $P$ or $Q$ with nonzero force. By Lemma A they are shared. On each part $P$ and $Q$ are best between the same knots, all inner knots are stationary, and $I$ is not larger. By Lemma B' $A_P=A_Q$. $\blacksquare$

*Remark (kinks).* Step 3 of Lemma B needs only the total variation of $f'$. So Theorem 1 should hold for piecewise $C^2$ Lipschitz densities, for example a triangle on a positive floor. I have not written this out. A cusp inside with $f'$ unbounded is not covered.

## 4. Free cuts need a histogram without observations at its knots

This step decides the turning points. Two best histograms with the same $H$ differ by free cuts only. Let $R$ be the coarsest one: neighbouring bins of equal height are joined. $H$ is the same, so $R$ is best. A free cut is a place $t$ inside a bin $[l,r]$ of $R$, with $c$ observations in the bin, $j$ of them to the left of $t$, and
$$t=l+q(r-l),\quad q=\tfrac jc,\qquad\varphi(l,r):=F(l+q(r-l))-(1-q)F(l)-qF(r)=0 . \tag{4.1}$$
The first equation says that the heights are equal. The second says that the means of $f$ are equal. It follows from the split identity [CG, (2.2)], since the loss is the same and the heights are equal.

> **Lemma F.** Let $f$ be $C^1$ and positive on $[0,1]$. Almost surely the following does not occur: a coarsest best histogram $R$ has a free cut in a bin $B=[l,r]$ that contains exactly one turning point of $f$, with $f$ strictly monotone on both sides of it. And if one goes from $B$ to the left, or to the right, one comes to a knot $v$ of $R$ at an observation. Let $u$ be the first knot at an observation in the other direction, or the end of $[0,1]$. In all bins between $u$ and $v$ let $H>2\operatorname{osc}f$.

*Proof.* Reflect so that this knot $v=X_k$ is on the right, and let it be the first one there. So $r=v$ is possible. Let $u$ be the first knot to the left of $B$, or at $l$, that is at an observation or at the end $0$. The knots strictly between $u$ and $v$ are $s=(s_1,\dots,s_m)$. They lie in gaps between observations, so they are free, and they are stationary. There are finitely many choices of the counts, of $k$, of the observation at $u$ and of the sides. Fix one of them, and fix all observations except $x=X_k$. I show that only countably many $x$ are possible. The set of bad samples is a projection of a Borel set, so it is measurable, and Fubini's theorem gives the claim.

*Signs.* Let the turning point be a maximum. By (4.1) $f$ has the mean $\bar f$ on $[l,t]$ and on $[t,r]$. Then
$$f(t)>\bar f,\qquad f(l)<\bar f,\qquad f(r)<\bar f . \tag{4.2}$$
Indeed one of $[l,t]$, $[t,r]$ does not contain the turning point inside. $f$ is strictly monotone on it and highest at $t$. So $f(t)>\bar f$, and at the other end of this part $f<\bar f$. On the other part $f$ is unimodal with mean $\bar f$ and starts at $t$ with a value above $\bar f$. So it ends below $\bar f$. Hence at a zero of $\varphi$
$$\partial_l\varphi=(1-q)(f(t)-f(l))>0,\qquad\partial_r\varphi=q(f(t)-f(r))>0 .$$
For a minimum both are negative.

*The chain.* Let $\Lambda(s;x)$ be the loss between $u$ and $v=x$ with the fixed counts. It is $C^2$ as $f$ is $C^1$. For one bin the mixed derivative in its two ends is $-\frac{E_l+E_r}h$ ([Ties], section 5). Here $E=H^2+2H(f-\bar f)>0$, because $H>2\operatorname{osc}f$. So the Hessian $M$ of $\Lambda$ in $s$ is tridiagonal with negative entries next to the diagonal, and $\partial_x\nabla_s\Lambda=-\beta e_m$ with $\beta>0$. As $R$ is best and $s$ is free, $\nabla_s\Lambda=0$ and $M\ge0$.

Consider the map $\Psi(x,s)=(\nabla_s\Lambda,\varphi)$ from $\mathbb R^{1+m}$ to $\mathbb R^{m+1}$. All pairs $(x,s)$ in question are zeros of $\Psi$. I show that its derivative there is injective. Then each of them is isolated among the zeros of $\Psi$, so there are countably many. Let $(\xi,w)$ be in the kernel:
$$Mw=\xi\beta e_m,\qquad\partial_l\varphi\cdot w_l+\partial_r\varphi\cdot w_r=0 ,$$
where $w_l$ is the component at $l$, with $w_l=0$ if $l=u$, and $w_r=\xi$ if $r=v$.

* *$M$ positive definite.* $M$ is an irreducible matrix with nonpositive entries off the diagonal, so all entries of $M^{-1}$ are positive. If $\xi\ne0$, then $w$ and $\xi$ all have the same strict sign, and the second equation fails. So $\xi=0$ and $w=0$.
* *$M$ singular.* By Perron and Frobenius the kernel is spanned by some $k>0$. Multiply the first equation by $k$: $0=\xi\beta k_m$. So $\xi=0$, $w=\lambda k$, and the second equation gives $\lambda=0$. (At least one of $l,r$ is a variable. Otherwise $m=0$, and then $\partial_r\varphi\,\xi=0$ already gives $\xi=0$.) $\square$

**In words.** If the observation $v$ moves to the right, all free knots between $u$ and $v$ move to the right. This moves both ends of $B$, and both raise $\varphi$. So the balance is destroyed at once. *Symmetry of $f$ does not matter.* It helps only if the whole histogram has no knot at an observation. This is the case of the simulations: for $n=2,4,8$ the numbers $0.44$, $0.10$, $0.03$ for $6x(1-x)$ come from histograms in which all knots are free.

## 5. Proof of Theorem 2

Work on the event of Theorem 1. Let $\delta$ be so small that $|x-y|\le2\delta$ implies $|f(x)-f(y)|\le\frac1{64}\mathfrak m$, and that turning points have distances of more than $4\delta$. $f$ is constant on no interval, so $W$ is strictly increasing. So for large $M$ all cells of section 3 are shorter than $\delta$. So every bin has length at most $2\delta$, contains at most one turning point, and $H\ge\frac12\mathfrak m>2\operatorname{osc}f$ on it. A bin without a turning point has no free cut, by (4.1). So by Lemma F: *if there is a free cut, then almost surely the coarsest best histogram $R$ has no knot at an observation in $(0,1)$. So all its knots are stationary.* It remains to show that this is unlikely.

> **Lemma G.** Let $U=[u_0,u_1]\subset(0,1)$ with $|f'|\ge\kappa>0$ on $U$. The probability that some best histogram has only stationary knots in $U$ and none of them at an observation is at most $Ce^{-cn^{1/9}}$.

*Proof.* Let $\varepsilon=n^{-1/18}$. Let $R$ be such a histogram, $H$ its height, $D=A_R-F$ and $L=\int(H-f)^2$.

*Size of $L$.* $L$ is at most the error of the histogram with equal bins of width about $n^{-1/3}$. Its $L^2$ distance to $f$ has mean at most $Cn^{-1/3}$, and it changes by at most $\sqrt2n^{-5/6}$ if one observation moves. By McDiarmid's inequality
$$\Pr(L>\varepsilon n^{-1/2})\le e^{-c\varepsilon n^{1/6}}=e^{-cn^{1/9}} .$$

*Bins in $U$.* Let $x_0<x_1$ be the first and the last knot in $U$. If a bin $B$ of length $h$ lies in $U$, then $L_B:=\int_B(H-f)^2\ge ch^3$, as $|f'|\ge\kappa$. So $h\le CL^{1/3}$. The same bound holds for the parts in $U$ of the bins at its ends. In $B$ also $|G|\le Ch^2$ and $Hh\le Ch+\sqrt{hL_B}$. So $\int_BH|G|\le Ch^3+Ch^{5/2}L_B^{1/2}\le C(h^3+L_B)$, and
$$\int_{x_0}^{x_1}H|G|\le CL .$$

*An equation for $D$.* All knots in $U$ are stationary, so $E$ is continuous, with $E'=2Hf'$ off the knots, and $E=H^2-2(HG)'$. Put $H=f+D'$ and $g=\frac12D'^2-(HG)'$. Then $\frac12E=\frac12f^2+fD'+g$, and its derivative is $ff'+f'D'$. So
$$fD''=-g'$$
in the sense of distributions, and with constants $c_1,c_2$
$$D(t)=c_1+c_2t-\int_{x_0}^t\frac gf+\int_{x_0}^t\!\int_{x_0}^xg\Bigl(\frac1f\Bigr)'dy\,dx . \tag{5.1}$$
Integrate the terms with $(HG)'$ by parts. $HG$ is zero at the knots, $f$ is $C^2$ and positive, $\int D'^2\le L$ and $\int H|G|\le CL$. So at every knot $t\in U$ the two integrals are at most $CL$. No knot in $U$ is at an observation, so $D=W:=F_n-F$ at the knots. So
$$|W(t)-c_1-c_2t|\le C\varepsilon n^{-1/2}\quad\text{at every knot }t\in U . \tag{5.2}$$
*In words: at the knots the empirical process is almost affine.*

*This is unlikely.* Let $\vartheta=K\varepsilon^2$, with a large constant $K$. Divide $U$ into blocks of $5$ cells of length $\vartheta$. As $CL^{1/3}\le C\varepsilon^{1/3}n^{-1/6}=Cn^{-10/54}$ is less than $\vartheta=Kn^{-6/54}$ for large $n$, each cell contains a knot. Let $t_1,t_3,t_5$ be knots in the cells $1,3,5$ of a block. By (5.2)
$$\sqrt n\,\bigl|W(t_3)-\text{chord of }W\text{ over }[t_1,t_5]\text{ at }t_3\bigr|\le C'\varepsilon , \tag{5.3}$$
where $C'$ does not depend on $K$. In the Poisson model $\sqrt n\,(W-W(\text{left end}))/\sqrt\vartheta$ on a block is close in law to a Brownian motion with a variance between two constants, plus a linear term that (5.3) does not see. So with a probability $p>0$, which does not depend on the block, it is less than $\frac14$ in absolute value on the cells $1$ and $5$ and more than $1$ on cell $3$. Then the left side of (5.3) is at least $\frac12\sqrt\vartheta=\frac12\sqrt K\varepsilon$ for all choices of $t_1,t_3,t_5$ in these cells. For $K>4C'^2$ this contradicts (5.3). There are at least $c\varepsilon^{-2}=cn^{1/9}$ independent blocks. So the probability that (5.3) is possible in all of them is at most $(1-p)^{cn^{1/9}}$. For fixed $n$ it grows by a factor $C\sqrt n$ at most. $\square$

*Proof of Theorem 2.* Use Lemma G for one interval $U$. If there is a free cut, $R$ is as in Lemma G, off a null set and the event of Theorem 1. $\blacksquare$

So also histograms of type $\alpha$ of [Ties], without any knot at an observation, have a probability that tends to $0$ here. This was expected in [Ties].

## 6. Ends

**What the proof still gives.** *Proof of Theorem 3.* Let $\lambda(x)=n|x|f(x)$ at a pole at $0$ or at a tail. Tame $f$ is convex near such an end. By [CG, section 4.2] (with [variance-tails.md], Lemmas 2 to 4 and 6) a block at $x$ with $\lambda(x)\ge\kappa_1$ lies between two shared knots, between which all best histograms agree, off an event of probability $Ce^{-c\lambda(x)^{1/6}}$. This needs enough blocks on both sides of it. So let the compact middle part reach beyond the first block by a constant factor. (Two knots in the middle part replace the condition "no bin contains $K_E$".) A shell $[T,2T]$ meets at most $C(1+\lambda^{1/3})$ blocks. As $\theta$ is bounded away from $1$, $\lambda$ changes at least geometrically from shell to shell. So the sum of $C\lambda^{1/3}e^{-c\lambda^{1/6}}$ over all shells with $\lambda\ge K$ is at most $\eta$ if $K$ is large. The expected number of observations beyond a point $x$ is comparable to $\lambda(x)$.

*The middle part.* It consists of finitely many pieces on which $f$ is strictly monotone and convex or concave. With probability $\to1$ there are shared knots close to both sides of each point where two pieces meet ([gap-lean.md](gap-lean.md), Theorem 6), so Lemma B' gives one function there.

*Lemma G between two shared knots $a<b$ in the middle part.* Only the bound for $L$ changes, since the knots are random and $f$ need not be in $L^2$ outside. Fix a grid of width $n^{-1/3}$ on the middle part. Between $a$ and $b$ use its cells as bins, and join the two cut cells at the ends to their neighbours. The whole cells have together an error of $O_P(n^{-2/3})$, for all $a,b$ at once. The two end bins add at most $C(n^{-1}+n^{1/3}\max(\Delta W)^2)$, where the maximum is over intervals of length at most $2n^{-1/3}$. This is $O_P(\frac{\log n}n)$. So $L\le\varepsilon n^{-1/2}$ with probability $\to1$. Use this for one interval $U$ on each side of all turning points. Then there is a knot at an observation on both sides, in the middle part, where all bins are short and all heights are bounded below. So Lemma F excludes free cuts. $\blacksquare$

At a pole or tail of order exactly $1$ there are too many shells with bounded $\lambda$, and this argument gives nothing.

**What is left** is a problem with a bounded number of observations. Its probability does not tend to $0$ by itself. In this region $f$ varies by large factors between neighbouring knots, so rigidity does not apply. For an exact power the problem is the same for all $n$, up to scale. So here $\Pr(m^+\ne m^-)\to0$ needs *almost sure* uniqueness in the limit problem. By [Ties], Theorem 4 (for analytic strictly monotone $f$ on $(0,1)$) two best histograms then have the same knots at observations. Let $T$ be the last of these before the end. If a tie has positive probability, there are two different lists of contents $P,Q$ for the bins between $T$ and the end, both with free knots only, such that
$$\Delta_{P,Q}(T):=\text{loss of }P-\text{loss of }Q=0\quad\text{for all }T\text{ in an interval.} \tag{N}$$
($\Delta$ is analytic in $T$ where the Hessians are regular. I expect that the singular cases are countable, as in [Ties], Lemma 5, but there the ends are fixed. So this reduction is not a full proof.) So a tie needs an identity. For a given $f$ this is one equation for all $T$, and one does not expect it. But it can happen.

**The identity holds at a linear zero.** Let $f(x)=sx$ near $0$, for example $f(x)=2x$ on $[0,1]$. Count observations with weight $1$ instead of $\frac1n$ (this changes $s$ only). Let a chain start at a free place $l>0$, end at $T$ with $C$ observations, and have free knots. Let a bin have $R$ observations to the left of its right end and $S<R$ to the left of its left end. By stationarity $H'^2-H^2=s(c+c')$ for neighbouring bins with contents $c,c'$, and $E=0$ at $l$. So
$$H=\sqrt{s(R+S)},\qquad h=\frac{R-S}{\sqrt{s(R+S)}},\qquad\text{loss}=-2sCT+2\sqrt s\,v,\qquad v=\sum_{\text{bins}}(R-S)\sqrt{R+S} .$$
*Proof of the last formula.* $\bar f$ is $s$ times the midpoint of the bin. The loss is $\sum cH-2s\sum c\cdot\text{mid}$. With $T-\text{mid}$ written as a sum of lengths, $\sum c\,(T-\text{mid})=\sum h\frac{R+S}2=\frac1{2\sqrt s}v$. $\square$

*The loss depends on $T$ only through $-2sCT$. So the difference of two chains does not depend on $T$ at all.* It is zero exactly if $v(P)=v(Q)$, and there are such pairs. The first are at $C=13$. Contents are listed from $T$ to $0$:
$$(1,8,4):\ 1\cdot\sqrt{25}+8\sqrt{16}+4\sqrt4=45,\qquad(10,2,1):\ 10\sqrt{16}+2\sqrt4+1\cdot\sqrt1=45 ,$$
and $(1,6,4,2)$, $(8,2,2,1)$ and $(2,4,6,1)$, $(8,4,1)$. The knots of both chains are compatible with one sample, for an open set of samples. So this is a tie of type $\beta$ between two stationary histograms with positive probability, for every $n\ge14$.

**But these pairs are never best.** For example, take $(1,8,4)$ and $(10,2,1)$ with $T=0$ and $s=1$. The knots are at $-0.2,-2.2,-4.2$ with counts $12,4,0$ and at $-2.5,-3.5,-4.5$ with counts $3,1,0$. The tie value is $90$. The chain with counts $13,12,4,3,1,0$ at these places has the loss $89.43$. This is general:

> **Lemma H.** Let $f(x)=sx$ on $[0,T]$, $s>0$. Let $P,Q$ be two histograms for the same sample with a common knot at $T$, with the same count there. Let both start at free places in $(0,T)$, with $E=0$ there, and let all their knots before $T$ be stationary. If $P\ne Q$ on $[0,T]$, then a knot of one of them, added to the other one, strictly lowers its loss. So $P$ and $Q$ are not both best.

*Proof.* Put $H_P=E_P=A_P=0$ to the left of the start, and $H_PG_P=0$ there. $E_P$ is continuous on $[0,T]$ and $E_P'=2H_Pf'=2sA_P'$ off the knots. So
$$E_P=2sA_P\quad\text{on }[0,T] . \tag{6.1}$$
So no inner bin is empty, since there $E=0<2sA_P$. At a knot between bins with shares $p,p'$ (6.1) gives $H'^2-H^2=s(p+p')>0$. So $H_P$ jumps up at each of its knots, also at the start. All this holds for $Q$ too. In particular the function $H_P$ determines the knots. So $D:=A_P-A_Q$ is not $0$ everywhere.

$D$ is continuous, piecewise linear, and zero at $0$ and at $T$. Let $(t_1,t_2)$ be the last interval on which $D\ne0$, so $D=0$ on $[t_2,T]$. Exchange $P$ and $Q$ if necessary, so that $D>0$ on $(t_1,t_2)$. Let $t$ be the smallest point of this interval where $D$ has its maximum over it. The slope $H_P-H_Q$ of $D$ jumps down at $t$. $H_P$ never jumps down, so $H_Q$ jumps up: *$t$ is a knot of $Q$*, and $H_QG_Q(t)=0$.

In each bin $E=H^2-2(HG)'$, and $HG$ is continuous and zero at the knots. On $[t_2,T]$ the two histograms agree, so $H_PG_P(t_2)=H_QG_Q(t_2)$. Integrate $E_P-E_Q=2sD$ over $[t,t_2]$:
$$2s\int_t^{t_2}D=\int_t^{t_2}D'(H_P+H_Q)+2H_PG_P(t) .$$
$H_P+H_Q$ is nondecreasing, $D\ge0$ and $D(t_2)=0$. By parts the integral on the right is at most $-D(t)(H_P+H_Q)(t+)$. And $H_P(t+)\le H_Q(t+)$, since $D$ does not increase right after $t$. So
$$H_P(t+)\,\bigl(G_P(t)-D(t)\bigr)\ \ge\ s\int_t^{t_2}D\ >\ 0 . \tag{6.2}$$
So $0<D(t)<G_P(t)$. Hence $t$ is not a knot of $P$. It is inside a bin of $P$, at distances $a,b$ from its ends. Add the knot $t$ to $P$ with the count of $Q$. This is allowed, as both histograms are allowed for the same sample. The heights of the two parts are $H_P-\frac{D(t)}a$ and $H_P+\frac{D(t)}b$, and the loss changes by
$$\Bigl(\frac1a+\frac1b\Bigr)\bigl(D(t)^2-2D(t)G_P(t)\bigr)<0 .\qquad\blacksquare$$

*In words.* At a linear zero the marginal loss $E$ at a point is proportional to the number of observations before it. So two stationary chains are compared by one function $D$. At the last bump of $D$ the higher chain lacks a cut that the lower one has. The lemma does not use that the losses are equal. The inequality $D(t)<G_P(t)$ was also tested on $12\,000$ random pairs with up to six bins each, in arithmetic with 60 digits, and it held up to rounding. The referee tested the lemma on all $174\,251$ compatible pairs with at most $10$ observations.

> **Theorem 4.** Let $f(x)=2x$ on $[0,1]$. For every $n$, the best histogram is almost surely unique, so $m^-=m^+$.

*Proof.* Let $P,Q$ be best and different. Here $s=2$. The knots at observations are the same, with the same counts, almost surely ([Ties], Theorem 4, reflected). The right end is $1$: $E>0$ there, and there is no observation beyond. Look at a part between two neighbours of the common knots, or between $1$ and the last one, or before the first one.

*(i) A part $[a,T]$ with both ends fixed*, for example two observations, or $a=0$ if the histogram starts at $0$, or $T=1$. Let $\kappa=E(a)$, and let a bin have the shares $S<R$ between $a$ and its two ends. As in (6.1) $H=\sqrt{\kappa+s(R+S)}$. So the contents and the length determine $\kappa$, by
$$T-a=\sum_{\text{bins}}\frac{R-S}{\sqrt{\kappa+s(R+S)}} , \tag{6.3}$$
since the right side is strictly decreasing in $\kappa$. So for given contents there is one stationary chain. (So [Ties], Theorem 4, does not need its Lemma 5 here.) It depends analytically on $a$ and $T$, and so does its loss $M$. Also $\partial_TM=-E(T)=-(\kappa+2sC)$ and $\partial_aM=\kappa$, where $C$ is the share of the part. Let $P,Q$ have different contents there. If the losses were equal for all $T$ in an interval (or all $a$, if $T=1$), then also $\kappa_P=\kappa_Q$ on it. $\kappa$ is not constant. So the right sides of (6.3) would be the same analytic function of $\kappa$. The numbers $R+S$ are different for different bins of one chain, so they are its branch points, and the coefficients there are $R-S$. So the contents would be the same. So the losses are equal only for countably many positions of an observation, which has probability $0$.

*(ii) Before the first common knot $T$ at an observation, both start at free places.* Lemma H.

*(iii) The same, but $P$ starts at $0$ and $Q$ does not.* By $\partial_TM_Q=-2sC$ and $\partial_TM_P=-(\kappa+2sC)$ with $\kappa$ not constant, the losses are equal only for countably many $T$.

*(iv) No knot at an observation.* Use $T=1$. A histogram that starts at $0$ has $\kappa=E(0)\ge0$, as moving the start to the right does not help. By (6.3) and the convexity of $r\mapsto r^{-1/2}$
$$1\le\sum\frac{R-S}{\sqrt{2(R+S)}}<\sum\int_S^R\frac{dr}{2\sqrt r}=1 ,$$
which is false. So both start at free places, and Lemma H applies.

So all parts are equal, and in none of them there is a free cut, since heights jump up at all knots. $\blacksquare$

So ties are possible for a strictly monotone analytic density at every fixed $n$ ([Ties], Theorem 1), but not for the simplest one. By reflection the same holds for $2(1-x)$.

## 7. What is open

| Case | State |
|---|---|
| Positive $C^2$ on $[0,1]$ | One function: proved, any $f$. One list of knots: proved for finitely many turning points |
| Positive, continuous, tame, with a jump, or with $f'$ unbounded somewhere | Open, probably not hard at an end, less clear at an inner cusp or a jump |
| Power tails and poles, order not $1$ | Tight gap: proved, relying on [CG, section 4.2]. Uniqueness: open, needs that (N) fails |
| Zeros of finite order, light tails (normal, exponential) | I expect Theorem 3 too, but have not found the block estimates in the form needed. Uniqueness: open, needs that (N) fails |
| Exactly linear zero | (N) does hold for some pairs, but they are never best (Lemma H). $f(x)=2x$: unique almost surely at every $n$ (Theorem 4) |
| Order exactly $1$ | Between two common knots at observations uniqueness is known ([gap-critical-lean.md](gap-critical-lean.md)). The last bins are open |

* **Named densities.** $2x$ and $2(1-x)$, which are Beta$(2,1)$ and Beta$(1,2)$, are settled for every $n$ (Theorem 4). Normal, exponential and the other Beta densities are not. What is missing are the ends.
* **A way to exclude (N).** For the exponential tail and for powers, a chain is given by its free start, or at a pole by its first knot, and it is analytic in this parameter. If $T$ goes to the region where $f$ is large, $f$ becomes linear on the scale of the chain, and (N) needs $v(P)=v(Q)$ and infinitely many further equations. What is missing: the branch of local minima need not reach this region without a fold.
* **Simple zeros in general** ($f(0)=0<f'(0)$). The limit problem is the linear one, so Lemma H should give uniqueness with probability $\to1$ near such an end. This needs the passage to the limit, which is not written out.
* **Other ends.** (6.1) is the point where linearity is used. In general $E_P-E_Q=2\int D'f'=2f'D-2\int f''D$, and the last term sees all of $D$ to the left, not only its last bump.
