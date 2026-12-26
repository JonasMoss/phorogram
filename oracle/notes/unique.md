# Is the best histogram unique for large $n$?

*By AI agents. Refereed by a separate AI agent ([report](../reviews/unique-referee.md)): no fatal error, and its repairs are built in here. The report is about earlier and longer proofs of Lemmas F and G. The ones here are in Lean. Nobody has checked the repairs of the proof of Theorem 3 a second time. **Theorem 1 is proved in Lean** (`one_histogram` in [OneFunction/Main.lean](../lean/OneFunction/Main.lean)), and so are Theorem 2 (`one_list`) and Theorem 4 (`ramp_unique`). Theorem 3 is not. Theorem 3 rests on the block estimates of [variance-tails.md](variance-tails.md) and [count-gap.md](count-gap.md). The report also reads an earlier and longer proof of Theorem 4, with a Lemma H that is not needed any more. **Zeros and tails are treated in [unique-ends.md](unique-ends.md)**, which is stronger than Theorem 3 and section 6 here.*

**In one sentence.** For a positive $C^2$ density on $[0,1]$ the best histogram is unique as a function, with probability at least $1-Ce^{-cn^{1/6}}$, and if the density has finitely many turning points and is constant on no interval, then also its list of knots is unique, with probability at least $1-Ce^{-cn^{1/6}}$, so that $m^-=m^+$.

For zeros and tails see [unique-ends.md](unique-ends.md). Poles are open. For $f(x)=2x$ on $[0,1]$ the best histogram is almost surely unique at every $n$ (Theorem 4 in section 6).

Notation as in [gap-smooth.md](gap-smooth.md) = [GS], [count-gap.md](count-gap.md) = [CG], [free-cuts.md](free-cuts.md) = [FC], [ties.md](ties.md) = [Ties]. $m^-\le m^+$ are the least and the greatest number of occupied bins of the best histograms of $n$ observations. $A_P$ is the polygon through the points $(t,\frac in)$, $(t,i)$ the knots of $P$. So $A_P'=H_P$ is the histogram as a function. In a bin $B$ with height $H$ let $\bar f$ be the mean of $f$, $E(x)=H^2-2H\bar f+2Hf(x)$, and $G(x)=\int_l^x(\bar f-f)$, $l$ the left end of $B$. A knot is *stationary* if $E$ does not jump there.

## 1. Results

> **Theorem 1 (one function).** Let $f$ be a positive $C^2$ density on $[0,1]$. With probability at least $1-Ce^{-cn^{1/6}}$ all best histograms are the same function $H$.

Nothing else is asked. $f$ may be constant on intervals, or have infinitely many turning points. So for these densities all ambiguity comes from *free cuts*: knots between two bins of equal height. On this event $m^-$ is the number of bins that one sees in the plot of $H$, and $m^+-m^-$ is the greatest number of free cuts in $H$. This fits [FC], Theorem 8: there is a $C^\infty$ density, constant on no interval, with $m^+-m^-\ge k\sqrt{n_k}$. By Theorem 1 these are free cuts of one function.

> **Theorem 2 (one list of knots).** Let in addition $f$ be strictly monotone between finitely many turning points. Then with probability at least $1-Ce^{-cn^{1/6}}$ there is only one best histogram, also as a list of knots. In particular $\Pr(m^-=m^+)\to1$.

The turning points can have any order. As $m^+-m^-\le n$, also $\mathbb E(m^+-m^-)\le Cne^{-cn^{1/6}}\to0$. This replaces the bound $n^{1/2-\varepsilon}$ of [GS] for these densities. Symmetric $f$ are allowed.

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

This step decides the turning points. Let $R$ be best. A *free cut* is a place $t$ inside a bin $[l,r]$ of $R$, with $c$ observations in the bin, $j$ of them to the left of $t$, $0<j<c$, and
$$t=l+q(r-l),\quad q=\tfrac jc,\qquad\varphi(l,r):=F(l+q(r-l))-(1-q)F(l)-qF(r)=0 . \tag{4.1}$$
The first equation says that the heights are equal. The second says that the means of $f$ are equal. If two best histograms are the same function $H>0$ but not the same list, then almost surely a knot $t$ of one of them is a free cut of the other one, $R$: the heights are the same on both sides of $t$, so $R$ with the knot $t$ added is best too. If the means were different, it would have a force at $t$, and by Lemma A $t$ would be a knot of $R$. (Lean: `balance_cut` in `FreeCuts/Balance`.)

> **Lemma F.** Let $f$ be continuous on $(0,1)$. Almost surely the following does not occur: a best histogram $R$ has a knot at an observation in $(0,1)$, has $H>4\operatorname{osc}f$ in all bins, and has a free cut in a bin that contains exactly one turning point of $f$, with $f$ strictly monotone on both sides of it.

*Proof* (Lean: `freePeak_null` in `UniqueKnots/CutFree`). **Two samples.** Let $X_i<X_i'$ for all $i$. Let $R,R'$ be best histograms as above for $X$ and $X'$, with the same counts, the same observations at their knots, and a free cut with the same count in the same bin. Let $z_0<\dots<z_N$ and $z_0'<\dots<z_N'$ be the places of their knots. I show that this is impossible.

*Exchange.* The places $\min(z_i,z_i')$ with the same counts are allowed for $X$, and $\max(z_i,z_i')$ for $X'$. Let $b(l,r)$ be the loss of a bin with the share $c$ of the observations. For $l<l'<r'<r$ let $a,m,d$ be the lengths of $[l,l'],[l',r'],[r',r]$, and let $\alpha,\delta$ be the means of $f$ on the first and the last of them minus the mean on the middle one. Then
$$b(l,r)+b(l',r')-b(l,r')-b(l',r)=\frac{c\,ad}{a+m+d}\Bigl(\frac{c/m+2\alpha}{a+m}+\frac{c/m+2\delta}{m+d}\Bigr)>0 . \tag{4.2}$$
So the sum of the two losses does not grow in the exchange, and it falls if $z,z'$ cross in a bin. But both are best. So they do not cross, and $\min(z,z')$ and $\max(z,z')$ are best too.

*All inner knots move strictly to the right.* A knot at an observation does. Let $z_i=z_i'$ be a free knot. It is free in $\min(z,z')$ and $\max(z,z')$ too, so $E(z_i-)=E(z_i+)$ in both. Now $E(z_i-)$ grows strictly with $z_{i-1}$, and $E(z_i+)$ falls strictly with $z_{i+1}$, by the same computation. So $z_{i-1}=z_{i-1}'$ and $z_{i+1}=z_{i+1}'$. In other words, if a knot moves, then its inner neighbours move, and in the same direction, since $z,z'$ do not cross. There is one knot at an observation, so all inner knots move to the right.

*The balance is destroyed.* Let $[l,r]$ and $[l',r']$ be the bins with the free cut. Then $l\le l'$ and $r\le r'$, not both equal, and $\varphi=0$ for both. Let the turning point be a maximum. At a zero of $\varphi$ the mean of $f$ on $[l,t]$ and on $[t,r]$ is the same number $\bar f$, and
$$f(t)>\bar f,\qquad f(l)<\bar f,\qquad f(r)<\bar f . \tag{4.3}$$
Indeed one of $[l,t]$, $[t,r]$ does not contain the turning point inside. $f$ is strictly monotone on it and highest at $t$. So $f(t)>\bar f$, and at the other end of this part $f<\bar f$. On the other part $f$ is unimodal with mean $\bar f$ and starts at $t$ with a value above $\bar f$. So it ends below $\bar f$. Hence at a zero of $\varphi$
$$\partial_l\varphi=(1-q)(f(t)-f(l))>0,\qquad\partial_r\varphi=q(f(t)-f(r))>0 .$$
So on the straight path from $(l,r)$ to $(l',r')$ $\varphi$ increases at each of its zeros, and cannot be zero at both ends. For a minimum take $-f$.

**The null set.** There are finitely many cases: the counts, the observations at the knots, the bin, and the count of the free cut. The set $S$ of the samples of one case contains no two samples with $X_i<X_i'$ for all $i$. So $S$ is a part of the boundary of $\{x:\ x_i\ge y_i\text{ for all }i\text{, for some }y\in S\}$. The boundary of a set that is closed upwards has measure $0$. (In Lean: `IsUpperSet.null_frontier`. $S$ need not be measurable.) $\square$

*Remark (local version).* It is enough that $H>4\operatorname{osc}f$ in the bins between two knots $u<v$ of $R$ at observations, with the free cut in one of these bins. Exchange only the knots between them. As $u<u'$ and $v<v'$, the parts outside do not notice it: $\min(u,u')=u$ and $\max(u,u')=u'$, and the same for $v$. The rest of the proof is unchanged. This is used in section 6. In Lean it is `free_null` in `OneCount/Free`, with a shorter proof that all knots move: take the first knot between $u$ and $v$ that does not move to the right. As nothing crosses, it is at the same place $x$ in both lists. As $X_i<X_i'$ for all $i$, its count allows it to move to the left for $X$ and to the right for $X'$. So $E(x-)\ge E(x+)$ in the smaller list, and $E(x-)\le E(x+)$ in the larger one. But its left neighbour moves, so $E(x-)$ grows strictly from the smaller to the larger list, and $E(x+)$ does not grow. This is a contradiction.

**In words.** If all observations move to the right, all knots move to the right. This moves both ends of the bin, and both raise $\varphi$. So the balance is destroyed at once. *Symmetry of $f$ does not matter.* It helps only if the whole histogram has no knot at an observation. This is the case of the simulations: for $n=2,4,8$ the numbers $0.44$, $0.10$, $0.03$ for $6x(1-x)$ come from histograms in which all knots are free.

An earlier proof moved one observation, and used the Hessian of the loss, the theorem of Perron and Frobenius, and Fubini. It needed $f\in C^1$. The report is about that proof.

## 5. Proof of Theorem 2

**Theorem 2 is proved in Lean** (`one_list` in [UniqueKnots/CutMain.lean](../lean/UniqueKnots/CutMain.lean)). Let $\mathfrak m=\min f$, and let $\varepsilon\le\mathfrak m/1000$ be less than the growth of $W=\int(|f'|+|f''|)$ between any two turning points. By the proof of Theorem 1, off an event of probability $Ce^{-cn^{1/6}}$ all best histograms are the same function, $H\ge\frac12\mathfrak m$, and $W$ grows by at most $\varepsilon$ in each bin (`one_histogram_bins`). So each bin contains at most one turning point, and $H>4\operatorname{osc}f$. A bin without a turning point has no free cut, by (4.1). So by Lemma F it is enough that every best histogram has a knot at an observation.

> **Lemma G.** Let $f$ be a positive $C^2$ density on $[0,1]$ and $U\subset(0,1)$ an interval with $f'(x)\ne0$ for some $x$ inside. With probability at least $1-Ce^{-cn^{1/6}}$ there is an observation in $U$ that is a knot of every best histogram.

*Proof* (Lean: `shared_observation` in `UniqueKnots/ObsMain`). This is the lemma on shared knots of section 2, with one more look at its proof. The shared knot there is a cut in one of about $n^{1/3}$ blocks. In each block the cut is the mark of a certain shape of the data ([clt-lean.md](clt-lean.md), Lemmas 3 and 4), and this mark is an observation. $\square$

So no best histogram has a free cut, off a null set and an event of probability $Ce^{-cn^{1/6}}$. By section 4 each knot of a best histogram is a knot of every other one. $\blacksquare$

So also histograms of type $\alpha$ of [Ties], without any knot at an observation, have a probability that tends to $0$ here. This was expected in [Ties].

## 6. Ends

**What the proof still gives.** *Proof of Theorem 3.* Let $\lambda(x)=n|x|f(x)$ at a pole at $0$ or at a tail. Tame $f$ is convex near such an end. By [CG, section 4.2] (with [variance-tails.md], Lemmas 2 to 4 and 6) a block at $x$ with $\lambda(x)\ge\kappa_1$ lies between two shared knots, between which all best histograms agree, off an event of probability $Ce^{-c\lambda(x)^{1/6}}$. This needs enough blocks on both sides of it. So let the compact middle part reach beyond the first block by a constant factor. (Two knots in the middle part replace the condition "no bin contains $K_E$".) A shell $[T,2T]$ meets at most $C(1+\lambda^{1/3})$ blocks. As $\theta$ is bounded away from $1$, $\lambda$ changes at least geometrically from shell to shell. So the sum of $C\lambda^{1/3}e^{-c\lambda^{1/6}}$ over all shells with $\lambda\ge K$ is at most $\eta$ if $K$ is large. The expected number of observations beyond a point $x$ is comparable to $\lambda(x)$.

*The middle part.* It consists of finitely many pieces on which $f$ is strictly monotone and convex or concave. With probability $\to1$ there are shared knots close to both sides of each point where two pieces meet ([gap-lean.md](gap-lean.md), Theorem 6), so Lemma B' gives one function there.

*Lemma G in the middle part.* The shared knots of that theorem are cuts of the same blocks, so they are observations. So there is a shared knot at an observation on each side of all turning points, in the middle part, where all bins are short and all heights are bounded below. So Lemma F in its local version excludes free cuts. $\blacksquare$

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

**But these pairs are never best.** For example, take $(1,8,4)$ and $(10,2,1)$ with $T=0$ and $s=1$. The knots are at $-0.2,-2.2,-4.2$ with counts $12,4,0$ and at $-2.5,-3.5,-4.5$ with counts $3,1,0$. The tie value is $90$. The chain with counts $13,12,4,3,1,0$ at these places has the loss $89.43$. The reason is general, and holds for every zero and every tail: [unique-ends.md](unique-ends.md), written after this section. It has two short lemmas, here for two best histograms $P,Q$ with a common knot at $T$ and the same count there:

* *Equal bins.* If $E_P(T-)=E_Q(T-)>0$ and the heights of the bins to the left of $T$ are different, then one knot of one of them, added to the other one, strictly lowers its loss.
* *Equal marginal losses.* Almost surely, $E_P(T-)=E_Q(T-)$ and $E_P(T+)=E_Q(T+)$ if $T$ is at an observation.

So the bins are equal, one after the other, up to the end. Here $E(T)=2sA(T)$ for a chain with a free start, so the second lemma is not even needed.

> **Theorem 4.** Let $f(x)=2x$ on $[0,1]$. For every $n$, almost surely all best histograms are the same function, and $m^-=m^+$.

*Proof* (Lean: `ramp_unique` in [LinearZero/RampMain.lean](../lean/LinearZero/RampMain.lean)). Let $P,Q$ be best. In every bin $E'=2Hf'=4A'$, so $E-4A$ is constant between knots with a force. Let $z$ be the last common knot before $1$. By Lemma A there are no forces after $z$. So $E(1)=E(z+)+4(1-A(z))$ for both.

*$E(z+)$ is the same for both.* If $z$ is an inner knot, this is the second lemma. (A knot with $E(z-)\ne E(z+)$ is at an observation. If $z$ is not at one, both can move it, and the lemma holds too.) If $z=0$, no knot has a force, and both first bins are empty, so $E(0)=0$ for both: suppose that the first bin is occupied. Then $E(0)\ge0$, since moving the start to the right does not help. So $H\ge\sqrt{2(R+S)}$ in a bin with the shares $S<R$ to the left of its ends, and the lengths have the sum
$$1\le\sum\frac{R-S}{\sqrt{2(R+S)}}<\sum\int_S^R\frac{dr}{2\sqrt r}=1 ,$$
which is false.

So $E_P(1)=E_Q(1)$. In an occupied bin $E(r-)\ge H^2>0$ at the right end $r$, as $f$ increases. So by the two lemmas the bins are equal, one after the other from $1$ to the left, until no observation is left. $\blacksquare$

So ties are possible for a strictly monotone analytic density at every fixed $n$ ([Ties], Theorem 1), but not for the simplest one. By reflection the same holds for $2(1-x)$.

## 7. What is open

| Case | State |
|---|---|
| Positive $C^2$ on $[0,1]$ | One function: proved, any $f$ (Lean). One list of knots: proved for finitely many turning points (Lean) |
| Zeros at the ends, and tails of any kind | $\Pr(m^-=m^+)\to1$ (Lean): [unique-ends.md](unique-ends.md), Theorem C. This covers the normal, the exponential and Beta$(a,b)$ with $a,b\ge1$, not both $1$ |
| $2x$ and $2(1-x)$ | Unique almost surely at every $n$ (Theorem 4, Lean) |
| Poles of an order in $(0,1)$ at the ends, so Beta$(a,b)$ with $a<1$ or $b<1$. Jumps and zeros inside | Unique with probability $\to1$, on paper: [unique-poles.md](unique-poles.md) |
| Poles of order $1$, and poles $\lvert x-z\rvert^{-b}$ inside | Open |
