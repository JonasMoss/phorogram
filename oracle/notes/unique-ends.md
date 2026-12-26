# Uniqueness at the ends: only the bins next to a common knot matter

*By an AI agent. A second AI agent read sections 1 to 4 and found no error, and another one found the same proof on its own for $f(x)=2x$, where it is in Lean (`equal_edge`, `same_bin` in `oracle/lean/LinearZero`). Lemmas 1 and 2 and the consequence for large $n$ (Theorem C) are in Lean too. "Lemma H" is a lemma of an earlier version of [unique.md](unique.md): for $f(x)=sx$, two different stationary chains with free starts and the same last knot are never both best. It is a special case of Lemma 1, and is no longer stated there.*

**In one sentence.** If two best histograms have a common knot at an observation $T$, then almost surely they are equal on the whole side of $T$ on which $f$ goes down to an end, for every sample size and for every zero or tail (powers, exponential, normal, power tails, no condition on the shape), so that among the ends only poles remain open.

Notation as in [unique.md](unique.md) = [U]. $A_P$ is the polygon of $P$, $H=A_P'$, and in a bin with mean $\bar f$ of $f$ the marginal loss is $E(x)=H^2-2H\bar f+2Hf(x)$. In an empty bin $H=E=0$. "The count at a knot" is the number of observations before it. For a knot at an observation it has two possible values.

## 1. Results

> **Lemma 1 (two bins).** Let $f$ be any locally integrable function, continuous at $T$. Let $P$ and $Q$ be histograms for the same sample with a common knot at $T$, with the same count there. Let $[l_P,T]$ and $[l_Q,T]$ be their bins to the left of $T$, and let $E_P(T-)=E_Q(T-)=\kappa>0$. If the two heights are different, then $l_P\ne l_Q$, and the start of the shorter bin, added to the other histogram, strictly lowers its loss. The same holds to the right of $T$, with $E(T+)$.

> **Lemma 2 (equal marginal losses).** Let $f$ be a continuous density. Almost surely the following holds for every observation $X_i$ and both counts $j$. All best histograms with the knot $(X_i,j)$ have the same $E(X_i-)$, and they have the same $E(X_i+)$.

> **Theorem A (ends).** Let $f$ be continuous, and strictly increasing on $(\alpha,\beta)$, where $\alpha\ge-\infty$ is the left end of the support. For every $n$, almost surely: if two best histograms have a common knot, with the same count, at an observation $T\in(\alpha,\beta)$, then they have the same knots to the left of $T$. For decreasing $f$ the same holds to the right of $T$.

> **Theorem B (inside).** Let $f$ be a continuous density. For every $n$, almost surely: if two best histograms have a common knot, with the same count, at an observation, and if $H>2\operatorname{osc}_Bf$ in every bin $B$ of both, then they are the same function. If $f$ is also strictly monotone between finitely many turning points, they differ at most by free cuts in bins with a turning point.

> **Theorem C (large $n$, in Lean).** Let $f$ be a tame density with the support $D$, an interval, a half-line or the line. Let $f$ be continuous on $D$, positive inside of $D$, and constant on no interval. Then $\Pr(m^-=m^+)\to1$.

This is `oneNumber` in [OneCount/Main.lean](../lean/OneCount/Main.lean). Here *tame* is the class `Shape`: finitely many pieces on which $f$ is $C^2$, strictly monotone, and convex or concave, and an order of decay at the ends that has a limit. In Lean for all normal, Cauchy and exponential densities, all gamma densities with a shape of at least $1$, and all Beta$(a,b)$ with $a,b\ge1$, not both $1$ (`named_sameNumber`). The logistic and Laplace densities satisfy the conditions too, but this is not checked in Lean. Kinks are allowed. The proof is: a shared knot at an observation on both sides of each turning point, Theorem A towards the ends, Lemma 1 between the turning points, where all bins are high, and Lemma F of [U] in its local version against free cuts. It counts bins and does not compare lists, since best histograms can still differ by empty bins at the ends.

No equality of losses is used in Lemma 1. Theorem A has no condition such as convex, concave or log-concave. Lemma H of [U] has the same assumptions as Lemma 1 and more. There $f(x)=sx$, and $E=2sA$ gives $E_P(T)=E_Q(T)=2sA(T)>0$ for free. So Lemma H is a special case, and only the last bins matter in it.

**What this says about the cases asked for.** Let $T$ be the last common knot at an observation before the end.

| End | State |
|---|---|
| Zero $x^a$, $a>0$, at $0$ | (N) of [U] cannot hold. Unique beyond $T$ almost surely, every $n$ (Theorem A) |
| Tails: $e^{-x}$, normal, $x^{-g}$ with every $g>1$ | the same |
| Any other end towards which $f$ strictly decreases | the same |
| Pole $x^{-b}$, $0<b<1$ | Proved if the marginal loss at $T$, on the side of the pole, is positive. If not, only numerics (section 6) |
| Lemma H itself, without $E_P(T)=E_Q(T)$ | False for $f=x^{-2}$, also with equal losses (section 5) |

## 2. Proof of Lemma 1

Write $H_P,H_Q$ for the two heights and $\bar f_P,\bar f_Q$ for the two means of $f$. As $\kappa>0$, both heights are positive. By assumption
$$H_P-2\bar f_P+2f(T)=\frac\kappa{H_P},\qquad H_Q-2\bar f_Q+2f(T)=\frac\kappa{H_Q}. \tag{2.1}$$
Subtract, with $\Delta H=H_Q-H_P\ne0$ and $\Delta\bar f=\bar f_Q-\bar f_P$:
$$\Delta H-2\Delta\bar f=\kappa\Bigl(\frac1{H_Q}-\frac1{H_P}\Bigr)=-\frac{\kappa\,\Delta H}{H_PH_Q}. \tag{2.2}$$
If $l_P=l_Q$, then $\Delta\bar f=0$, and (2.2) gives $\Delta H=0$. So $l_P\ne l_Q$. Let $l_P<l_Q$, and $b=T-l_Q$, $a=l_Q-l_P$. Add the knot $l_Q$ to $P$, with the count that it has in $Q$. This is allowed, as both histograms are allowed for the same sample. At $l_Q$
$$D:=A_P-A_Q=b\,\Delta H,\qquad G_P:=\int_{l_P}^{l_Q}(\bar f_P-f)=\int_{l_Q}^T(f-\bar f_P)=b\,\Delta\bar f .$$
The heights of the two parts are $H_P-\frac Da$ and $H_P+\frac Db$. So the loss of $P$ changes by
$$\Bigl(\frac1a+\frac1b\Bigr)D\,(D-2G_P)=\Bigl(\frac1a+\frac1b\Bigr)b^2\,\Delta H\,(\Delta H-2\Delta\bar f)=-\Bigl(\frac1a+\frac1b\Bigr)\frac{b^2\kappa\,(\Delta H)^2}{H_PH_Q}<0 .\qquad\blacksquare \tag{2.3}$$

*Remark.* If $\kappa<0$, the sign in (2.3) is the other one. If the heights are equal and $\kappa\neq0$, then $\bar f_P=\bar f_Q$ by (2.1), so either the bins are equal, or $l_Q$ is a free cut in the bin of $P$.

## 3. Proof of Lemma 2

Fix $i$, $j$ and all observations except $X_i=t$. Let $J$ be the interval between its two neighbours. For $t\in J$ let $M(t)$ be the least loss to the left of $t$ of a histogram with the knot $(t,j)$. If a best histogram $P$ has the knot $(t,j)$, then its left part attains $M(t)$, since one may exchange left parts.

Let $P$ and $Q$ be two such histograms, with $e_P=E_P(t-)<e_Q=E_Q(t-)$. Let the observation and the knot move together from $t$ to $t'$, and keep all other knots and all counts. For $t'$ near $t$ this is allowed for the new sample. The derivative of the loss in the right end of a bin is $-E$. So
$$M(t')\le M(t)-e(t'-t)+o(|t'-t|)\qquad\text{for }e=e_P\text{ and for }e=e_Q .$$
Choose a rational $r$ with $-e_Q<r<-e_P$. Use $e_Q$ for $t'>t$ and $e_P$ for $t'<t$. Then $M(t')-M(t)<r(t'-t)$ for all $t'\ne t$ near $t$. So $t$ is a strict local maximum of $M(t)-rt$. A function on $J$ has at most countably many strict local maxima. So there are only countably many such $t$. $X_i$ has a density for given values of the others, so this has probability $0$. The right side is the same. $\blacksquare$

$M$ is an arbitrary function here. Analytic $f$ is not needed.

## 4. Proof of Theorems A and B

**Theorem A.** Let $f$ increase. Work on the event of Lemma 2, and let all observations be different. To the left of $T$ no empty bin has an occupied bin to its left: moving the right end of the occupied bin to the right would lower the loss, as $f$ increases. So empty bins are only at the start. In an occupied bin $[l,r]$
$$E(r-)=H^2+2H(f(r)-\bar f)\ge H^2>0. \tag{4.1}$$
So $E(r-)>0$ if the bin is occupied, and $E(r-)=0$ if it is empty.

Let $P,Q$ be best with the common knot $T$. *Claim: if $r$ is a common knot, $r\le T$, with the same count and $E_P(r-)=E_Q(r-)$, then the bins to the left of $r$ are equal, and their left end $l$ has the same properties, or $P=Q$ to the left of $r$.*

* If $E(r-)=0$, both bins are empty, and so is everything to the left.
* If $E(r-)>0$, the heights are equal by Lemma 1, since both histograms are best. By (2.1) also $\bar f_P=\bar f_Q$. The mean of $f$ on $[l,r]$ is strictly increasing in $l$, so $l_P=l_Q=:l$, and the counts at $l$ are equal.
* If $l$ is an observation, $E_P(l-)=E_Q(l-)$ by Lemma 2. If $l=\alpha$, nothing is left to show. Otherwise $l$ can move a little to both sides, so $E$ is continuous at $l$ in both histograms, and $E_P(l-)=E_P(l+)=E_Q(l+)=E_Q(l-)$. Here $E(l+)$ is the same, as the bins are the same.

At $r=T$ the assumption holds by Lemma 2. There are finitely many bins. $\blacksquare$

**Theorem B.** Now $E(x)\ge H^2-2H\operatorname{osc}_Bf>0$ at all points of all bins, and all bins are occupied. Start at the common knot, and go to the left. By Lemma 1 the heights of the two bins are equal. If $l_P<l_Q$, then $\bar f_P=\bar f_Q$ by (2.1), so $A_P=A_Q$ at $l_Q$, and to add the knot $l_Q$ to $P$ does not change its loss, by the formula for the change with $D=0$. So the new $P$ is best too, and it is the same function. Now the two bins are equal. Go on at $l_Q$ as in Theorem A. The number of knots of $P$ and $Q$ together is finite, so this ends. The same works to the right. If $f$ is strictly monotone on the longer bin, $\bar f_P=\bar f_Q$ gives $l_P=l_Q$. $\blacksquare$

**When is there a common knot?** By Lemma A of [U], almost surely every knot with nonzero force is a knot of all best histograms, with the same count. Such a knot is at an observation. So Theorem A applies from the last of these knots before the end. If there is none, all knots of all best histograms are stationary (type $\alpha$ of [ties.md](ties.md)), and nothing is said here.

**Large $n$ (a corollary that relies on [U]).** Let $f$ be as in Theorem 3 of [U] inside the interval. Let each end be a finite end at which $f$ is positive and $C^2$ up to the end, or any end towards which $f$ is strictly decreasing: a zero or a tail, with no condition on its order. Then $\Pr(m^-=m^+)\to1$, and with probability $\to1$ the best histogram is unique as a list of knots. *Proof.* Choose a compact interval inside, which reaches into the monotone piece at each zero or tail. By the proof of Theorem 3 in [U], with probability $\to1$ all best histograms agree there, and each of these pieces contains a knot of them at an observation (Lemma G there). Beyond this knot use Theorem A. $\square$ This covers the exponential, the normal, the logistic, power tails, and Beta$(a,b)$ with $a,b\ge1$ and $(a,b)\neq(1,1)$. I have not checked again the steps taken from [U].

Theorem B can also replace Lemma B' in the proof of Theorem 1 of [U], once there is one common knot at an observation: rigidity is then not needed.

**A pole.** Let $f$ increase to a pole at the right end $\beta$, and let $T$ be the last common knot at an observation. If $E(T+)>0$, then the proof of Theorem A works to the right of $T$ as well: $E$ increases in each bin and is continuous at the free knots, so it stays positive. So $P=Q$ up to the pole. So a tie with positive probability needs
$$E(T+)\le0,\quad\text{that is}\quad H\le2\,(\bar f-f(T))\ \text{ in the first bin to the right of }T. \tag{4.2}$$
The same condition is necessary at a finite end with $f(\beta)>0$. This is excluded for large $n$ there, since the bins are short, but not at a pole.

## 5. Lemma H in its first form is false for $x^{-2}$

Let $f(x)=x^{-2}$ on $(-\infty,-1]$ and $T=-1$. Total content $1.44$, free starts, free inner knots, $E=0$ at the starts. Shares of the content from the start to $T$:

* $P$: $(0.72,\,0.006,\,0.274)$, knots $-101.5428,\,-1.859027,\,-1.767166,\,-1$.
* $Q$: $(q,1-q)$ with $q=0.604145965866\ldots$, knots $-49.52936,\,-2.107454,\,-1$.

Both have the loss $-0.248268329858944\ldots$. The counts are compatible with one sample. Every other histogram with knots from the two lists has a loss that is higher by at least $7.5\cdot10^{-4}$ of $|\text{loss}|$, except $P$ or $Q$ with an empty bin added at the start. Computed with 50 digits, $q$ to about 20 digits. So here no combination of knots is better, although the losses are equal. $E(T)$ is $0.7111$ for $P$ and $0.8059$ for $Q$. So if $T$ moves, the tie is lost, in accordance with Lemma 2. I did not check that $P$ and $Q$ are best for a real sample.

So equality of losses at one $T$ is not enough. Equality for a set of $T$ of positive measure is, since it gives equality of $E(T)$.

## 6. Numbers

Random pairs of chains with positive real contents, the same $T$ and the same total content, positive definite Hessian, up to six bins. "Works" means that one knot of one chain, added to the other one, lowers its loss. Extended precision, no rigorous error bounds. "Fails" is about one added knot, except in section 5.

* **Lemma 1.** (2.3) was checked in 40 digits for 2744 random pairs of bins and random smooth $f$ that are not monotone. The error is below $10^{-38}$.
* **Free starts, equal losses, $E(T)$ not equal.** Always works in the samples for $x^a$ with $a=0.1,0.5,1,2,5$, for $e^x$ and for the normal tail. It fails for $|x|^{-2}$ (section 5), and for a convex function with a kink (slope $1$, then slope $5$). For a concave kink it did not fail.
* **Free starts, losses not equal.** Rare failures for $x^{0.1}$, $x^{12}$, $|x|^{-2}$, $|x|^{-6}$ and the normal tail.
* **Poles, $E_P(T+)=E_Q(T+)<0$.** $f=|x|^{-b}$ on $[-1,0)$, $T=-1$, chains up to the pole. About $105\,000$ pairs for $b=0.3,0.5,0.65,0.8,0.95$, losses not equal. It always works. For $f=(x+1.1)^8$ on $[-1,0]$ and for functions with steep steps it often fails. So a proof must use the pole.

## 7. Open

* **Poles.** *Conjecture:* let $f(x)=|x|^{-b}$ on $[T,0)$, $0<b<1$, and let two different stationary chains from $T$ to $0$ have the same content and the same $E(T+)\le0$. Then one knot of one of them lowers the loss of the other. With Lemma 2 this would give uniqueness almost surely beyond the last common knot at an observation, at every pole that is an exact power. It is not needed any more: [unique-poles.md](unique-poles.md) proves uniqueness for large $n$ in another way.
* **Fixed $n$.** For $f$ increasing on $[0,1]$, two best histograms can still differ to the right of the last common knot at an observation, under (4.2), or if there is no such knot. For $f(x)=2x$ both are excluded ([U], Theorem 4). For $x^a$ and the exponential density they are not excluded here.
* **Equal losses only.** For $x^a$, $e^x$ and the normal tail Lemma H may hold for equal losses without $E_P(T)=E_Q(T)$. This is not needed for uniqueness.
