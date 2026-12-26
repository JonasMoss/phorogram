# Uniqueness with poles, jumps and zeros

*By an AI agent. Not in Lean. A second AI agent read the first version line by line ([report](../reviews/unique-poles-referee.md)): Theorems 1 and 2 hold, with one gap in Lemma 4 and small repairs. The first author checked the report and built it in. Nobody else has read these changes: the proof of (K), the proofs of Lemmas 3 and 4, the first paragraph of section 4, and the paragraph on empty bins in section 6. Section 8 is new and not refereed.*

**In one sentence.** For a tame density that is constant on no interval, with any jumps, zeros, cusps and tails, with poles of any order in $(0,1)$ at the ends of the support, and with logarithmic poles anywhere, the best histogram is unique as a list of knots with probability $\to1$. This contains every Beta density except the uniform one, and every Gamma density. Poles $|x-z|^{-b}$ inside the support remain open, and so do poles of order $1$.

[U] is [unique.md](unique.md), [E] is [unique-ends.md](unique-ends.md), [T] is [variance-tails.md](variance-tails.md). Notation as there. In a bin with height $H$ and mean $\bar f$ of $f$, $E(x)=H^2-2H\bar f+2Hf(x)$. $E(k+)$ and $E(k-)$ are the values at a knot $k$ in the bins to the right and to the left of it. In an empty bin $H=E=0$. Neighbouring empty bins are joined. A bin $[l,r]$ has the loss $\ell(l,r)$, and
$$\partial_l\ell=E(l+),\qquad\partial_r\ell=-E(r-),\qquad\partial_l\partial_r\ell=-\frac{E(l+)+E(r-)}{r-l}. \tag{0.1}$$
A knot is *free* if it is not at an observation, not at an end of the support, and $f$ is continuous there. $E$ is continuous at the free knots of a best histogram. "Common knot" means: the same place and the same count, in all best histograms.

## 1. Results

**Setting.** The support is a closed interval $D$, bounded or not, and knots are in $D$. There is a finite set $Z\subset D$ that contains the finite ends of $D$. On each component of $D\setminus Z$, $f$ is positive, $C^2$, convex or concave, and $f'\ne0$. So $f$ has limits $f(z\pm)\in[0,\infty]$ at each $z\in Z$. Every tame density that is positive off finitely many points of $D$ and constant on no interval is of this kind.

A pole of $f$ at $z$ (from one side) is called

* *mild*, if $|x-z||f'(x)|$ is bounded near $z$ on this side. Example: $\log\frac1{|x-z|}$;
* *of order $b$*, if $\frac{|x-z||f'(x)|}{f(x)}\to b$. A tame density has an order at each pole, and $0\le b\le1$.

> **Theorem 1 (all special points together).** Suppose that every pole inside $D$ is mild, and that every pole at an end of $D$ is mild or of an order $b\in(0,1)$. Then with probability $\to1$ there is only one best histogram, as a list of knots. In particular $\Pr(m^-=m^+)\to1$.

Nothing is asked of jumps, zeros, cusps, kinks, turning points and tails. At a jump the two limits may be any numbers in $[0,\infty)$, and knots may sit at the jump.

| Case asked for | Result |
|---|---|
| Beta$(\frac12,\frac12)$, $x^{-b}$ at an end | Unique with probability $\to1$ (sections 5 and 6) |
| Jumps inside | the same (sections 3 and 4) |
| Zeros inside, $c\lvert x\rvert$, $cx^2$, $\lvert x\rvert^a$ with $a>0$ | the same |
| Poles $\lvert x\rvert^{-b}$ inside, $0<b<1$ | Open. A tie needs $E\le0$ at two places (section 8) |
| Order $1$, and order $0$ but not mild | Open |

The proof has three parts. *Marching* (section 3): from a common knot at an observation, equality goes from bin to bin as long as $E>0$. It needs no estimate for a zero. *Free cuts* (section 4). *Poles* (sections 5 and 6): here $E$ can be negative, and the proof uses an exact statement on powers:

> **Theorem 2 (exact power).** Let $f(y)=(1-b)y^{-b}$ on $(0,\infty)$, $0<b<1$. For a list $c=(c_1,\dots,c_m)$ of positive numbers and $s>0$ consider the places $s=y_0>y_1>\dots>y_m=0$, where the bin $[y_i,y_{i-1}]$ has the content $c_i$. There is exactly one place for the inner knots where the total loss is stationary. Let $\kappa_c(s)$ be the marginal loss $E$ at $s$ there. If $c\ne c'$, then $\kappa_c(s)=\kappa_{c'}(s)$ only for a discrete set of $s\in(0,\infty)$.

**What is used from other notes.**

* (S) *For each nonempty open interval $U$ in a component of $D\setminus Z$, with probability $\to1$ some observation in $U$ is a common knot.* In Lean for every density: `obs_likely` in [ObsCuts.lean](../lean/OneCount/ObsCuts.lean).
* (K) *Let $z$ be an end of $D$ with a pole of an order $b\in(0,1)$. For each $\eta>0$ there is $K$ such that for all large $n$, with probability at least $1-\eta$, there is a common knot at an observation with at most $K$ expected observations between it and $z$.* *Proof.* Take the blocks of [T], section 2, numbered from the pole on, up to a fixed compact interval $K_E$ near $z$. By [T], Lemma 6, none of the first $k$ is decoupling with probability at most $Ce^{-c\sqrt k}$. A decoupling block contains an observation that is a knot, with a fixed count, of every best histogram without a bin $\supset K_E$ ([T], Lemmas 2 and 4). By (S) there is no such bin, with probability $\to1$. The proofs in [T] use $f$ and the data only between $z$ and the far end of $K_E$. This part has probability less than $1$, so a fixed $n$ in place of the Poisson model costs a constant factor. A B-block has a bounded number of expected observations and ends with $\lambda=n|x-z|f(x)$ bounded. An A-block has at most $C\lambda^{2/3}$ of them, and $\lambda$ grows on it by a bounded factor. So the first $k$ blocks, and the piece before them with one expected observation, have at most $K(k)$ of them. $\square$
* Lemma A of [U]: almost surely a knot with $E(k-)\ne E(k+)$, at a place where $f$ is continuous, is a common knot.
* Lemma 1 of [E] (two bins), Lemma 2 (equal marginal losses) and Theorem A (monotone pieces). [E] states the last two for continuous $f$. The proof of Lemma 2 moves one observation a little, so it needs continuity only near this observation, which holds almost surely here. The proof of Theorem A uses $f$ only on the monotone piece.

## 2. Four small facts on best histograms

Let $P$ be best.

**(F1) Neighbours.** For neighbouring bins with heights $H,H'$ and means $\bar f,\bar f'$, the number $H'-H$ lies between $0$ and $2(\bar f'-\bar f)$. *Proof.* If the knot between them is removed, the loss changes by $\frac{ab}{a+b}\bigl(2(H'-H)(\bar f'-\bar f)-(H'-H)^2\bigr)$, where $a,b$ are the lengths. $\square$

**(F2) Free knots.** $E(k-)=E(k+)\ge0$ at a free knot $k$. *Proof.* Open an empty bin $[k,k+\delta]$. No observation is passed. The loss changes by $\delta E(k+)+o(\delta)$. $\square$

**(F3) Bins next to an empty bin.** Let $[l,r]$ be an occupied bin and let the bin to the right of $r$ be empty. If $f$ is continuous at $r$ and increases strictly near $r$, then $E(r-)<0$, and $r$ is at an observation. If $f$ increases strictly on $[l,k]$, where $[r,k]$ is the empty bin, this is impossible. The same holds to the left with decreasing $f$. *Proof.* $r$ can move to the right, so $E(r-)\le0$. For fixed $l$ and content, $\frac{r-l}HE(r-)=p-2\int_l^rf+2(r-l)f(r)$, $p$ the content, is strictly increasing in $r$. So if $E(r-)=0$, the loss falls when $r$ moves to the right. So $E(r-)<0$, and by (F2) $r$ is not free. If $f$ increases on $[l,k]$, then $f(r)\ge\bar f$ and $E(r-)\ge H^2>0$. $\square$

**(F4) One step.** Almost surely the following holds. Let $P,Q$ be best with a common knot $k$ of both, $E_P(k+)=E_Q(k+)>0$. Then the bins to the right of $k$ have the same height and the same mean of $f$. If they are not equal, the end of the shorter one is a free cut of the longer one, and if it is added there, the loss and the function do not change. The new knot, or the common end if the bins are equal, is again a common knot of both. If $f$ is continuous there, the values $E(\cdot+)$ of both are again equal. The same holds to the left. *Proof.* [E], Lemma 1 and the proof of Theorem B. The last claim is [E], Lemma 2, at an observation, and continuity of $E$ at a free knot. $\square$

*Marching* is the repeated use of (F4). The number of knots of $P$ and $Q$ together is finite, so it ends. During the march $P$ and $Q$ may be replaced by best histograms that are the same functions with more knots.

## 3. Crossing a special point

Let $z\in Z$ be inside $D$. Call a side of $z$ *low* if the limit of $f$ there is $0$, and *high* otherwise. On a low side $f$ decreases strictly towards $z$.

> **Lemma 3 (gluing).** Let $T_1<z<T_2$ be common knots at observations, with no other point of $Z$ in $[T_1,T_2]$. Suppose for every best histogram
>
> 1. every occupied bin $[l,r]\subset[T_1,z]$ has $E(l+)>0$, and every occupied bin $[l,r]\subset[z,T_2]$ has $E(r-)>0$;
> 2. every occupied bin $[l,r]$ with $l<z<r$, inside $[T_1,T_2]$, has $E(l+)>0$ or $E(r-)>0$;
> 3. in $[z,T_2]$ an occupied bin is not followed by an empty one on its right, and in $[T_1,z]$ an occupied bin is not followed by an empty one on its left.
>
> Then almost surely all best histograms are the same function on $[T_1,T_2]$.

*Proof.* **Claim.** *Let $R$ be best with knots $l_*<k$ in $[T_1,T_2]$. Suppose that $E(l_*+)\le0$ if $l_*<z$, and $E(k-)\le0$ if $k>z$. Then $R$ has no occupied bin in $[l_*,k]$.* Suppose that there is one in $[l_*,k]\cap[T_1,z]$. By 3 all bins between $l_*$ and it are occupied. So the bin that starts at $l_*$ is occupied and ends at or before $z$, and $E(l_*+)>0$ by 1, a contradiction. In the same way there is none in $[l_*,k]\cap[z,T_2]$. So the only occupied bin is some $[c,d]$ with $c<z<d$. By 2 let $E(c+)>0$. Then $c\ne l_*$, so the bin before $c$ is empty, and the loss falls if $c$ moves to the left. If $E(d-)>0$, move $d$ to the right.

Let $P,Q$ be best. By [E], Lemma 2, $E$ is the same for both at $T_1+$ and at $T_2-$. March from $T_1$ to the right up to the first common knot $l_*$ with $l_*\ge z$ or $E(l_*+)\le0$. Then march from $T_2$ to the left down to $l_*$, or to the first common knot $k>l_*$ with $k\le z$ or $E(k-)\le0$. $f$ is continuous at all knots that are passed. In the first case we are done. In the second one the claim says that $P$ and $Q$ are both empty on $[l_*,k]$. $\blacksquare$

> **Lemma 4 (the conditions hold).** Let the high sides of $z$ have a finite limit or a mild pole. For each sufficiently small neighbourhood $W$ of $z$ the following holds with probability $\to1$: there are common knots $T_1<z<T_2$ in $W$ at observations with 1, 2 and 3 of Lemma 3. In addition $H>0$ and $E>0$ at both ends for all bins in $[T_1,T_2]$ that lie on a high side.

*Proof.* **Constants of one side.** For a high side let $\mu>0$ be the infimum of $f$ on this side in $W$. Let $C$ be the oscillation of $f$ there if the limit is finite, and $\sup|x-z||f'(x)|$ there if there is a pole. If $W$ shrinks to $z$, then $C/\mu\to0$: with a finite limit $C\to0$, and with a pole $C$ is bounded and $\mu\to\infty$. So let $C<\frac18\mu$. For a low side put $C=0$. Then for each bin or part of a bin $[l,r]$ on this side (with $z$ as a possible end) the mean of $f$ is
$$
\text{at most }f(x)+C\text{ at the end }x\text{ away from }z,\quad\text{and on a high side also at most }f(x)+C\text{ at the end }x\text{ next to }z. \tag{3.1}
$$
For a pole, say on the right of $z=0$, the first is
$$\frac1{r-l}\int_l^r(f-f(r))\le\frac1r\int_0^r(f-f(r))=\frac1r\int_0^rx|f'(x)|dx\le C .$$

**Heights on a high side.** Let it be the right one. By (S) there are common knots $T_2<T_3$ in two given disjoint intervals in $W$, to the right of $z$. By the law of large numbers the mean of $H$ on $[T_2,T_3]$ is at least $\frac34\mu$, with probability $\to1$. So some bin there has $H\ge\frac34\mu$. Take the highest one. The means $\bar f$ are monotone on this side, so by (F1) the heights are monotone too. With a finite limit all heights on $[z,T_3]$ differ by at most $2C$. With a pole they fall away from $z$, so the highest bin is the first one after $T_2$, and all bins between $z$ and it are at least as high. In both cases
$$H\ge\tfrac12\mu>4C\quad\text{for all bins in }[z,T_2]\text{ and for the first bin to the right of }T_2. \tag{3.2}$$
By (3.1) $E\ge H^2-2HC>0$ at both ends of these bins.

**Conditions 1 and 3.** On a high side this is (3.2). On a low side $f(x)\ge\bar f$ at the end $x$ away from $z$, so $E\ge H^2>0$ there, and 3 is (F3).

**Condition 2.** Let $[l,r]$ be occupied, $l<z<r$. The mean of $f$ on one of $[l,z]$, $[z,r]$ is at least $\bar f$, say on $[z,r]$. Let $\mu,C$ belong to the right side. By (3.1) $\bar f\le f(r)+C$. If $\bar f\le f(r)$, then $E(r-)\ge H^2>0$. Otherwise the right side is high. By (3.1) the next bin on the right has a mean of at most $f(r)+C<\bar f+C$. So by (F1) and (3.2) $H\ge\frac12\mu-2C>2C$, and $E(r-)\ge H^2-2HC>0$. $\blacksquare$

*In words.* In a bin that contains $z$, $E>0$ at the end on the side where the mean of $f$ is greater. No comparison of the two sides is needed. At a zero, each bin has $E\ge H^2$ at its higher end. No smallness is needed for a zero.

## 4. No free cuts

Lemmas 3 and 4 give one function. Suppose that two best histograms are the same function with different lists. Then a knot $t$ of one of them is inside a bin $[l,r]$ of the other one, $R$, with counts $0<j<c$, and $t=(1-q)l+qr$ with $q=\frac jc$, since the heights are equal. So $R$ with the knot $t$ added is best too. Let $f$ be continuous at $t$. If the means of $f$ on $[l,t]$ and $[t,r]$ were different, there would be a force at $t$ in this histogram, and by Lemma A $t$ would be a knot of $R$. So almost surely
$$\varphi(l,r):=F((1-q)l+qr)-(1-q)F(l)-qF(r)=0\qquad\text{or}\qquad t\in Z . \tag{4.1}$$
If $f$ is strictly monotone on $[l,r]$, the first is impossible.

> **Lemma 5.** In the situation of Lemma 4, for small $W$, almost surely no best histogram $R$ has a bin $[l,r]$ in $[T_1,T_2]$ with $l<z<r$ and a place $t$ as in (4.1).

*Proof.* **Signs.** Let $\varphi(l,r)=0$, $t\ne z$. I claim that $f(t)-f(l)$ and $f(t)-f(r)$ are different from $0$ and have the same sign, or $f$ is strictly monotone on $[l,r]$. Then $\partial_l\varphi=(1-q)(f(t)-f(l))$ and $\partial_r\varphi=q(f(t)-f(r))$ have the same strict sign. By reflection let $t<z$, and take $-f$ if needed, so that $f$ increases on $[l,t]$ and $f(l)<\bar f<f(t)$. $f>\bar f$ on $[t,z)$, and the mean on $[t,r]$ is $\bar f$. So $f<\bar f$ somewhere on $(z,r)$. If $f$ decreases on the right of $z$, then $f(r)<\bar f<f(t)$. If $f$ increases there, then $f(z+)<f(z-)$. (In terms of the old $f$: both sides decrease, and $f$ jumps up.) As $W$ is small, all values of $f$ on one side of $z$ in $W$ are less than all values on the other side, so $f(r)<f(t)$.

**The chain.** Let $u\le l$ and $v\ge r$ be the nearest knots of $R$ at observations. They are in $[T_1,T_2]$. There is no empty bin between $u$ and $v$: a high side has none, and on a low side, say the left one, condition 3 leaves only an empty bin that ends at $l$. Then $l$ is not free by (F3), so $l=u$. If $l$ and $r$ are both at observations, fix all observations except the one at $r$. By the signs, or as $\partial_rt>0$, the solutions of (4.1) in $r$ are isolated. So this has probability $0$.

Otherwise let $l$ be free (if not, reflect). Let $s=(s_1<\dots<s_N)$ be the free knots between $u$ and $v$. Fix the counts, all other observations, and the indices of the observations at $u$ and $v$. Let $\Lambda(s;u)$ be the loss between $u$ and $v$. It is $C^2$ near the points in question, as $f$ is $C^1$ off $Z$. As $R$ is best, $\nabla_s\Lambda=0$ and the Hessian $M=\nabla_s^2\Lambda$ is positive semidefinite. $M$ is tridiagonal. By (0.1) its entries next to the diagonal are $-\frac{E(l'+)+E(r'-)}{r'-l'}$ for the bins $[l',r']$ between two free knots. By (F2) both numbers are at least $0$, and one of them is positive by conditions 1 and 2. So these entries are negative. Also $\partial_u\nabla_s\Lambda=-\beta e_1$ with $\beta>0$: the first bin is to the left of $z$, so $E(u+)>0$, and $E(s_1-)\ge0$.

Let $\psi=\varphi$, or $\psi=t-z$ if $t=z$. All $(u,s)$ in question are zeros of $\Psi(u,s)=(\nabla_s\Lambda,\psi)$. Let $(\xi,w)$ be in the kernel of the derivative of $\Psi$:
$$Mw=\xi\beta e_1,\qquad\partial_l\psi\,w_l+\partial_r\psi\,w_r=0,$$
with $w_r=0$ if $r=v$. $\partial_l\psi$ and $\partial_r\psi$ have the same strict sign. If $M$ is positive definite, all entries of $M^{-1}$ are positive, so $w$ is a positive multiple of $\xi$ in all entries, and the second equation gives $\xi=0$ and $w=0$. If $M$ is singular, its kernel is spanned by a vector $k>0$ (Perron and Frobenius). Multiply the first equation by $k$: $\xi\beta k_1=0$. So $\xi=0$, $w=\lambda k$, and the second equation gives $\lambda=0$. So the derivative is injective, and the zeros in question are isolated in $\mathbb R^{1+N}$. So they are countable. By Fubini's theorem the event has probability $0$. $\blacksquare$

(This is the first proof of Lemma F in [U]. The later proof by exchange needs (0.1) with a sign on whole rectangles, and near a zero I know the sign only at best histograms.)

## 5. The exact power: proof of Theorem 2

$F(y)=y^{1-b}$. A bin $[y,y']$ with content $c$ and length $h=y'-y$ has the loss $c\,\frac{c-2(F(y')-F(y))}h$. Let $E_i$ be the marginal loss in bin $i$. The pole is to the right in the notation of (0.1), with $x=-y$. So $\partial_{y_i}\Lambda=g_i:=E_i(y_i)-E_{i+1}(y_i)$. As $f$ is convex, in every bin with any ends
$$E(l+)+E(r-)=2H^2+2H\bigl(f(l)+f(r)-2\bar f\bigr)>0 . \tag{5.1}$$
So $g_i$ is strictly decreasing in $y_{i-1}$ and in $y_{i+1}$ (where these can move).

**(a) One stationary place, analytic in $s$.** A minimum exists: a bin that shrinks to a point has a loss that tends to $\infty$, as $F$ is Hoelder continuous with exponent $1-b$, and the losses are bounded below. Let $y$ be stationary. Then $H_i^2<E_i(y_i)=E_{i+1}(y_i)<H_{i+1}^2$, as $f$ increases towards the pole. Write $\Lambda=A-B$, with $A=\sum\frac{c_i^2}{h_i}$ homogeneous of degree $-1$ and $B$ of degree $-b$ in $(y_0,\dots,y_{m-1})$. $\alpha_i:=\partial_{y_i}A=H_i^2-H_{i+1}^2<0$, and $\partial_{y_i}B=\alpha_i$. So for the place $\lambda y$, with $\lambda s$ for $s$,
$$g_i(\lambda y)=\alpha_i\bigl(\lambda^{-2}-\lambda^{-1-b}\bigr)>0\quad\text{for }\lambda>1 . \tag{5.2}$$
Let $y'$ be another stationary place for the same $s$. Exchange them if needed, so that $\lambda=\max_{1\le i<m}y_i'/y_i>1$, and let $i$ attain it. Then $y_i'=\lambda y_i$ and $y_j'\le\lambda y_j$ for all $j$, also for $j=0$ and $j=m$. By the monotonicity of $g_i$, $g_i(y')\ge g_i(\lambda y)>0$. This is a contradiction.

The Hessian $M$ in $y_1,\dots,y_{m-1}$ is invertible. By (5.2), at $\lambda=1$, $(My)_i=-(1-b)\alpha_i-s\,\partial_{y_0}g_i>0$. Let $Mw=0$, $w\ne0$. Let $\lambda=\max w_i/y_i>0$ (otherwise take $-w$) be attained at $i$. Then $0=(Mw)_i\ge\lambda(My)_i>0$, a contradiction. So $y_i(s)$, the least loss $M_c(s)$ and $\kappa_c(s)=-M_c'(s)$ are real analytic on $(0,\infty)$.

**(b) Large $s$.** Let $m_c^\circ=\inf M(\cdot)$ of the list $(c_2,\dots,c_m)$ over all starts $y_1>0$, and $m_c^\circ=0$ if $m=1$. Then
$$M_c(s)=m_c^\circ-2c_1s^{-b}+O(1/s)\qquad(s\to\infty). \tag{5.3}$$
*Lower bound.* $y^{1-b}\ge ys^{-b}$ for $y\le s$. So $F(s)-F(y)\le(s-y)s^{-b}$, and the loss of the first bin is more than $-2c_1s^{-b}$, for every $y_1$. *Upper bound.* The infimum is attained: the loss of $(c_2,\dots,c_m)$ tends to $\infty$ for $y_1\to0$. For $y_1\to\infty$ it tends to its limit from below, by (5.3) for this shorter list and $b<1$. So take a fixed $y_1=y^\circ$ where it is attained. The loss of the first bin is $-2c_1s^{-b}+O(1/s)$.

**(c) The end.** Suppose $\kappa_c=\kappa_{c'}$ on a set with an accumulation point in $(0,\infty)$. Then on $(0,\infty)$, and $M_c-M_{c'}$ is constant. By (5.3) and $b<1$, $c_1=c_1'$. By (5.1) $\kappa$ is, for fixed $s$ and $c_1$, a strictly monotone function of $y_1\in[0,s)$. So $y_1(s)=y_1'(s)=:\sigma(s)$ for all $s$. If one list has length $1$, then $\sigma=0$, and so the other one has length $1$ too, and $c=c'$. Otherwise $E_1(y_1)$ is the same for both, so
$$\kappa_{(c_2,\dots,c_m)}(\sigma(s))=\kappa_{(c_2',\dots)}(\sigma(s))\quad\text{for all }s,$$
as the rest of a stationary chain is the stationary chain of the rest. $\sigma$ is continuous and not constant: otherwise $E_1(y_1)$ would be constant in $s$, but for fixed $y_1$ it is strictly monotone in $s$ by (5.1). So the range of $\sigma$ is an interval, and the claim follows by induction on the length. $\blacksquare$

*Check.* For $b=\frac12$ and the lists $(2,1)$, $(1,2)$, $(1,1,1)$, $(3)$ I solved the equations in 30 digits. Random starts lead to the same place, and (5.3) is seen up to $s=10^5$. E.g. $\kappa(1000)=-5.543,-2.697,-2.619,-8.587$ times $10^{-5}$.

## 6. A pole at an end

> **Lemma 6.** Let $z$ be an end of $D$ with a pole of an order $b\in(0,1)$. With probability $\to1$ there is a common knot $T$ at an observation near $z$ such that all best histograms have the same knots between $T$ and $z$.

*Proof.* Let $z=0$ be the left end, so $y=x$ is the distance to the pole. $F$ is regularly varying at $0$ with index $1-b$. Let $nF(\varepsilon_n)=1$. Then $nF(\varepsilon_nu)\to u^{1-b}$, uniformly for $u$ in $[0,U]$. $f$ is decreasing and convex near $0$, as it is monotone with a sign of $f''$ and tends to $\infty$.

**The limit problem.** If the places are divided by $\varepsilon_n$ and the loss is multiplied by $n^2\varepsilon_n$, a bin with $c$ observations has the loss $c\,\frac{c-2(nF(\varepsilon_nu')-nF(\varepsilon_nu))}{u'-u}$. The observations in $(0,\varepsilon_nU]$, divided by $\varepsilon_n$, converge in law to a Poisson process $\Pi$ on $(0,U]$ with $u^{1-b}$ expected points in $(0,u]$. For $T\in\Pi$ and one of the two counts at $T$, the *part problem* asks for the best histograms between $T$ and $0$ for the points of $\Pi$ and the density $(1-b)u^{-b}$.

*Claim: almost surely, for all $T$ and both counts, the part problem has at most one solution without empty bins.* Let $P,Q$ be two solutions. Lemma A of [U] and Lemma 2 of [E] hold for the part problem, with the same proofs: given their number, the points are independent with a density. Let $T'$ be the common knot at a point of $\Pi$ that is closest to $0$, $T'=T$ if there is no other. Between $T'$ and $0$ all knots of $P$ and of $Q$ are stationary by Lemma A. By Lemma 2 both have the same marginal loss at $T'$, on the side of $0$. So $\kappa_c(T')=\kappa_{c'}(T')$ for the two lists of contents. By Theorem 2 the set of all $s$ with $\kappa_c(s)=\kappa_{c'}(s)$ for some two different lists of positive integers is countable, and almost surely it contains no point of $\Pi$. So $c=c'$, and by Theorem 2 $P=Q$ between $T'$ and $0$. Between $T'$ and $T$ use [E], Theorem A, from $T'$ on: $f$ falls strictly in this direction. This proves the claim.

**The limit $n\to\infty$.** Suppose that the lemma fails. Then for some $\delta>0$ and infinitely many $n$, with probability at least $\delta$: there are a common knot $T_n$ as in (K), with $\eta=\frac\delta2$ there, and two best histograms $P_n\ne Q_n$ between $T_n$ and $0$. Choose $U$ so large that $T_n\le\varepsilon_nU$. By (S) there are common knots $S_1<S_2$ in two given disjoint intervals near $0$, up to small probability. *There is no empty bin in $[0,S_1]$:* suppose that there is one. $f$ increases towards $0$, so by (F3) the next bin on the right is empty too, and so on up to $S_2$. But there are observations in $[S_1,S_2]$, with probability $\to1$.

By Skorokhod's theorem we may assume that the scaled observations in $(0,U]$ converge almost surely. The event depends only on them: for some observation $T_n$ and one count, the part problem for $f$ and $n$ has two solutions without empty bins that are different and have the same $E$ at $T_n$. Take a point of the probability space where the above holds for infinitely many $n$. On a subsequence the numbers of bins, the contents, and the index of the observation at $T_n$ and its count are constant for $P_n$ and for $Q_n$, and the scaled knots converge. No bin shrinks to a point, since the scaled losses are bounded. The conditions on the counts are closed. So the limits are allowed for $\Pi$, and they are solutions of the part problem: every histogram allowed for $\Pi$ is a limit of allowed ones, whose losses converge. They have no empty bins. By the claim they are equal. So $P_n$ and $Q_n$ have the same contents.

*Same contents give the same knots.* By convexity (5.1) holds, so for a given content $E$ at the far end of a bin is a strictly monotone function of its length. So the first bins are equal. Their common end is an observation or a free knot, so $E$ is the same there on the next side, by Lemma 2 or by continuity. Go on up to the last bin. So $P_n=Q_n$, a contradiction. (Equality of $E$ at $T_n$ is almost sure by [E], Lemma 2.) $\blacksquare$

**The conjecture of [E], section 7,** says more: one added knot lowers the loss. It is not proved here, and not needed. It is really about exact powers: for decreasing $f$ with $0\le\frac{y|f'|}f\le0.99$ that varies with $y$, a random search finds two stationary chains with the same contents in total and the same $E(T+)<0$ for which no single added knot helps. These chains are stationary, but I did not check that they can both be best for one sample. So an argument that uses only stationarity and one added knot does not cover all poles at once. In the proof above only the limit is an exact power.

## 7. Proof of Theorem 1

If $Z$ has no point inside $D$, take one common knot at an observation, from (S), and go from it to both ends. Otherwise choose for each $z\in Z$ inside $D$ a small $W_z$ as in Lemmas 4 and 5, all disjoint. With probability $\to1$ the following holds.

* *Near each $z$ inside $D$:* one function on $[T_1,T_2]$ by Lemmas 3 and 4.
* *Between two neighbours $z<z'$ in $Z$, or up to an end:* $f$ is strictly monotone between $T_2(z)$ and $T_1(z')$. These are common knots at observations. By [E], Theorem A, used from the one where $f$ is greater, all best histograms have the same knots between them.
* *An end of $D$ where $f\to0$, finite or infinite:* [E], Theorem A.
* *A finite end with a finite positive limit, or with a mild pole:* this is a high side. (3.1) and (3.2) hold as in Lemma 4, so $E>0$ in all bins between $T$ and the end. March up to the end. $f$ is strictly monotone there, so the bins are equal.
* *An end with a pole of order $b\in(0,1)$:* Lemma 6, and [E], Theorem A, between its $T$ and the next common knot at a fixed place.

So all best histograms are the same function $H$. If two of them have different lists, there is a place $t$ as in section 4 in a bin $[l,r]$ of one of them. This bin has no common knot inside. So it lies in some $[T_1(z),T_2(z)]$ with $l<z<r$, or $f$ is strictly monotone on it. (4.1) excludes the second, and Lemma 5 the first. $\blacksquare$

## 8. A pole inside

Let $f$ increase to $\infty$ towards $z$ on the left, and decrease from $\infty$ on the right. Nothing is asked of the orders. Let $T_1<z<T_2$ be the common knots at observations that are nearest to $z$, and let $f$ be continuous and strictly monotone on $[T_1,z)$ and on $(z,T_2]$.

> **Proposition 7.** For every $n$, almost surely: if there are such $T_1,T_2$ and one best histogram has $E(T_1+)>0$ or $E(T_2-)>0$, then all best histograms are the same function on $[T_1,T_2]$. The same holds in the Poisson limit problem.

*Proof.* Let $E(T_1+)>0$. By [E], Lemma 2, this number is the same for all best histograms. By Lemma A and the choice of $T_1,T_2$ no best histogram has a force at a knot $\ne z$ in $(T_1,T_2)$. So $E(k-)=E(k+)$ there.

*A knot at $z$.* Let the heights next to it be $H_l,H_r$. If it moves by $\delta$ to the right, the loss changes by $-2(H_l-H_r)\int_z^{z+\delta}f+O(\delta)$, and $\frac1\delta\int_z^{z+\delta}f\to\infty$. The same holds to the left. So $H_l=H_r$, and the knot can be dropped without a change of the function.

*Marching.* Let $P,Q$ be best without a knot at $z$. March from $T_1$ to the right. In an occupied bin to the left of $z$ $E$ increases, and it is continuous at the knots, so it stays positive. So the march passes $z$ by (F4), which needs no continuity inside the bins. Let $k>z$ be a common knot that is reached. $E(k+)$ is the same for both. If the bin to the right of $k$ is occupied, then $f(k)\ge\bar f$ and $E(k+)\ge H^2>0$. So this bin is occupied for both, and the march goes on, or it is empty for both. Then by (F3) both are empty up to $T_2$. $\blacksquare$

**So a tie needs $E(T_1+)\le0$ and $E(T_2-)\le0$ for all best histograms.** With $E(T_1+)>0$ the bin that contains the pole does no harm, and nothing has to be known about it.

**What fails in the remaining case**, for $f=|x|^{-b}$. Conditioning on the bin $[-u,v]$ that contains the pole does not decide it. For given $u,v$ the two sides are separate problems like the one in section 5, but two best histograms may have different $u,v$, and then nothing is compared. As in section 6 a tie with positive probability means that for two different lists the least losses $M_c(T_1,T_2)$ and $M_{c'}(T_1,T_2)$ agree on an open set. (By Sard's theorem the points where a stationary chain is degenerate have measure $0$.) To exclude this, section 5 goes along $s\to\infty$. This needs that the stationary chain of a list is unique and stays regular. With two sides both are false. Scaling moves the knots on the two sides in opposite directions, so the comparison in (a) is lost. And a knot can run into the pole and disappear there, together with a second stationary place. So $M_c$ is not analytic on the whole range, and an identity on a small open set cannot simply be carried to infinity. Also (K) is not proved for a pole with two sides ([T], section 7).

*Numbers* (not a proof, $b=0.5$ and $0.7$, $1009$ random pairs $T_1,T_2$ with $2$ to $4$ observations between them, whose places were ignored). The best list had $E<0$ at both ends in $620$ cases, so the remaining case is not rare. $205$ times a list had several local minima. No two different lists agreed in loss and in both values of $E$ up to a relative error of $3\cdot10^{-4}$. So I expect uniqueness, and no identity was seen.

## 9. What is open

* **A pole $|x-z|^{-b}$ inside $D$**: the case $E(T_1+)\le0$, $E(T_2-)\le0$, and (K). The same holds for a pole at an end of the support if bins may go beyond it.
* **Poles of order $1$**, for example $\frac1{y\log^2y}$. (K) is not known, and there is no limit problem with one scale.
* **Poles of order $0$ that are not mild**, for example $\log^2\frac1y$. I expect uniqueness, since $E>0$ needs only $H>2(\bar f-f(x))$, which is small against $f(x)$. The bound for all heights is not written out.
* **Intervals with $f=0$ inside the support** are not covered by the setting.
* **No rate.** Lemma 6 uses compactness. $\mathbb E(m^+-m^-)\to0$ is not proved here.
* **Fixed $n$.** Only Proposition 7. (S) and (K) are for large $n$.

*Weakest point.* (K), through [T], sections 3 to 5. Two referees have read that proof, and it is not in Lean.
