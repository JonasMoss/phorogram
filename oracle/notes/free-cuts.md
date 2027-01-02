# Free cuts: when the number of bins is ambiguous

*By an AI agent. [Refereed](../reviews/free-cuts-referee.md) by a second agent: correct after repairs. The repairs are made here, and the referee has not reread them. Proposition 1 now has a simpler proof that needs no condition on $f$. It was found while writing the Lean proof. In Lean ([list](../COUNT-LEAN.md), last section): Proposition 1, its corollary and the existence of minimizers, Proposition 7 with an explicit bound for the mean, Theorem 7', the free cuts of the Beta densities, a part of Theorem 3, and Theorem 2 for small linear tilts. Theorem 8 has a new self-contained proof, by a [third agent](../reviews/free-cuts-theorem8.md), which was read once more and found correct. The case $a,b>1$ of Proposition 6(c) was [checked](../reviews/free-cuts-prop6c.md) by another agent: correct. Statements marked "expected" or "conjecture" are not proved.*

Continues [count-gap.md](count-gap.md) = [CG], and contains its Proposition 3 as a special case. $m^-\le m^+$ are the least and the greatest number of occupied bins of minimizers of $\int(H-f)^2$. This note explains where the difference comes from when $f$ is not constant on any interval, solves the case of densities close to uniform, and works out the Beta family.

## 1. Results

**Conventions.** $f$ is a density on $[0,1]$, $F$ its distribution function, and bins partition $[0,1]$. A knot at an observation may use the left or the right count. The loss is $\int H^2-2\int Hf$, so $f\notin L^2$ is allowed. Minimizers always exist on $[0,1]$ (section 2). $X_{(1)}<\dots<X_{(n)}$ are the ordered observations.

**Meetings.** Let $[l,r)$ be a bin with $c$ observations and height $H=\frac c{n(r-l)}$, and let $0<j<c$. If exactly $j$ of the $c$ observations lie to the left of
$$z=l+\tfrac jc(r-l),$$
then $z$ is a *meeting*. (If $z$ is an observation, it may be counted on either side.) It is *balanced* if $f$ has the same mean on $[l,z)$ and $[z,r)$.

> **Proposition 1.** A cut inside a bin leaves the histogram unchanged and gives two occupied parts exactly if it is made at a meeting. For every density $f$, almost surely every meeting of every minimizer is balanced.

> **Corollary.** If $f$ is strictly monotone on $(0,1)$, then almost surely no minimizer has a free cut, and no two adjacent occupied bins of a minimizer have the same height. So $m^+\ne m^-$ is possible only if two different histograms are optimal.

**Near the uniform density.** Let $U_{(1)}<\dots<U_{(n)}$ be an ordered uniform sample and
$$
A=\bigl\{0<i<n:\ U_{(i)}<\tfrac in<U_{(i+1)}\bigr\}.
$$
For a sample $X_i=F^{-1}(U_i)$ from $f$ these are the $i$ for which exactly $i$ observations lie below the $\frac in$ quantile of $f$. So the law of $A$ is the same for all $f$. For $\psi\in H^1_0(0,1)$ and $S\subset\{1,\dots,n-1\}$ let $I_S\psi$ be the polygon through $(0,0)$, $(\frac in,\psi(\frac in))$ for $i\in S$, and $(1,0)$.

> **Theorem 2.** Fix $n$. Let $f_\kappa$, $\kappa>0$, be densities on $[0,1]$, and let $X_i=F_\kappa^{-1}(U_i)$.
>
> 1. If $f_\kappa\to1$ in $L^2$ as $\kappa\to0$, then almost surely $m^+=1+|A|$ for all small $\kappa$.
> 2. If $f_\kappa=1+\kappa(\psi'+r_\kappa)$ with $\psi\in H^1_0$ and $r_\kappa\to0$ in $L^2$, then almost surely $m^-\ge1+|V|$ for all small $\kappa$. Here $V\subset A$ is the set of $i$ at which $I_A\psi$ has a corner.
>
> "Small" depends on the sample. So for fixed $n$ the probability of both statements tends to $1$.

So a cut can be redundant only if its point $(\frac in,\psi(\frac in))$ lies on the chord between its neighbours. If no three of the points $(\frac in,\psi(\frac in))$, $0\le i\le n$, are on a line, then $m^-=m^+=1+|A|$ with probability tending to $1$.

| Case | Points on a chord |
|---|---|
| Uniform, $\psi=0$ | All |
| $f$ constant on an interval | All inside it with both neighbours inside |
| $f$ symmetric about $\frac12$ | The centre, if its neighbours are mirror images, and perhaps others |
| $f$ strictly monotone, $\psi$ strictly convex or concave | None |

**The uniform density is singular.** It has $m^-=1$ and $m^+=1+|A|$, of order $\sqrt n$. Any small tilt without such coincidences has $m^-=m^+=1+|A|$. In this sense $m^+$ is the stable count. (For fixed $n$, with probability tending to $1$.)

> **Theorem 3 (symmetric densities).** Let $n$ be even, $f_\kappa=1+\kappa\psi'$ with $\psi\in C^2[0,1]$, $\psi(0)=\psi(1)=0$ and $\psi(1-x)=-\psi(x)$. Then
> $$
> \liminf_{\kappa\to0}\Pr(m^+\ne m^-)\ \ge\ P_n:=\frac1{u_n}\sum_{k_1+\dots+k_r=n/2}\ \prod_{i=1}^rb_{k_i}^2,\qquad b_k=e^{-k}\frac{k^{k-1}}{k!},\quad u_n=e^{-n}\frac{n^n}{n!} .
> $$
> The sum is over all compositions of $\frac n2$. As $n\to\infty$, $P_n\sim\dfrac8{\sqrt{2\pi}(1-\rho)^2}\,n^{-5/2}\approx4.58\,n^{-5/2}$ with $\rho=\sum b_k^2\approx0.1654$.

$P_n$ is the probability that $A$ is symmetric and contains $\frac n2$, that is, that the whole pattern of bin contents is a palindrome with an edge in the middle. $P_2=\frac12$, $P_4=\frac3{16}$, $P_8\approx0.0399$. Equality in the limit is expected for most $\psi$. For $\sin2\pi x$ and a cubic it holds numerically for $n=4,6,8$ (section 6).

**How large can the gap be?** (Section 7.) Let $f$ be constant on no interval.

| Density | Gap |
|---|---|
| $f$ may change with $n$ | As for the uniform density: exactly the same law of $(m^-,m^+)$ for $1+\kappa\cos(2\pi nx)$, $0<\kappa<\frac12$ |
| One continuous $f$ with $r$ turning points | At most $r$ free cuts, for every $n$. For generic $f$ also $m^+-m^-\le r$ |
| One continuous $f$, no other condition | $(m^+-m^-)/\sqrt n\to\infty$ along a sequence of $n$ is possible |

**The Beta family** is in section 5. In short: monotone Beta densities have no free cuts, and the others have at most one, for every $n$. If $a,b>1$, or if $a,b<1$ and $\min f>\frac12$, there is one crossing point $x^*(a,b)\in(0,1)$, and the simplest kind of tie can occur only if it is rational with a denominator that divides $n$. Symmetric densities have $x^*=\frac12$.

## 2. Proof of Proposition 1

*First claim.* A cut at $t$ with $j$ observations on the left gives the left part the height $\frac j{n(t-l)}$. This is $H$ exactly if $t=z$. Then the right part has height $H$ too.

*Balance.* Let $z$ be a meeting in a bin $[l,r)$ of a minimizer, $h=r-l$, and let $\bar f$ be the mean of $f$ on the bin. For $t$ near $z$ cut the bin at $t$ with $j$ observations on the left. Put $\rho(t)=\frac jn-(t-l)H=-H(t-z)$ and $\gamma(t)=F(t)-F(l)-(t-l)\bar f$. By the split identity [CG, (2.2)] with $d=\rho-\gamma$ and $g=-\gamma$ the loss changes by
$$
\frac h{(t-l)(r-t)}\,\rho(\rho-2\gamma)=\frac{hH}{(t-l)(r-t)}\,(t-z)\bigl(H(t-z)+2\gamma(t)\bigr). \tag{2.1}
$$
$\gamma$ is continuous. If $z$ is not an observation, the cut is allowed for all $t$ near $z$. If $\gamma(z)\ne0$, (2.1) is negative on one side of $z$, against minimality. So $\gamma(z)=0$, and this is balance.

*If $z$ is an observation* $X_{(i)}$, move this observation to $x'$ near $z$ and keep the others. Let $V(x')$ be the least loss of the new sample. The minimizer is still allowed, so $V(x')\le V(z)$. Cut its bin at $x'$, with the same $j$ observations on the left. If $\gamma(z)\ne0$, then by (2.1) $V(x')<V(z)$ for all $x'\ne z$ close to $z$ on one side. So $V$ has a local maximum at $z$ that is strict on one side. Two such places with the same strict side cannot be close to each other. So the set of samples where this happens has infinitely many disjoint small translates in direction $i$ (for a fixed size of the neighbourhood and a fixed side). So it is a null set. ($V$ is measurable, as an infimum over partitions with rational knots.) $\square$

*Minimizers exist* for every density on $[0,1]$. An occupied bin with $c$ observations and length $h$ costs $\frac c{nh}(\frac cn-2P(B))$, and $P(B)\to0$ uniformly as $h\to0$. So occupied bins of good partitions have length bounded below, and the claim follows by compactness.

*Corollary.* If $f$ is strictly monotone, its means on two adjacent intervals differ. So there is no meeting. If two adjacent occupied bins have the same height, merge them. $H$ does not change, so the result is a minimizer, and the old knot is a meeting in it. $\square$

## 3. Proof of Theorem 2

**Part 1.** Let $\epsilon=\|f_\kappa-1\|$. The function $1$ is a histogram, so $\|H-f_\kappa\|\le\epsilon$ and $\|H-1\|\le2\epsilon$ for every minimizer. Put $A_H(t)=\int_0^tH$. Then
$$
|A_H(t)-t|\le2\epsilon\quad\text{for all }t. \tag{3.1}
$$
$F_\kappa\to x$ uniformly, so $X_{(i)}\to U_{(i)}$. Almost surely no $U_{(i)}$ equals any $\frac kn$. So for small $\kappa$ and each $0<i<n$ the interval $J_i=[\frac in-2\epsilon,\frac in+2\epsilon]$ contains no observation, and the number of observations to its left is that of the $U$ below $\frac in$. This number is $i$ exactly if $i\in A$.

*At most.* At a knot $t$ with count $i$ we have $A_H(t)=\frac in$. So $t\in J_i$ by (3.1), and $i\in A$ if $0<i<n$. The number of occupied bins is one less than the number of different counts at knots, with $0$ and $n$ among them. So it is at most $1+|A|$.

*At least.* Take a minimizer with $m^+$ occupied bins, and $i\in A$. $A_H$ is continuous, so $A_H(t)=\frac in$ for some $t$, and $t\in J_i$. The count at $t$ is $i$. If $t$ is a knot, $i$ is a count at a knot. If $t$ is inside an empty bin, $A_H=\frac in$ on this bin, and its ends are knots with count $i$. If $t$ is inside an occupied bin $[l,r)$ with $c$ observations, then $A_H(t)=\frac in$ says that $t=l+\frac jc(r-l)$, where $j$ is $i$ minus the count at $l$. So $t$ is a meeting, and a cut there is free and gives one more occupied bin. This contradicts the choice of the minimizer. So all $i\in A$ are counts at knots. $\square$

**Part 2.** Fix the sample and let $S\subset A$ be the set of counts $0<i<n$ at knots of a minimizer. Put $y=A_H-x$. It vanishes at $0$ and $1$, $y'=H-1$, and the loss of $H$ minus that of the function $1$ is
$$
D=\int y'^2-2\int y'(f_\kappa-1).
$$
Write $y=\kappa\eta$. By part 1 $\|\eta'\|\le2\|\psi'+r_\kappa\|$, which is bounded. Take any sequence $\kappa\to0$ along which $S$ is constant and $\eta$ converges weakly in $H^1_0$ to some $\eta_0$. Knots with count $i$ tend to $\frac in$ by (3.1). So $\eta_0$ is affine off the points $\frac in$, $i\in S$. By weak lower semicontinuity
$$
\liminf\frac D{\kappa^2}\ge\int\eta_0'^2-2\int\eta_0'\psi'=\|\eta_0'-\psi'\|^2-\|\psi'\|^2\ge-\|(I_S\psi)'\|^2 .
$$
The last step holds because $(I_S\psi)'$ is the orthogonal projection of $\psi'$ on the step functions with jumps at $\frac in$, $i\in S$.

*Competitor.* Take one knot for each $i\in A$, at $t_i=\frac in-\kappa\psi(\frac in)$ with count $i$. This is allowed for small $\kappa$. Its $\eta$ is the polygon through $(t_i,\psi(\frac in))$, and $\eta'\to(I_A\psi)'$ in $L^2$. So $D/\kappa^2\to-\|(I_A\psi)'\|^2$.

Together $\|(I_S\psi)'\|\ge\|(I_A\psi)'\|$. As $S\subset A$, $I_S\psi=I_S(I_A\psi)$, a projection of $I_A\psi$. So $I_S\psi=I_A\psi$, and all corners of $I_A\psi$ are in $S$. There are finitely many sets $S$, so $V\subset S$ for every minimizer and all small $\kappa$. $\square$

*Remark (what decides at the next order).* If $i\in A\setminus S$, the level $\frac in$ is reached inside an occupied bin, and this gives a meeting. By Proposition 1 it is exactly balanced. So a point on a chord only makes a free cut possible. Whether the balance holds is decided at a higher order. For analytic $\psi$ it holds for all small $\kappa$ or for none (section 6).

## 4. Proof of Theorem 3

**The law of $A$.** Let $A=\{s_1<\dots<s_{r-1}\}$ and let $k_1,\dots,k_r$ be the differences of $0,s_1,\dots,s_{r-1},n$. Then
$$
\Pr(A=\{s_1,\dots,s_{r-1}\})=\frac1{u_n}\prod_{i=1}^rb_{k_i} . \tag{4.1}
$$
*Proof.* The numbers $N_i$ of $U$ in $[\frac{i-1}n,\frac in)$ are multinomial, that is, independent Poisson(1) variables given that their sum is $n$, an event of probability $u_n$. So $i\in A$ exactly if the walk $\sum(N_i-1)$ is at $0$ at time $i$. The excursions are independent, and the first return to $0$ is at time $k$ with probability $b_k$. To see this, let $c_k$ be the first return probability. Then $1-1/\sum_{k\ge0}u_kx^k=\sum c_kx^k$, and with the tree function $T(x)=\sum\frac{k^{k-1}}{k!}x^k$ we have $\sum\frac{k^k}{k!}x^k=\frac1{1-T(x)}$. So $\sum c_kx^k=T(x/e)$ and $c_k=b_k$. $\square$

So the probability that $A=n-A$ and $\frac n2\in A$ is $P_n$.

**A tie on this event.** Let $A$ be such a set and $\kappa$ small. Take a minimizer with $m^+=1+|A|$ bins.

*No empty bins.* For small $\kappa$ $f_\kappa$ is uniformly close to $1$. Heights of occupied bins are close to $1$ too, since occupied bins have length at least $\frac1{2n}$ by (3.1) and $\|H-1\|\to0$. At an end $t$ of an empty bin with an occupied neighbour the knot is not an observation, by part 1. (For count $0$ and $n$: $t$ is within $2\epsilon$ of $0$ or $1$, where there is no observation.) So its force is $0$. But the energy $H^2-2H\bar f+2Hf(t)$ of the occupied bin is close to $1$ and that of the empty bin is $0$ [CG, (2.1)].

*Uniqueness.* So the minimizer has exactly the knots $(t_i,i)$, $i\in A$. With $e_i=\frac in-t_i=O(\kappa)$ its loss is, up to a constant, $D(t)=\sum\frac{(\Delta e)^2-2\kappa\Delta e\,\Delta\psi}{h}$ over the bins, where $\Delta$ is the increment over a bin of length $h$. On $|e|\le C\kappa$ the second derivative of $D$ is that of $\sum(\Delta e)^2n/k_i$ up to $O(\kappa)$, since $\psi\in C^2$. This matrix is positive definite. So $D$ is strictly convex there and has one minimum.

*Symmetry.* The reflection $x\mapsto1-x$, $i\mapsto n-i$ maps partitions with counts $A$ to such partitions and keeps the loss, as $f_\kappa$ is symmetric. Both are allowed by the sample for small $\kappa$, by the definition of $A$. So the minimizer is symmetric, and its knot with count $\frac n2$ is at $\frac12$. The two bins next to it are mirror images. So they have the same height and can be merged for free. So $m^-<m^+$. $\square$

**The size of $P_n$.** Let $v_m=\sum\prod b_{k_i}^2$ over the compositions of $m$. $b_k^2\sim\frac1{2\pi}k^{-3}$ and $\rho=\sum b_k^2<1$. Let $a_k=b_k^2$ with convolution powers $a^{*r}$. One of $r$ parts of $m$ is at least $\frac mr$, so $a_m^{*r}\le Cr^4\rho^{r-1}a_m$. For fixed $r$ $a_m^{*r}/a_m\to r\rho^{r-1}$, since all parts but one stay bounded. By dominated convergence $v_m/a_m\to\sum_rr\rho^{r-1}=(1-\rho)^{-2}$. With $m=\frac n2$ and $u_n\sim(2\pi n)^{-1/2}$ this gives the claim. $\square$

## 5. The Beta family

$f=f_{a,b}$ is the density of Beta$(a,b)$, $f'/f=\frac{a-1}x-\frac{b-1}{1-x}$.

**Monotone: $a\le1\le b$ or $b\le1\le a$, not both $1$.** $f$ is strictly monotone. By the corollary of Proposition 1 there is no free cut, for any $n$.

**All others, $(a,b)\ne(1,1)$.** $f$ has one turning point. By Theorem 7' below there is at most one free cut, for any $n$.

**One occupied bin.** Let all $n$ observations be in one bin $[l,r)$, with empty bins outside it. The loss is $\frac{1-2P[l,r]}{r-l}$. Its best choice does not depend on $n$.

> **Lemma 4.** (a) Let $a,b>1$. There is exactly one $M>0$ with $\int(2f-M)_+=1$. The best interval is $[l,r]=\{f\ge\frac M2\}$, and it is the only one. In particular $l>0$ and $r<1$.
> (b) Let $a,b<1$ and $\min f>\frac12$. Then the best interval is $[0,1]$, and it is the only one.
> (c) In both cases $F$ meets its chord over $[l,r]$ at exactly one interior point, at a relative position $x^*(a,b)\in(0,1)$. It is an analytic function of $(a,b)$ in each of the two regions, and $x^*(a,a)=\frac12$.

*Proof.* The best interval maximizes $(2P-1)/(r-l)$. If the maximum is $M$, then $\int_l^r(2f-M)\le1$ for all intervals, with equality for the best ones. For (a) $\int(2f-M)_+$ falls strictly and continuously from $2$ at $M=0$ to $0$. So there is one $M$ with value $1$. $f$ is unimodal, so $\{2f>M\}$ is an interval, and up to its ends it is the only set on which $\int(2f-M)$ is maximal. $f=0$ at $0$ and $1$. For (b) $\int_l^r(2f-1)<\int_0^1(2f-1)=1$ for all other intervals.
(c) $f-\bar f$ has the signs $-,+,-$ on $[l,r]$ in (a), since $f=\frac M2=\bar f-\frac H2$ at the ends, and $+,-,+$ in (b). So $\gamma(t)=F(t)-F(l)-(t-l)\bar f$, which is $0$ at both ends, has exactly one zero inside, and there $\gamma'=f-\bar f\ne0$. In (a) $M$, $l$, $r$ are analytic by the implicit function theorem, as $f'\ne0$ at $l$ and $r$. $\square$

> **Proposition 5.** In the cases of Lemma 4 let the best one-bin partition be optimal for a sample whose observations are all inside $(l,r)$. Almost surely it has a free cut exactly if $x^*=\frac jn$ for some $j$ and exactly $j$ observations lie to the left of $l+x^*(r-l)$.

*Proof.* Proposition 1: a free cut is a balanced meeting, $\gamma(z)=0$ with $z=l+\frac jn(r-l)$. $\square$

So ties of this kind need a rational $x^*$, $x^*=\frac pq$ in lowest terms with $q$ dividing $n$. The converse needs a sample for which the one-bin partition is optimal. Numerically such samples exist for all pairs tried ([report](../reviews/free-cuts-referee.md), finding 2). Near $(1,1)$ this is Proposition 6(c).

**Near $(1,1)$.** Let $a=1+\kappa\alpha$, $b=1+\kappa\beta$. Then $f=1+\kappa(\psi'+r_\kappa)$, $r_\kappa\to0$ in $L^2$, with
$$
\psi(x)=\alpha\,x\log x-\beta\,(1-x)\log(1-x).
$$
($\frac{\partial}{\partial a}\log B=\frac{\partial}{\partial b}\log B=-1$ at $(1,1)$.) So Theorem 2 applies.

> **Proposition 6.** Fix $n$ and let $\kappa\to0$.
> (a) $\Pr(m^+=1+|A|)\to1$ for every direction $(\alpha,\beta)\ne0$, and also if $(a,b)\to(1,1)$ in any other way.
> (b) $\Pr(m^-=m^+)\to1$ for all directions but finitely many ratios $\alpha/\beta>0$.
> (c) Let $0<j<n$, and let $(a,b)\to(1,1)$ with $a,b<1$, or with $a,b>1$, and $x^*(a,b)=\frac jn$. Then $\liminf\Pr(m^+\ne m^-)\ge\dfrac{b_jb_{n-j}}{u_n}$.

*Proof.* (a) $f_{a,b}\to1$ in $L^2$.
(b) $x\log x$ is strictly convex, $(1-x)\log(1-x)$ too. Three points of the graph of $\psi$ at $i<j<k$ are on a line exactly if $\alpha c_1=\beta c_2$, where $c_1,c_2>0$ are the distances of the two convex functions from their chords at $j$. So each triple excludes one positive ratio, and if $\alpha\beta\le0$ none is excluded.
(c) Let $A=\{j\}$, which has probability $b_jb_{n-j}/u_n$ by (4.1). By part 1 of Theorem 2 a minimizer with $m^+=2$ exists, and all counts at knots are $0,j,n$. $\min f\to1$ as $(a,b)\to(1,1)$ in this region, since the least value of $f$ is at the interior point $\frac{1-a}{2-a-b}$ and $f\ge\frac1{B(a,b)}\to1$. *No empty bins:* the energy of an occupied bin at its end $t$ is $H(H-2\bar f+2f(t))$. $H\to1$ and $\bar f\to1$ for all occupied bins, and $f(t)\ge1-o(1)$. So it is not $0$, and the argument of section 4 applies. So the minimizer is $\{0,t,1\}$ with count $j$ at $t$. By (2.1) with $H=\bar f=1$ and $z=\frac jn$ its loss minus that of $\{0,1\}$ has the sign of
$$
(t-z)^2\Bigl(1+\frac{2\gamma(t)}{t-z}\Bigr),\qquad\frac{\gamma(t)}{t-z}=\frac{\gamma(t)-\gamma(z)}{t-z}\ge\min f-1>-\tfrac12 .
$$
So it is at least $0$, and $\{0,1\}$ is a minimizer. So $m^-=1$. The proof for $a,b>1$, where empty strips at the ends must be handled, is in section 2 of the [report](../reviews/free-cuts-referee.md). $\square$

*More, from the [second check](../reviews/free-cuts-prop6c.md). Nobody has checked this.* There is a converse: if $A=\{j\}$ and $\kappa$ is small, then $m^+=2$, and $m^-=1$ if and only if $x^*(a,b)=\frac jn$. For $a,b>1$ and $x^*(a,b)=\frac jn$ the optimal histogram is then unique. And in the region $a,b>1$ near $(1,1)$ the condition $x^*(a,b)=x_0$ is one curve.

For fixed $x=\frac jn$ the curve $x^*=x$ leaves $(1,1)$ in the direction
$$
\frac\alpha\beta=\frac{(1-x)\log(1-x)}{x\log x},
$$
which increases from $0$ to $\infty$, and is $1$ for $x=\frac12$ and $0.6226$ for $x=\frac14$. ($F_{a,b}(x)-x$ is analytic near $(1,1)$ with gradient $(x\log x,-(1-x)\log(1-x))\ne0$. For $a,b>1$ see the report.)

**Almost every Beta density (expected).** Longer patterns of bins without a knot at an observation give more equations in $(a,b)$, but only countably many, and patterns with a knot at an observation should have a balanced meeting with probability zero. So $m^+=m^-$ almost surely, for all $n$, is expected for almost every $(a,b)$. This is not proved. It would also need that two different histograms do not tie.

**Large $n$.** For fixed $(a,b)\ne(1,1)$ with $a,b\ge1$ Theorem 1 of [normal-limit.md](normal-limit.md) gives $N(0,v)$ as the limit of $(m^\pm-\mathbb Em^\pm)/\sqrt n$, with the same $v$ for all $(a,b)$, and $\|m^+-m^-\|_2=o(\sqrt n)$ by [CG].

## 6. Simulations

Programs: [tilt.cpp](../sim/ties/tilt.cpp) and [beta.cpp](../sim/ties/beta.cpp). The first restricts knots to observations and to a set of places near $\frac in-\kappa\psi(\frac in)$. The second polishes the knots after dynamic programming and then looks for balanced meetings. So it finds free cuts only, not ties between different histograms.

**Theorem 2.** $n=8$, 20,000 samples, share with $m^-=m^+=1+|A|$:

| $\kappa$ | $\psi=\frac{x(x-1)}2$ (line) | $\psi=x(x-1)(x-0.309\ldots)$ |
|---:|---:|---:|
| 0.2 | 0.773 | 0.808 |
| 0.05 | 0.934 | 0.949 |
| 0.0125 | 0.982 | 0.987 |
| 0.003 | 0.996 | 0.996 |

**Theorem 3.** Share of samples with $m^+\ne m^-$. 20,000 samples for the first two rows, 10,000 for the Beta rows. The standard errors are at most $0.005$.

| Density | $n=2$ | $n=4$ | $n=6$ | $n=8$ |
|---|---:|---:|---:|---:|
| $P_n$ | 0.5000 | 0.1875 | 0.0810 | 0.0399 |
| $\psi=x(x-1)(x-\frac12)$, $\kappa=0.01$ | 0.499 | 0.188 | not usable | not usable |
| $\psi=\frac{\sin2\pi x}{2\pi}$ and the cubic, exact patterns, $\kappa=0.01$ | | 0.1875 | 0.0810 | 0.0399 |
| Beta$(0.98,0.98)$ | 0.503 | 0.185 | 0.076 | 0.045 |
| Beta$(0.8,0.8)$ | 0.500 | 0.142 | 0.046 | 0.018 |
| Beta$(2,2)$ | 0.449 | 0.099 | 0.023 | 0.006 |
| Beta$(5,5)$ | 0.399 | 0.076 | 0.018 | 0.005 |

*Samples cannot test equality for $n\ge6$.* The centre is on a chord as soon as its two neighbours in $A$ are mirror images, also if the rest of $A$ is not symmetric. Then the two losses differ only at order $\kappa^6$, which is below double precision. (An earlier version gave $0.040$ for the sine at $n=8$. That was an accident of the grid.)

*Exact patterns.* Let $\psi$ be analytic. For a set $A$ let $\lambda_A(\kappa)$ be the least loss with the counts $A$ at places near $\frac in$. It is analytic near $0$. So for small $\kappa$ there is a tie on $A$ exactly if $\lambda_{A\setminus\{i\}}\equiv\lambda_A$ for some $i$. So the limit of $\Pr(m^+\ne m^-)$ exists, and it is the sum of (4.1) over these $A$. The referee computed all differences with 50 digits at $\kappa=0.01$. They vanish exactly for the palindromes that contain $\frac n2$, for the sine and for the cubic. This is numerical evidence for equality, not a proof.

*Beta$(a,a)$ with $a\uparrow1$.* Theorem 3 holds there too, although $\psi\notin C^2[0,1]$: $f\ge1-o(1)$ excludes empty bins, and $(F-x)/\kappa$ converges in $C^2$ on compact subsets of $(0,1)$. For $a\downarrow1$ and even $n$ see the [second check](../reviews/free-cuts-prop6c.md), Proposition D (not checked by others).

**Beta densities that are not symmetric.** 10,000 samples each. The parameters $b$ in the first five rows were found by solving $x^*(a,b)=\frac14$.

| Density | $x^*$ | $n=4$ | $n=8$ |
|---|---|---:|---:|
| Lower bound in Proposition 6(c) | $\frac14$ | 0.1406 | 0.0260 |
| Beta$(0.99,0.9840)$ | $\frac14$ | 0.131 | 0.025 |
| Beta$(0.95,0.9207)$ | $\frac14$ | 0.114 | 0.016 |
| Beta$(0.8,0.6970)$ | $\frac14$ | 0.064 | 0.0033 |
| Beta$(1.3,1.6335)$ | $\frac14$ | 0.055 | 0.0022 |
| Beta$(2,5.9104)$ | $\frac14$ | 0.019 | 0.0003 |
| Beta$(2,5)$, Beta$(0.7,0.9)$ | generic | 0 | 0 |
| Beta$(2,1)$ | none, monotone | 0 | 0 |

*The empty strips matter.* Beta$(1.05,1.0814)$ has $x^*=\frac14$ and gave $0.114$ at $n=4$. Beta$(1.05,1.0813)$ has $F(\frac14)=\frac14$, which ignores the strips, and gave $0$.

## 7. How sharp is $o(\sqrt n)$?

For a fixed density as in [CG, Theorem 1] that is constant on no interval, $\|m^+-m^-\|_2=o(\sqrt n)$. This cannot be uniform in $f$.

> **Proposition 7.** Let $0<\kappa<\frac12$ and $f_n(x)=1+\kappa\cos(2\pi nx)$ on $[0,1]$. Then for every sample of size $n$ in which no observation is a multiple of $\frac1n$, the only optimal histogram is $H=1$. So $m^-=1$ and
> $$m^+=1+\#\{0<i<n:\text{ exactly }i\text{ observations are below }\tfrac in\}.$$
> The pair $(m^-,m^+)$ has the same law as for the uniform density, and $(m^+-m^-)/\sqrt n\Rightarrow R$, standard Rayleigh.

*Proof.* Let $G(x)=F_n(x)-x=\frac\kappa{2\pi n}\sin(2\pi nx)$, where $F_n$ is the distribution function of $f_n$. $G$ has period $\frac1n$ and $|G'|\le\kappa$. For a bin $[t,t')$ with counts $i\le i'$ at its ends and length $h$ let $\Delta e=\frac{i'-i}n-h$. Then $H-1=\Delta e/h$ on it. By periodicity
$$
|G(t')-G(t)|=\bigl|G\bigl(t'-\tfrac{i'-i}n\bigr)-G(t)\bigr|\le\kappa\,\bigl|h-\tfrac{i'-i}n\bigr|=\kappa|\Delta e| .
$$
(Extend $G$ periodically.) So the loss of $H$ minus that of the function $1$ is
$$
\sum\frac{(\Delta e)^2-2\Delta e\,\Delta G}h\ge(1-2\kappa)\sum\frac{(\Delta e)^2}h=(1-2\kappa)\int(H-1)^2 .
$$
So $H=1$ is the only optimal histogram. The knots that it allows are the points $\frac in$ with count $i$. $F_n(\frac in)=\frac in$, so the numbers of observations in the cells $[\frac{i-1}n,\frac in)$ have the same law as for the uniform density. The limit is that of the uniform density. $\square$

The same proof works for $1+g$, where $g$ has period $\frac1n$, mean zero and $|g|\le\kappa<\frac12$. Each $f_n$ is tame and constant on no interval. The density moves with $n$, so this does not contradict [CG].

**One fixed $f$ with turning points.**

> **Theorem 7'.** Let $f$ be continuous on $(0,1)$ and strictly monotone between $r$ turning points. Then almost surely every minimizer has at most $r$ free cuts, for every $n$.

*Proof.* In each bin $f$ takes its mean value at some place. By balance the means are equal on both sides of a free cut. So $f$ has equal values at the two places next to it, and there is a turning point between them. These intervals are disjoint for different free cuts. $\square$

*Two different histograms can still tie.* For generic $f$ they do not. By [cantor-lean.md](cantor-lean.md#5-generic-uniqueness), Lemma 2, for $f_\theta=f+\sum\theta_i\varphi_i$ and almost every $\theta$ the optimal histogram is almost surely unique for all $n$. Choose the $\varphi_i$ so that $f_\theta$ has as many turning points as $f$. Then $m^+-m^-\le r$ for all $n$.

**One fixed $f$ without such a condition.**

> **Theorem 8.** Let $0<\eta\le\frac12$. There are a density $f\in C^\infty[0,1]$ with $|f-1|\le\eta$ that is constant on no interval, and $n_1<n_2<\cdots$, such that $\Pr\bigl(m^+-m^-\ge k\sqrt{n_k}\bigr)\to1$ for samples of size $n_k$.

This is `smoothLargeGap` in Lean, with a shorter proof: [smooth-gap-lean.md](smooth-gap-lean.md). There also $f=1$ on a set of measure at least $1-\eta$.

So smoothness is not enough for $o(\sqrt n)$ in [CG]. Analytic is enough, since analytic densities on $[0,1]$ are tame. What this $f$ lacks is a finite number of convex or concave pieces. *Idea.* Start with $f=1$. Choose $n_1$, then cut small gaps into $[0,1]$ and change $f$ there without changing the mass of any gap. The loss depends on $F$ at the knots only. There are only finitely many places where knots and free cuts for $n_1$ can be, for almost every sample. If the gaps are small and avoid these places with high probability, the count for $n_1$ is not disturbed. Then choose $n_2$, and so on. In the limit $f=1$ on a fat Cantor set, and $F(x)=x$ there. To count free cuts, take the best histogram without knots in the middle halves of the flat intervals. It depends on the data there only through their number, so its free cuts there can be counted with binomial probabilities. The proof is in section 3 of the [report](../reviews/free-cuts-theorem8.md). The first proof, for continuous $f$, is in section 3 of the [first report](../reviews/free-cuts-referee.md). It is correct after the repairs listed in the second one.

A second construction, proved in Lean, is in [notched-density.md](notched-density.md). That density is zero on some intervals.

## 8. The critical window (conjecture)

How small must the tilt be? Compare the cost $\kappa^2$ of ignoring the slope with the noise $\frac1n$. This gives $\kappa=\lambda/\sqrt n$. Let $\mathcal B$ be a Brownian bridge. Among the closed sets $K\ni0,1$ let $u\in H^1$ be equal to $\mathcal B+\lambda\psi$ on $K$, affine off $K$, and such that $\int(u'-\lambda\psi')^2$ is least.

> **Conjecture.** Let $\psi$ be affine on no interval, and $f=1+\frac\lambda{\sqrt n}\psi'$. Then $u$ is unique, and both $m^\pm/\sqrt n$ converge in law to the occupation density $\lim_{\epsilon\to0}\frac1{2\epsilon}|\{t:|\mathcal B+\lambda\psi-u|<\epsilon\}|$. For $\lambda\to0$ this is the Rayleigh law of the uniform density. For $\lambda\to\infty$ its mean grows like $\lambda^{1/3}$, and its fluctuations become normal with variance $v\approx0.375$.

For a line, $\psi=\frac{x(x-1)}2$, $n=400$, 400 samples, counted by the meetings of the fitted curve with the empirical distribution function (for monotone $f$ all meetings are knots):

| $\lambda$ | 0.1 | 0.3 | 1 | 3 | 5 | 10 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mean of $m/\sqrt n$ | 1.20 | 1.26 | 1.29 | 1.39 | 1.57 | 1.88 | 2.24 |
| Standard deviation | 0.65 | 0.63 | 0.64 | 0.64 | 0.70 | 0.69 | 0.62 |

The standard errors of the means are about $0.03$. The Rayleigh law has mean $1.253$ and standard deviation $0.655$, and $\sqrt v\approx0.61$. The candidate knots are coarse for large $\lambda$. So this table is an illustration only.

## 9. What is open

* Equality in Theorem 3 for a given $\psi$, for example $\sin2\pi x$, and for all $n$.
* Two different histograms can tie with positive probability if $f$ is strictly monotone, for special $f$ and not for generic $f$: [ties.md](ties.md). Open: named densities.
* $\Pr(m^+\ne m^-)\to0$ as $n\to\infty$ for a fixed tame density that is constant on no interval.
* Theorem 8 for a given fat Cantor set with small changes of $f$ in its gaps, and for all large $n$ and not only a sequence.
* The conjecture of section 8.
