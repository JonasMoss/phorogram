# The normal limit of the bin count for piecewise convex or concave densities

Continues [variance-h1.md](variance-h1.md) = [H1] and [variance-general.md](variance-general.md) = [V]. Also used: [variance-clt.md](variance-clt.md) = [D], [compact-h1-counts.md](compact-h1-counts.md) = [H].

> **Headline.** Let $f$ be a bounded density on $[0,1]$. Let $[0,1]$ be a finite union of intervals on each of which $f$ is convex or concave, and let $f$ be constant on no interval. Then
> $$\operatorname{Var}m^\pm\sim v\,n,\qquad\frac{m^\pm-\mathbb Em^\pm}{\sqrt n}\Rightarrow N(0,v).$$
> Jumps between the pieces are allowed.

**Status.** Written proofs, not in Lean. [Refereed](../reviews/variance-all-referee.md) by a second agent, who found all theorems correct and asked for repairs. The repairs are made here and listed in [section 13](#13-changes-after-the-referee-report). The referee has reread them and agrees. The extension from $H^1$ to bounded densities was proposed by the referee, and I checked it.
**The question for all of $H^1[0,1]$ is not decided.** There is no counterexample and no proof.

| | Statement | Status |
|---|---|---|
| **Theorem 1** | The headline | proved, given [V] and [H1] |
| **Theorem 1′** | The same for $f$ piecewise monotone and absolutely continuous, with $\lvert f'\rvert$ almost monotone on each piece | proved, given [V] and [H1] |
| **Lemma F** | Forced knot for slopes in $[1,\Lambda]$ | proved in section 3, proof by the referee, checked by me |
| **Theorem 2** | For every density: the limit theorem holds for the count on sets $K_n$ with $P(K_n)\to P(\mathcal D)$, and every limit law of the full count has the factor $N(0,vP(\mathcal D))$. The full limit theorem holds exactly if the count on the remaining set varies by $o(\sqrt n)$ | proved, given [H1] |
| **Theorem 3** | If $\operatorname{Var}m=O(n)$ for every single $f\in H^1$ with $f'\neq0$ a.e., then the bound is uniform over the almost flat densities in $\mathcal A_e$ (sloping ends, any middle, $\int g'^2\le e\le e_0$), in the range $ne\ge\log^{30}n$ | proved, given [H1] |
| **Lemma 9** | For chains fixed in advance, a difference of mean counts is paid for by a difference of energies | proved |
| Rate of convergence | It can be as slow as a power of $1/\log n$ | heuristic. Proved is only that the present error bound is that slow |
| All $f\in H^1[0,1]$ with $f'\ne0$ a.e. | $\operatorname{Var}m\sim vn$, also $\operatorname{Var}m\le C_fn$ | **open**, simulations suggest that it is true |
| **Theorem 4** | Theorem 1 on $[0,\infty)$ and $\mathbb R$, if $\mathbb E\lvert X\rvert^\delta<\infty$ for some $\delta>0$ | proved in section 14, given Theorem 1 |
| Poles | Unbounded densities | not proved, plan in section 12 |

## 1. Results

$m=m^\pm$, $v$, "first observation" and the Poisson model are as in [H1]. In Theorems 1 and 1′ the bins partition $[0,1]$. All statements hold for fixed $n$ and in the Poisson model, unless one model is named. Changes of $f$ at finitely many points do not matter.

**Theorem 1.** Let $f$ be a bounded density on $[0,1]$. Suppose that $[0,1]$ is a finite union of intervals on each of which $f$ is convex or concave, and that $f$ is constant on no interval. Then
$$
\operatorname{Var}m^\pm\sim v\,n,\qquad\frac{m^\pm-\mathbb Em^\pm}{\sqrt n}\Rightarrow N(0,v).
$$

Nothing else is asked. $f'$ may tend to zero or to infinity at any rate, for example $f'\sim e^{-1/|x|}$ or $f\sim x^a$ with any $a>0$. $f'$ may have infinitely many jumps on a piece. $f$ may have zeros, and jumps between the pieces. All Beta densities that are bounded and not uniform are covered.

**Class $\mathcal K$.** $f$ is a bounded density on $[0,1]$, and $[0,1]$ is a finite union of closed intervals $U$ with disjoint interiors, such that on each $U$, after a change of $f$ at the ends of $U$,

* $f$ is monotone and absolutely continuous, with $f'\ne0$ almost everywhere,
* $|f'|$ is *almost monotone*: there is a number $A$ with $|f'(x)|\le A\,|f'(y)|$ for almost all $x<y$ in $U$, or for almost all $x>y$ in $U$.

**Theorem 1′.** The conclusion of Theorem 1 holds for every $f\in\mathcal K$.

*Theorem 1 follows.* A bounded convex function on an interval has one-sided limits at the ends, and is absolutely continuous after a change there, since $f'$ is monotone and $\int|f'|\le2\operatorname{osc}f$. The set $\{f'=0\}$ is an interval up to a null set. So it is null if $f$ is constant on no interval, and $f$ has at most one turning point on the piece. Cut there. On each part $|f'|$ is monotone, and $A=1$. The concave case is the same. $\square$

*A second example of class $\mathcal K$:* finitely many turning points and $c\le|f'|\le C$, with jumps allowed. $f'$ may be any measurable function with these bounds. It may oscillate on the local scale for a sequence of $n$, as long as it keeps its sign on each $U$.
**That $f$ is monotone on $U$ has to be asked.** $f'=\pm c$ with infinitely many changes of sign has $|f'|$ constant, and is open.

*An equivalent form, used in the proof.* On each $U$ there is a monotone $k:U^\circ\to(0,\infty)$ with $k\le|f'|\le A\,k$ almost everywhere. Indeed, for the direction $x<y$ put $k(y)=A^{-1}\operatorname{ess\,sup}_{x\le y}|f'(x)|$. It is nondecreasing, positive, finite because it is at most $|f'(y')|$ for almost all $y'>y$, and at most $|f'(y)|$ for almost all $y$. At a point $y$ of approximate continuity of $f'$ also $|f'(y)|\le Ak(y)$. The converse is $|f'(x)|\le Ak(x)\le Ak(y)\le A|f'(y)|$. $k$ may be taken right-continuous.

*Not covered:* infinitely many changes of sign of $f'$ on the local scale. Also monotone $f$ with infinitely many alternations of steps and plateaus, if the ratios of the slopes are unbounded. (If all slopes lie between $c$ and $C$ it is covered.)
Theorem 2 of [H1] does not contain Theorem 1 or 1′: condition (R) there asks that $f$ is nearly affine on the local scale. It is not contained in them either.

**The convergence can be very slow.** Let $f'(x)=c\,e^{-1/x}$ near $0$ and $f(0)>0$. The local unit $\ell(x)=(f/(nf'^2))^{1/3}$ equals $x$ at $x=\lambda_0\sim\frac2{\log n}$. Left of this point a sample of size $n$ does not see the slope. This part has probability about $\frac{2f(0)}{\log n}$.

* *Proved:* the error bound for $\operatorname{Var}m/n$ in the proof below contains this probability. So it is not better than $c/\log n$ with a $c>0$ for this $f$. (The covariance term makes it of order $(\log n)^{-1/2}$.) And a flatter $f$, such as $f'=\exp(-e^{1/x})$, makes it still slower. **Theorem 1 has no rate that holds for all its densities by this proof.**
* *Heuristic:* the true rate is of this order too. The part left of $\lambda_0$ should behave like a flat piece, with $2-\frac\pi2$ in place of $v$ [V, Theorem 1]. There this constant belongs to $m^+$ on an exactly flat piece. Here $f'\ne0$ breaks the ties, so it is meant for both $m^\pm$. This gives
$$
\frac{\operatorname{Var}m}n\approx v+\Bigl(2-\frac\pi2-v\Bigr)\frac{2f(0)}{\log n},
$$
  a power of $1/\log n$, if $v\ne2-\frac\pi2\approx0.43$. Simulations give $v$ between $0.35$ and $0.40$. That the two numbers differ is likely and not proved [D, section 10]. The Rayleigh part is not normal, so the distance to the normal law should also fall only like a power of $1/\log n$.
* *Referee's computation:* $n^{-1/2}\sum\sqrt{N}$ over the irregular cells of section 6 for this $f$, with mild constants, is $1.44,\,1.31,\,1.22,\,1.11$ for $n=10^6,10^9,10^{12},10^{14}$. The proof predicts the order $(\log n)^{-1/2}$ for this sum.

So Theorem 1 is an asymptotic statement and says little at practical $n$ for such densities.

**Theorem 2 (every density on $\mathbb R$).** Let $\mathcal D$ be the set of [H1, Theorem 1], and $p=P(\mathcal D)>0$. ($p=1$ if $f\in H^1[0,1]$ and $f'\ne0$ a.e.) There are finite unions of intervals $K_n$, not random, with $\lim P(K_n)=p$, such that with $m(K_n)$ the number of bins with first observation in $K_n$:

1. $\operatorname{Var}m(K_n)\sim v\,p\,n$ and $(m(K_n)-\mathbb Em(K_n))/\sqrt n\Rightarrow N(0,vp)$.
2. For all numbers $b_n$, every limit law of $(m-b_n)/\sqrt n$ along a subsequence, on $[-\infty,\infty]$, is $N(0,vp)*\nu$ with a probability $\nu$ on $[-\infty,\infty]$. So for every $r$
$$
\limsup_n\sup_x\Pr\bigl(|m-x|\le r\sqrt n\bigr)\le\Pr\bigl(|N(0,vp)|\le r\bigr).
$$
3. $(m-b_n)/\sqrt n\Rightarrow N(0,vp)$ for some $b_n$ if and only if $(m(K_n^c)-b_n')/\sqrt n\to0$ in probability for some $b'_n$. And $\operatorname{Var}m\sim vpn$ if and only if $\operatorname{Var}m(K_n^c)=o(n)$.

The sequence $K_n$ depends on $f$ only. It is the same in all three items and for all $b_n$.

**What is lost.** For $f\in H^1[0,1]$ with $f'\neq0$ a.e. the set $K_n^c$ has probability tending to zero. Only the count there is not controlled. Known is $\mathbb E\,m(K_n^c)=o(n^{2/3})$, not that it varies by $o(\sqrt n)$.

**Theorem 3 (uniform boundedness).** For $0<e\le\frac1{16}$ let $\mathcal A_e$ be the set of densities $g\in H^1[0,1]$ with $g'\ne0$ a.e., $\int g'^2\le e$, and $g'$ constant and equal to $\pm\sqrt e$ on $[0,\frac13]$ and on $[\frac23,1]$. Suppose that in the Poisson model $\operatorname{Var}m^+\le C_fn$ for $n\ge1$, for every density $f\in H^1[0,1]$ with $f'\ne0$ a.e. Then there are $C$ and $e_0>0$ with
$$
\operatorname{Var}m^+(g,n)\le C\,n\qquad\text{for all }e\le e_0,\ g\in\mathcal A_e,\ n\ge1\text{ with }ne\ge\log^{30}n .
$$
The same holds for $m^-$.

So "for each $f$ separately" is no easier than a uniform bound for almost flat profiles of any shape in the middle, in this range of $n$. Arguments that use that $f$ is fixed while $n\to\infty$ cannot decide the question alone.

## 2. Proof of Theorem 1′: set-up

**Conventions.** As in [H1, section 2]. $F=\sup f<\infty$. $U=(\alpha,\beta)$ is one interval of the class, $f(\alpha)$ and $f(\beta)$ are the limits from inside $U$, and $k$ is the function of section 1. By reflection $k$ is nondecreasing on $U$, right-continuous. **Used of $f$:** $f\le F$ everywhere, and on $U$ absolute continuity, monotonicity and $k\le|f'|\le Ak$. $H^1$ is not used. In particular $\int_U|f'|\le F$, and
$$
k(y)\,(\beta-y)\le\int_y^\beta|f'|\le F\qquad(y\in U). \tag{2.1}
$$
$f>0$ on $U$, since $f$ is strictly monotone there. Constants $C,c$ and the constants below depend on $A$ and the number of intervals $U$ only. $C_f$ depends on $f$. For $y\in U$
$$
\ell(y)=\Bigl(\frac{f(y)}{n\,k(y)^2}\Bigr)^{1/3},\qquad N(y)=nf(y)\ell(y),\qquad N(y)^{3/2}=\frac{nf(y)^2}{k(y)},\qquad \Lambda_n=\log^{20}n .
$$
*Units at $y$*: length $\ell(y)$, height $\sqrt{N(y)}$, cost $nf(y)$. Let $\varphi=\pm(f-f(y))/(k(y)\ell(y))$, with the sign that makes it increasing on $U$. Then on $U$ to the right of $y$
$$
\varphi'\in[\tilde k,A\tilde k],\qquad\tilde k=k/k(y)\ge1\text{ nondecreasing},\qquad \varphi(y)=0,
$$
and a bin costs $\frac{(\Delta W)^2}h+\int(\varphi-\bar\varphi)^2$. The rate of the data is $\lambda N$ with $\lambda=f/f(y)=1\pm\varphi/\sqrt N$, because $k\ell/f=N^{-1/2}$. For an interval $J$ let $V(J)=nP(J)/N(y)$. This is the time of the centered process. Its jumps are $N^{-1/2}\le1$.

**Tame block.** $I=[y,y+(2R+4)\ell(y)]\subset U$ with $N(y)\ge\Lambda_n$ and $k\le2k(y)$ on $I$. So $\varphi'\in[1,2A]$ on $I$, and $f$ varies on $I$ by a factor $1+O(\Lambda_n^{-1/2})$.

**Decoupling event $S_I$.** With $\kappa,B_1,B_0,R$ chosen below:

* there is an observation $\tau$ in the central interval of length $\frac14$ with the shape property of section 3 for $\Lambda=2A$, and $|W-W(\tau-)|\le B_0$ on $I$,
* *left guard*: $|W(J)|\le B_1+\kappa(|J|+V(J))$ for every interval $J\subset[0,1]$ with right end $y$,
* *right guard*: $|W(J)|\le B_1+\kappa\int_J\varphi$ for every interval $J\subset U$ whose left end is the right end $e_r$ of $I$.

**Nothing about $f$ to the left of $I$ is assumed, and no distance $\log n$ occurs.** The left guard allows more if $f$ is larger there. The right guard allows more if $f'$ grows. These are the two new points against [V] and [H1].

*Order of the constants.* All depend on $A$ only, except $n_0$.

1. $\Lambda=2A$, $\theta=\frac1{5A}$, and $\kappa$ from Lemma 2. The constants $C$ there do not contain $R$.
2. $M=5\Lambda^2$, $C_1=61\Lambda^2$, and $\rho,\gamma$ with $\rho+\gamma\le\frac1{11000\Lambda^2}$ (section 3). They do not contain $R$.
3. $B_1$, from $\kappa$ and the bounds for the rate (Lemma 4). It does not need $R$, because only $\varphi\ge1$ at $e_r$ is used.
4. $R$, large against $B_1$ and $M$ (Lemma 2). Then $B_0=M+2+\frac{3R}8$.
5. $p_0$, and last $n_0(f)$.

*Probability of the shape.* [V, Lemma 4] and [D, Lemma B] work for any fixed $C_1,M,\rho,\gamma,R$ and any rate in $[\frac12,2]$, and the slope does not occur in them. In a tame block the rate is $1+O(\Lambda_n^{-1/2})$. The tube (a) to (c) with $W\le M+1$ for $|t|\le1+\rho$ is not empty. So the first point of $S_I$ has probability at least $2p_0(A)>0$.

*Jumps of $f$ at the ends of $U$* do no harm. Left of $I$ nothing is assumed on $f$ except in the size of the guard, and bins across $\beta$ are excluded by Lemma 1. So bins that end in a block see $f$ on the right only inside $U$.

**Top of $U$.** Let $w_n=n^{-1/3}\log n$, and $\Xi$ the event that $W(J)^2\le C(nP(J)\log n+\log^2n)$ fails for some interval $J$ (here $W$ is not scaled). $\Pr(\Xi)\le Cn^{-9}$ in both models [V, (5)].

**Lemma 1.** For $n\ge n_0(f)$, off $\Xi$, no bin of a limiting minimizer contains $[\beta-w_n,\beta]$.

*Proof.* $k\ge k_1>0$ on $[\beta-w_n,\beta]$ for large $n$. ($k$ may be unbounded there.) Insert the points $\beta-\frac j4w_n$, $j=1,2,3$. The means of $f$ on the two middle parts differ by at least $k_1w_n/4$. So the bias falls by at least $cn^2w_nk_1^2w_n^2=c_fn\log^3n$. All four new parts have length at least $w_n/4$. So their noise is at most $C(nF\log n+w_n^{-1}\log^2n)\le C_fn\log n$. $\square$

## 3. The forced knot for slopes in $[1,\Lambda]$

The proof is that of the referee, with small changes of wording. I checked every inequality. It replaces the remark after [V, Lemma 3], which has no written proof.

**Setting.** $\Lambda\ge1$. $\varphi$ is absolutely continuous on $[-R,R]$ with $1\le\varphi'\le\Lambda$ a.e. The bias of a bin $B$ is $b(B)=\int_B(\varphi-\bar\varphi_B)^2$. A knot is a pair $(t,W(t-))$ or $(t,W(t))$. A bin of length $h$ costs $\frac{(\Delta W)^2}h+b(B)$. Put $s=\frac14$ and
$$
M=5\Lambda^2,\qquad C_1=61\Lambda^2,\qquad \rho,\gamma>0\ \text{ with }\ \sigma:=\rho+\gamma\le\frac1{11000\,\Lambda^2}.
$$

**Shape.** $W,t$ are measured from $(\tau,W(\tau-))$, and $W(\tau)=\varepsilon>0$. For both $W(t\pm)$:

* (a) $W\ge\min(C_1|t|,M)$ for $0<|t|\le1$,
* (b) $W\ge-s(1+\rho)-\gamma$ for $1\le|t|\le1+\rho$,
* (c) $|W+s|t||\le\gamma$ for $1+\rho\le|t|\le R$.

**Lemma F.** Every cheapest chain of knots from a knot in $[-R,-2]$ to one in $[2,R]$ contains $T=(0,0)$, that is $\tau$ with its left count.

**Facts.**

* (B1) If $B$ is split into parts $B_1,B_2$ of lengths $h_1,h_2$, then $b(B)\ge b(B_1)+b(B_2)+\frac{h_1h_2(h_1+h_2)}4$. (The gain is $\frac{h_1h_2}{h_1+h_2}$ times the square of the difference of the means, which is at least $\frac{h_1+h_2}2$. Only $\varphi'\ge1$ is used.)
* (B2) If $B'\subset B$, then $b(B')\le b(B)\le b(B')+|B\setminus B'|\,\Lambda^2|B|^2$. (Keep the height $\bar\varphi_{B'}$ on $B$.)
* (N) For real $x$ and $D>0$: $\displaystyle\frac{x^2}D=2sx-s^2D+\frac{(x-sD)^2}D$.

**Proof.** Suppose that a cheapest chain avoids $T$. Let $-a_0$ be its last knot $\le-1-\rho$ and $b_0$ its first knot $\ge1+\rho$. *Inside* knots have $|t|<1$. *Ring* knots have $1\le|t|<1+\rho$. Degenerate intervals have $b=0$. Put $\beta_r=b[0,1+\rho]+b[1+\rho,b_0]$, and define $\beta_l$ in the same way on the left.

*Comparator.* Replace the chain between $-a_0$ and $b_0$ by the knots $-(1+\rho),T,1+\rho$. Drop $1+\rho$ if $D:=b_0-1-\rho<\gamma$, and do the same on the left. Its right half costs at most
$$
s^2b_0+\beta_r+7\Lambda^2\gamma .\tag{3.1}
$$
If $D\ge\gamma$, the noise is at most $\frac{(s(1+\rho)+\gamma)^2}{1+\rho}+\frac{(sD+2\gamma)^2}D\le s^2b_0+2s\gamma+\gamma^2+4s\gamma+4\gamma\le s^2b_0+7\gamma$. If $D<\gamma$, it is at most $\frac{(sb_0+\gamma)^2}{b_0}\le s^2b_0+2\gamma$, and by (B2) $b[0,b_0]\le b[0,1+\rho]+2\Lambda^2\gamma$.

*Case 1: no inside knot.* One bin is $[-a,b]$ with $a,b\ge1$. Its right end is a ring knot or $b_0$.

* Noise. If $b<b_0$, $W$ falls from $b$ to $b_0$ by $x\ge s(b_0-b)-(s\rho+2\gamma)$, by (b) and (c). By Cauchy and Schwarz and (N) the noise there is at least $2sx-s^2(b_0-b)\ge s^2(b_0-b)-2s(s\rho+2\gamma)$.
* Bias. If $b<b_0$, the last bin before $b_0$ contains $[1+\rho,b_0]$, and $b[0,b]\ge b[0,1+\rho]-2\Lambda^2\rho$ by (B2). If $b=b_0$, use (B1) at $1+\rho$. So the bias right of $0$, after a cut of $[-a,b]$ at $0$, is at least $\beta_r-2\Lambda^2\rho$.

The same holds on the left. By (B1) the cut at $0$ lowers the bias by at least $\frac{ab(a+b)}4\ge\frac{a+b}4$. With (3.1), chain minus comparator is at least
$$
\frac{a+b}4-s^2(a+b)-20\Lambda^2\sigma\ \ge\ \frac38-20\Lambda^2\sigma>0 .
$$
This is a contradiction.

*Case 2: there are inside knots.* By (a) and $\varepsilon>0$ all have positive heights, since $T$ is not among them. Let $P=(p,y)$ be a highest one and $a_*$ the largest $|t|$ of an inside knot. Let $t_r$ be the last inside knot, $t_r^+=\max(t_r,0)\le a_*$, and $c$ the next knot after $t_r$. On the right side count the noise from $P$ to $b_0$ and the bias of the bins after $t_r$. On the left side count the noise up to $P$ and the bias of the bins before the first inside knot. Nothing is counted twice.

* Noise on the right. The length from $P$ to $b_0$ is at most $b_0+a_*$, and $W$ falls by at least $y+sb_0-\gamma$. By Cauchy and Schwarz and (N) the noise is at least $s^2b_0+2sy-2s\gamma-s^2a_*$.
* Bias on the right. If $c$ is a ring knot, $b[t_r^+,c]\ge b[0,1+\rho]-2\Lambda^2(a_*+\rho)$ by (B2), and the last bin contains $[1+\rho,b_0]$. If $c=b_0$, use first (B1) at $1+\rho$. So the bias is at least $\beta_r-2\Lambda^2(a_*+\rho)$.

With (3.1) each side of the chain exceeds the comparator by at least
$$
\frac y2-\bigl(\tfrac1{16}+2\Lambda^2\bigr)a_*+X-10\Lambda^2\sigma,\qquad X\ge0. \tag{3.2}
$$
Here $X=X_r$ is any one of the nonnegative terms dropped above, and $X_l$ is its counterpart. The chain is cheapest, so the sum of (3.2) over both sides is at most $0$.

*Step 0: $a_*\le y/C_1$.* From (3.2) with $a_*\le1$ and $X=0$: $y\le\frac18+4\Lambda^2+20\Lambda^2\sigma<5\Lambda^2=M$. An inside knot at $t$ has height at least $\min(C_1|t|,M)$ and at most $y<M$. So $C_1|t|\le y$.

*Step 1: the neighbours are low.* Now $(\frac1{16}+2\Lambda^2)a_*\le\frac{33}{16\cdot61}y\le\frac y4$. So each side of (3.2) is at least $\frac y4+X-10\Lambda^2\sigma$. As the sum is at most $0$,
$$
y\le40\Lambda^2\sigma<\tfrac1{250},\qquad X_r,X_l\le20\Lambda^2\sigma<\tfrac1{500}. \tag{3.3}
$$
Claim: $1\le c\le2$ and $-1\le W(c)\le-\frac s2$.

* Let $c=b_0$. By (B1) at $1+\rho$ one may take $X_r=\frac14(1+\rho-t_r^+)(b_0-1-\rho)(b_0-t_r^+)\ge\frac18(b_0-1-\rho)$. So $b_0\le1+\rho+\frac8{500}<2$. By (c) $W(c)=-sb_0\pm\gamma$, which lies in $[-1,-\frac s2]$.
* Let $c$ be a ring knot and $W(c)=-sc+z$. By (b) $W(c)\ge-1$. Suppose $z\ge\frac s2$. Apply (N) to the stretch from $P$ to $c$, with its length replaced by the larger $D_1=c+a_*\le2$, and to the stretch from $c$ to $b_0$. The linear terms add up to the bound for the noise used above. The square of the first stretch remains. So one may take
$$
X_r=\frac{(y-W(c)-sD_1)^2}{D_1}=\frac{(y-z-sa_*)^2}{D_1}\ge\frac12\Bigl(\frac s2-y\Bigr)^2>\frac1{200},
$$
  against (3.3). So $z<\frac s2$ and $W(c)<-sc+\frac s2\le-\frac s2$. (The distance $b_0-c$ may be arbitrarily small. It does not occur.)

So the neighbours of the inside knots are $(b',-h')$ and $(-a',-h)$ with $1\le a',b'\le2$ and $\frac s2\le h,h'\le1$.

*Step 2: replace all inside knots by $T$.* On the right the noise from $P$ to $b'$ was at least $\frac{(y+h')^2}{b'+a_*}$ and becomes $\frac{h'^2}{b'}$. It falls by at least
$$
\frac{2yh'}{b'+a_*}-\frac{h'^2a_*}{b'(b'+a_*)}\ \ge\ \frac{sy}3-a_*=\frac y{12}-a_* .
$$
By (B2) the bias rises by at most $4\Lambda^2a_*$, and not at all if $t_r\le0$. The same holds on the left. Other bins between inside knots only disappear. The total saving is at least
$$
2\Bigl(\frac y{12}-(1+4\Lambda^2)a_*\Bigr)\ge2y\Bigl(\frac1{12}-\frac{5\Lambda^2}{61\Lambda^2}\Bigr)>0 .
$$
This includes the single inside knot $(0,\varepsilon)$, where $a_*=0$ and $y=\varepsilon$. So the chain was not cheapest. $\blacksquare$

*Numerical check by the referee:* exact shortest paths over about 310 candidate knots, $\Lambda=4$ and $10$, more than 15000 pairs of end knots per parameter set. $T$ was always forced with the constants above, and not forced in 60% and 72% of the cases with $C_1=2$.

## 4. The split lemma

**Lemma 2.** Let $I$ be a tame block in $[\alpha,\beta-w_n]$ and let $S_I$ hold. Off $\Xi$, no bin $[l,r]$ of a limiting minimizer contains a point $x'\in I$ with $x'-l\ge\frac R4$, $r-x'\ge\frac R4$ (units of $I$).

*Proof.* By Lemma 1 $r\le\beta$. So $[x',r]\subset U$. Put $H=r-x'$ and $\tilde\varphi=\varphi-\varphi(x')$, and let $S$ be the mean of $\tilde\varphi$ on $[x',r]$. As $\tilde\varphi(x'+t)\ge t$, $S\ge\frac H2$.

*Two candidates.* Let $\theta=\frac1{5A}$ and $p_1=x'$, $p_2=x'+\theta H$. For $0<t\le H$
$$
\tilde\varphi(x'+\theta t)\le A\theta t\,\tilde k(x'+\theta t),\qquad\tilde\varphi(x'+t)\ge(1-\theta)t\,\tilde k(x'+\theta t),
$$
so $\tilde\varphi(x'+\theta t)\le\frac{A\theta}{1-\theta}\tilde\varphi(x'+t)\le\frac14\tilde\varphi(x'+t)$. Hence the mean over $[x',p_2]$ is at most $\frac S4$, and the mean over $[p_2,r]$ is between $(1+\frac{3\theta}4)S$ and $\frac54S$.
Let $M_1(p)$ and $M_2(p)$ be the means of $\tilde\varphi$ over $[l,p]$ and $[p,r]$, and $g=M_2-M_1$. If $|S-M_1(p_1)|\ge\frac{\theta S}4$ take $p=p_1$. Otherwise $M_1(p_1)\le(1+\frac\theta4)S$. $M_1(p_2)$ is an average of $M_1(p_1)$ and a number at most $\frac S4$, so it is also at most $(1+\frac\theta4)S$, and $g(p_2)\ge\frac{\theta S}2$. **So for one of the two points $|g(p)|\ge\frac{\theta S}4\ge\frac{\theta H}8$, whatever $f$ is to the left of $x'$.**

*Cut at $p$.* Let $H_1=p-l\ge\frac R4$, $H_2=r-p\ge\frac45H\ge\frac R5$, $h=H_1+H_2$, $D=\frac{H_1H_2}h|g|$, and $d$ the distance of $W(p)$ from the chord of $W$ over $[l,r]$. The cost changes by $\frac h{H_1H_2}(d^2-D^2)$. I show $d<D$.
$$
D\ge\tfrac12\min(H_1,H_2)\,|g|\ge\tfrac R{10}\cdot\tfrac{\theta R}{32}=c_AR^2,\qquad d\le\frac{H_2}h|W(l,p)|+\frac{H_1}h|W(p,r)| .
$$
For $R$ large $|g|\ge1$. Also $S\le C|g|$ and $\varphi(x')\le2A(2R+4)\le CS\le C|g|$.

* $|W(l,p)|\le2B_0+2B_1+\kappa(H_1+V(l,p))+\kappa\int_{e_r}^p\varphi$, the last term only if $p>e_r$, and then $p=p_2$. The mean of $|\varphi|$ over $[l,p]$ enters $V$ only through the mean of $\varphi$ itself: $V(l,p)=H_1(1\pm N^{-1/2}(M_1(p)+\varphi(x')))\le C H_1|g|$, because $|M_1|\le|g|+M_2\le C|g|$. If $p=p_2$ then $H_1\ge\theta H$, and $\int_{x'}^r\varphi=H(S+\varphi(x'))\le CH|g|\le CH_1|g|$.
* $|W(p,r)|\le2B_0+2B_1+2\kappa\int_{x'}^r\varphi\le2B_0+2B_1+\kappa CH_2|g|$.

So $d\le2B_0+2B_1+2C\kappa D$. Choose $\kappa=\kappa(A)$ with $2C\kappa\le\frac14$. $B_0$ grows linearly in $R$, so $2B_0+2B_1\le\frac14D$ for $R$ large. Then $d\le\frac D2$, and the cut gains. $\square$

**Lemma 3 (forced knot).** Let $I\subset[\alpha,\beta-w_n]$ be tame and let $S_I$ hold. Off $\Xi$, every limiting minimizer has the knot $(\tau,W(\tau-))$. The same holds for the problem on an interval that contains $I$, with forced knots at its ends.

*Proof.* If no knot lies in $[\tau+2,\tau+R]$, Lemma 2 applies with $x'=\tau+\frac R2$. If none lies in $[\tau-R,\tau-2]$, take $x'=\tau-\frac R2$. Both are excluded, since the distances to the ends of the bin are at least $\frac R2-2\ge\frac R4$. So Lemma F applies. If the problem lives on an interval, its bins stay inside, and guards are only removed. $\square$

## 5. Rows of tame blocks

**Lemma 4.** Poisson model, $n\ge n_0(f)$. Let $I_1,\dots,I_u$ be disjoint tame blocks in one $U$, all in $[\alpha,\beta-w_n]$, with anything between them. The probability that $S_I$ fails for all of them is at most $Ce^{-cu^{1/8}}+Cn^{-20}$. The same holds for "$S_I$ holds for the data and for the data with one other independent piece resampled".

*Proof.* Order them from left to right. Let $y_j,\ell_j,N_j,f_j,k_j$ belong to $I_j$, and $q=\lceil\sqrt u\,\rceil$. For $q<j\le u-q$ let $S_j'$ be $S_{I_j}$ with $\frac12B_1$ in the guards, required only for intervals $J$ in the hull of $I_{j-q},\dots,I_{j+q}$.

*$\Pr(S'_j)\ge p_0$.* The shape, with the bound $B_0$, has probability at least $2p_0$ (section 2). The guards are independent of it. They fail with small probability if $B_1$ is large: in the time $V$ the process $W$ is a centered Poisson process with variance one per unit of time and jumps $\varepsilon=N_j^{-1/2}$, so $\Pr(\exists v:|W_v|\ge b+\mu v)\le2e^{-c\mu b}$ whenever $\mu\varepsilon\le1$. For the right guard use $V(J)\le|J|+\int_J\varphi\le2\int_J\varphi$, as $\varphi\ge1$ there.

*Left guard beyond $I_{j-q}$.* An interval $J$ that leaves the hull has $|J|\ge s$, with $s$ the distance from $y_j$ to the left end $y_{j-q}$ of $I_{j-q}$, in units of $I_j$. A violation there needs $|W_v|\ge\kappa(s+v)/2$ for some $v$. Its probability is at most $Ce^{-cs}$. Now $\ell_i/\ell_j\ge(f_i/f_j)^{1/3}$ for $i<j$, since $k_i\le k_j$. If $f$ decreases on $U$, this is at least 1. If $f$ increases, $f\ge f_j(1-At/\sqrt{N_j})$ at distance $t$ to the left, so $f\ge\frac12f_j$ up to $t=\sqrt{N_j}/(2A)$. If $f_{j-q}\ge\frac12f_j$, then all these $f_i\ge\frac12f_j$ by monotonicity, and $s\ge cq$. If not, $s\ge\sqrt{N_j}/(2A)$. Hence $s\ge c\min(q,\sqrt{N_j})$.

*Right guard beyond $I_{j+q}$.* Let $e_r+s$ be the start of $I_{j+q}$, and $\Psi(t)=\int_{e_r}^{e_r+t}\varphi\ge t^2/2$.

(i) *$s\ge q^{1/2}$.* A violation at $t\ge s$ needs $|W|\ge\kappa\Psi(t)$. Since $V\le2\Psi$, this gives $|W_v|\ge\frac\kappa2\cdot\frac{s^2}2+\frac\kappa4v$, of probability at most $Ce^{-cs^2}$.

(ii) *$s<q^{1/2}$.* The ratios $\ell_i/\ell_j$, $j\le i<j+q$, have sum at most $q^{1/2}$. So some $i\geq j+q/2-1$ has $f_i/f_j\cdot(k_j/k_i)^2=(\ell_i/\ell_j)^3\le Cq^{-3/2}$. If $f_i\ge\frac12f_j$, then $\tilde k\ge cq^{3/4}$ from $I_i$ on.
Otherwise $f$ decreases and $\varphi$ reaches $\frac12\sqrt{N_j}$ before $I_i$. Either this takes a distance at least $N_j^{1/4}$, and then the computation in (i) applies with $s$ replaced by $N_j^{1/4}$. Or $\tilde k\ge cN_j^{1/4}$ from that place on.
So in the remaining cases there is a place $z$ before $I_{j+q}$ with $\tilde k\ge\Theta=c\min(q^{3/4},N_j^{1/4})$ to the right of it. If $S_j'$ holds and the full right guard fails beyond $z$, then with $\Psi'(\sigma)=\int_z^{z+\sigma}\varphi\ge\frac12\Theta\sigma^2$ an increment from $z$ is at least $L=\frac12B_1+\kappa\Psi'(\sigma)$. Its time is at most
$$
\sigma+\frac{\Psi'}{\sqrt{N_j}}\le C\Bigl(\sqrt{L/\Theta}+L/\sqrt{N_j}\Bigr)\le\frac L\mu,\qquad\mu=c\min(\Theta,N_j)^{1/2}.
$$
So $|W_v|\ge\frac14B_1+\frac12\mu v$ for some $v$. As $\mu N_j^{-1/2}\le1$, this has probability at most $2e^{-c\mu}$. Here $\mu\ge c\min(q^{3/8},N_j^{1/8})$.

*Sum.* $q\ge\sqrt u$ and $N_j^{1/8}\ge\log^{5/2}n$. So the full guards fail while $S_j'$ holds with probability at most $Ce^{-cu^{1/8}}+Cn^{-30}$. Take $c\sqrt u$ of the blocks, $3q$ apart. Their events $S_j'$ depend on disjoint data. (With a resampled piece the guards are asked for both data sets, and the piece lies in at most one of the hulls.) So all fail with probability at most $(1-p_0)^{c\sqrt u}$ plus the errors. $\square$

**Different $U$.** If $u$ tame blocks lie between two places, at least $u/C$ of them are consecutive members of the row of one $U$. So the bound holds for all blocks together, with other constants.

## 6. Which part of $[0,1]$ consists of tame blocks

Lemma 4 has no logarithmic loss. The price is counted here. Fine intervals and the bound (5) are those of [H1, section 2]: the count in a union of fine intervals of probabilities $q_i$ has $L^3$ norm at most $C\sum_i(1+\sqrt{nq_i})$.

*A cell of tame type is cheap:* if $J=[y,y']\subset U$, $|J|\le C\ell(y)$, $k\le2k(y)$ on $J$, $N(y)\ge\Lambda_n$, then $J$ is a union of $C$ fine intervals and $\|m_J\|_3\le C\sqrt{N(y)}$.

**Three exceptional pieces of $U$.** Each has a count with $L^3$ norm $o(\sqrt n)$.

*Top* $[\beta-w_n,\beta]$. Let $q$ be its probability and $V=\int_{\beta-w_n}^\beta|f'|\le F$. The subdivision in [H, (1)] needs only a function of bounded variation. It ends with fine intervals $J$ and gives $\sum\sqrt{nP(J)}\le C[\sqrt{nq}+n^{2/3}(w_nqV)^{1/3}]$. With $q\le Fw_n$
$$
\mu_n\le C\bigl[Fw_n+F^{2/3}n^{1/3}w_n^{4/3}V^{2/3}\bigr]\le C_f\bigl[w_n+n^{-1/9}\log^{4/3}n\bigr]\to0 .
$$
So $f'$ may have a pole at $\beta$ of any integrable kind.

*Bottom, if $f(\alpha)>0$* or $f$ is decreasing: $[\alpha,y_0]$ with $y_0=\inf\{y:\ell(y)\le y-\alpha\}$. Let $\lambda_0=y_0-\alpha$. As $\ell(y)\to0$ for each fixed $y$, $\lambda_0\to0$. By the definition $k^2\le f/(n\lambda_0^3)$ just before $y_0$, so $\operatorname{osc}(f)^2\le CF/(n\lambda_0)$ on this piece. Since $k$ is bounded near $\alpha$, $\lambda_0\ge c_fn^{-1/3}$, and $f$ varies by at most a factor 2 for large $n$. So the piece is a union of $C$ fine intervals, with count of norm at most $C(1+\sqrt{nF\lambda_0})=o(\sqrt n)$.
The next cell starts at $y_0$ with $N(y_0)\le nF\lambda_0=o(n)$.

*Few observations.* **Claim:** the points of $[\alpha,\beta-w_n]$ with $N(y)<\Lambda_n$ are contained in a set $T'$ that is empty for large $n$ if $f(\alpha)>0$ or $f$ decreases, and otherwise has at most $C\log n$ components, a count of norm at most $\log^Cn$, and $N\le2\Lambda_n$ at the right end of each component.

*Proof.* By (2.1) $k\le F/w_n$ on $[\alpha,\beta-w_n]$.

* $f$ increasing, $f(\alpha)>0$: $N^{3/2}=nf^2/k\ge nf(\alpha)^2w_n/F\ge c_fn^{2/3}$.
* $f$ decreasing: $f(y)\ge\int_y^\beta|f'|\ge k(y)(\beta-y)$, also if $f(\beta)>0$. In the left half of $U$, $f$ is bounded below and $k$ above. In the right half $k\ge k_1$ and $N^{3/2}\ge nk(y)w_n^2\ge c_fn^{1/3}\log^2n$.
* $f$ increasing, $f(\alpha)=0$: let $nP[\alpha,z_0]=4$. Right of $z_0$, $f\ge\frac4n$. Also $f(y)\le Ak(y)(y-\alpha)$, so $k\ge\frac4{An}$. And $k\le F/w_n$. So there are at most $C\log n$ levels $A_j=\{2^j\le k<2^{j+1}\}$, each an interval. Let $f_j=(2^{j+1}\Lambda_n^{3/2}/n)^{1/2}$ and $T'=[\alpha,z_0]\cup\bigcup_j\{y\in A_j:f(y)<f_j\}$. It contains all points with $nf^2/k<\Lambda_n^{3/2}$. In $A_j$ it is an initial interval, and if it is all of $A_j$, it continues in the next nonempty level, since $f_j$ increases with $j$. (Levels are skipped where $k$ jumps.)
  *$z_0$ is not the right end of a component.* As $k$ is nondecreasing, $f(z_0-u)\ge f(z_0)-Ak(z_0)u$ for $0\le u\le\frac{f(z_0)}{Ak(z_0)}\le z_0-\alpha$. So
$$
\frac4n=P[\alpha,z_0]\ge\frac{f(z_0)^2}{2Ak(z_0)},\qquad\frac{nf(z_0)^2}{k(z_0)}\le8A<\Lambda_n^{3/2},
$$
  and $z_0$ lies in $\{y\in A_j:f(y)<f_j\}$ for its $j$. So every component ends where $f=f_j$, and there $N^{3/2}\le2\Lambda_n^{3/2}$.
  On the part of $A_j\cap T'$ with $2^i\le f<2^{i+1}$ (at most $C\log n$ values of $i$) intervals of length $c(2^i/(n4^j))^{1/3}$ are fine. The part has length at most $2^{i-j}$, because $f'\ge2^j$. So at most $C(1+\sqrt{\Lambda_n})$ of them suffice, each with at most $C\Lambda_n$ expected observations. Sum over $i,j$. $\square$

**Greedy cells.** Let $[c,c')$ be an interval in the rest of $U$. Start at $y=c$ and repeat: if $e(y)=y+(2R+4)\ell(y)\le c'$ and $k\le2k(y)$ on $[y,e(y)]$, take this tame block and go to $e(y)$. Otherwise take the *step* $[y,y')$, $y'=\min(c',\inf\{x>y:k(x)>2k(y)\})\le e(y)$, and go to $y'$. $k$ is bounded on $[c,c')$, so this ends.
Steps are cheap cells. **Consecutive steps shrink geometrically**: at the next step $k$ is at least twice as large and $f$ at most 1.1 times, so $\ell$ and $N$ fall by a factor at most $0.75$. So a run of steps that starts at $y$ has a count of norm at most $C\sqrt{N(y)}$. This is the place where monotonicity of $k$ is used. It replaces condition (R).
If a tame block $[y^-,y]$ precedes the run, $N(y)\le2N(y^-)$.

**Windows.** $f$ has a derivative $f'\ne0$ almost everywhere, and $f>0$ inside each $U$. So $P(\mathcal D)=1$, and $G$ and the windows $I_a$ of [H1, section 4] exist, with $G\subset\bigcup U^\circ$ compact. That section and [H1, Lemma 5] are for every density, so $H^1$ is not needed. For large $n$ all windows lie inside the sets $U$ and miss the exceptional pieces, which shrink to the ends of $U$ (in $T'$ and near $y_0$ either $f\to0$ or $k\to0$ or the distance to an end tends to zero). In a window $k$ is monotone and $|f'|=(1+o(1))|f'(x_a)|$ on $G$, which fills it up to a fraction $o(1)$. So $k$ lies between $(1-o(1))|f'(x_a)|/A$ and $(1+o(1))|f'(x_a)|$, except within $o(1)$ units of the ends.
Cut off end zones of one unit, and run the greedy rule between them. $k$ can double at most $C$ times. So for $L\ge L_0(A)$ a window contains at least $cL$ tame blocks, and at most $C$ steps. All its cells have counts of norm at most $C\sqrt{N_a}$. A run of steps that starts at the right end of a window has norm at most $C\sqrt{N_a}$, since there $k\ge c|f'(x_a)|$.

**Pieces.** The *pieces* are all tame blocks, inside and outside the windows, and the *gaps* between consecutive blocks. In a set $U$ where $k$ is nondecreasing a run of steps belongs to the block before it. In a reflected $U$ the cells are chosen from right to left, and the run belongs to the block after it. A gap across a point between two sets $U$ can have a run on each side. So for every gap $\Gamma$, with $j,j'$ the blocks before and after it,
$$
M_\Gamma=\|m_\Gamma\|_3\le C\bigl(\sqrt{N_j}+\sqrt{N_{j'}}\bigr)+(\text{exceptional pieces in }\Gamma\text{ and runs that start at them}).
$$
The second term is present for boundedly many gaps in each $U$ and those near $T'$, and the sum of all second terms is $o(\sqrt n)$. If $\Gamma$ meets a window $I_a$ (its end zones, or a run that starts at one of its ends), add $C\sqrt{N_a}$.

## 7. Proof of Theorem 1′: end

Let $\hat m_a$ be the count of the window problem, and $T=m-\sum_a\hat m_a$.

**Lemma 5.** Poisson model. $\displaystyle\operatorname{Var}T\le Cn\Bigl[P\bigl([0,1]\setminus\textstyle\bigcup I_a\bigr)+\frac1L\Bigr]+o(n)$, with $C$ depending on $A$ and the number of intervals $U$ only.

*Proof.* This is the proof of [H1, Lemma 6], with Lemmas 3 and 4 in place of Lemmas 2 and 4 there. For a piece $j$ in a window with $h_j$ blocks between it and the nearer end of the window, $\Pr(m_j\ne\hat m_j)\le Ce^{-ch_j^{1/8}}+Cn^{-9}$. If piece $i$ is resampled, $m_j$ changes with probability at most $Ce^{-c|i-j|^{1/8}}+Cn^{-9}$, where $|i-j|$ is the number of blocks strictly between. By Hölder
$$
\|T-T^{(i)}\|_2\le C\sum_je^{-c'|i-j|^{1/8}}\kappa_j+\text{error},\qquad\kappa_j=M_j\text{ outside},\quad\kappa_j=\sqrt{N_a}\,e^{-c'h_j^{1/8}}\text{ in }I_a .
$$
The errors contribute $O(1)$ in total, since $m\le N$ and there are at most $Cn$ pieces. Square, use Cauchy and Schwarz, and sum over $i$. There are at most $C$ pieces $i$ with a given $|i-j|$ on each side, so $\operatorname{Var}T\le C\sum_j\kappa_j^2+C$.
Windows give $C\sum_aN_a\le Cn/L$ [H1, (8)]. Blocks outside give $C\sum N_j\le Cn P([0,1]\setminus\bigcup I_a)$, since a tame block has $nP(I_j)\ge cN_j$. Each block is charged by at most two gaps, each window by a bounded number. The exceptional pieces give $o(n)$. $\square$

*End.* Now [H1, section 6] applies with this $T$ in place of the $T$ there. It uses [H1, Lemma 5] on the windows, which concerns the windows alone.

*The cut at $x_0$, for fixed $n$.* Take $x_0\in G$, a density point of $G$. The densities on $[0,x_0]$ and $[x_0,1]$ are of class $\mathcal K$, up to a factor, with the set $U\ni x_0$ cut into two. For the problem on $[0,x_0]$ the forced knot at $x_0$ replaces Lemma 1 at the new top.
Consider the cells on one side of $x_0$ within $n^{-1/3}\log^{30}n$. Near $x_0$, $f$ and $k$ are bounded above and below, so all cells have length at most $C_fn^{-1/3}$. So there are at least $c_f\log^{30}n$ of them. A cell that is not a tame block is one of these:

* a step at which $k$ doubles. There are at most $C_f$ of them, since $k$ is bounded above and below near $x_0$,
* a step that is cut off at a window, or an end zone of a window. There are at most $C$ per window, and each complete window contains at least $cL\ge1$ tame blocks.

So at least $c_f\log^{30}n-C_f\ge\log^{25}n$ of the cells are tame blocks. By Lemma 4 one of them decouples the full and the cut problem, off an event of probability $Ce^{-c\log^{25/8}n}+Cn^{-20}$. The counts in this range have norm at most $n^{1/3}\log^Cn$. Each of the two problems uses data of probability at most $1-c(x_0)$, so conditioning on $N=n$ costs a constant factor. The rest is as in [H1, section 6]. Let $n\to\infty$, then $L\to\infty$ and $G\uparrow$. $\blacksquare$

## 8. Proof of Theorem 2

Notation of [H1, sections 4 and 7]. For fixed $G,L$ let $K=\bigcup_aI_a$.

**Lemma R (rows through several windows).** Let $f$ be a density on $\mathbb R$, and $G,L$, the windows and the block events $S_x$ as in [H1, sections 3, 4]. Order all blocks of all windows from left to right. In the Poisson model, for $n\ge n_0(G,L)$, the probability that $S_x$ fails for $u$ consecutive blocks is at most $Ce^{-c\sqrt u}$, with absolute $C,c$. The same holds for "$S_x$ for the data and for the data with one other piece resampled". The *pieces* are these blocks and the gaps between consecutive ones, including the two unbounded gaps.

*Proof* (referee). Let $\delta_n$ be the largest $d_n\ell$ over the windows. $\delta_n=O_G(n^{-1/3}\log n)\to0$.

1. *Units.* Let two blocks lie in windows $I_a,I_b$ at a distance at most $\delta_n$. Then $|x_a-x_b|\to0$ uniformly, and $x_a,x_b\in G$. On $G$, $f$ and $f'$ are uniformly continuous and bounded away from $0$. So $\ell_b/\ell_a=1+o(1)$ uniformly. Nothing is asked of $f$ between the windows.
2. *Rate.* By [H1, (7)] $f\le2f(x_a)$ almost everywhere within $\delta_n$ of $I_a$, also in the gaps.
3. *Truncation.* Let $q=\lceil\sqrt u\,\rceil$, and let $H_j$ be the hull of the blocks $j-q,\dots,j+q$. Let $S_j'$ be $S_j$ with the guards required only for intervals inside $H_j$. A guard condition that is left out concerns an interval of length at most $d_n$ units that leaves $H_j$. So it passes over $q$ blocks, all within $d_n$ units of block $j$. By 1 its length is at least $cq$ units. By 2 and the exponential inequality such a violation has probability at most $Ce^{-cq}$.
4. *Trials.* $S_j'$ depends on the data in $H_j$ only, and has probability at least some absolute $p_*>0$. Take $c\sqrt u$ blocks, $2q+1$ apart, with their hulls inside the row. The hulls are disjoint. A piece lies in at most one of them. Leave out this block. All trials fail with probability at most $(1-p_*)^{c\sqrt u-1}+C\sqrt u\,e^{-cq}$. $\square$

The same proof holds for a row of disjoint good blocks centred at points of $G$, in windows or not.

**Item 1 for fixed $G,L$, Poisson model.** $m(K)=\sum_a\hat m_a+T_K$ with $T_K=\sum_{j\text{ in windows}}(m_j-\hat m_j)$. Use Efron–Stein with the pieces of Lemma R. Only counts in windows are compared, so the size of a gap and the shape of $f$ in it do not matter. A block with $S_x$ forces a knot off $\Xi$, whatever $f$ is elsewhere [H1, Lemma 2 and section 7]. The bound $\|m_j\|_3\le C\sqrt{N_a}$ is local [H1, (6)]. So as in [H1, Lemma 6]
$$
\operatorname{Var}T_K\le C\sum_aN_a+C\le C\frac nL+C .
$$

*Fixed $n$.* As in [H1, section 6] cut at a density point $x_0$ of $G$, with $\ell_0$ the unit there. Windows near $x_0$ are not used for the decoupling. Since $x_0$ is a density point, one can choose on each side at least $c\log^6n$ disjoint good blocks centred at points of $G$ within $\ell_0\log^6n$ of $x_0$. By Lemma R for this row one of them decouples the full and the cut problem, off an event of probability $Cn^{-9}$. The window counts within this distance have norm at most $n^{1/3}\log^Cn$. The limit law of $\sum_a\hat m_a$, with variance $(\frac{v_L}LP(K)+o(1))\,n$, is in [H1, section 6] for both models.

**What section 7 of [H1] gives for fixed $G,L$.** Off $\Xi$, $m=\tilde m=Z+\sum_{a\text{ kept}}X_a$, where $Z$ is $\mathcal G'$-measurable and the $X_a$ are conditionally independent given $\mathcal G'$, with variances $V_a$. Let $\sigma_n^2=\frac1n\sum_{\rm kept}V_a$. Then
$$
\liminf_n\mathbb E\,\sigma_n^2\ge(1-\epsilon)\,vp,\qquad\epsilon=\epsilon(L,G)\to0 .
$$
$\mathbf 1_{\text{kept}}V_a$ is a function of the data within $O_G(n^{-1/3}\log n)$ of $I_a$, and has second moment at most $C_LN_a^2$. So in the Poisson model $\operatorname{Var}\sum\mathbf1_{\text{kept}}V_a\le C_{L,G}\log n\cdot n^{1/3}\cdot n^{4/3}=o(n^2)$, that is $\operatorname{Var}\sigma_n^2\to0$. For fixed $n$ split the windows into two groups, each with data of probability at most $1-c$. Finally $\mathbb E\sum_{\rm kept}|X_a-\mathbb E(X_a|\mathcal G')|^3\le C_Ln^{1/3}n=o(n^{3/2})$.

**Choice of $K_n$.** Now let $L=L_n\to\infty$ and $G=G_n\uparrow$ so slowly that for $K_n=\bigcup_aI_a$
$$
P(K_n)\to p,\quad\frac{\operatorname{Var}m(K_n)}n\to vp,\quad\liminf\mathbb E\sigma_n^2\ge vp,\quad\operatorname{Var}\sigma_n^2\to0,\quad n^{-3/2}\,\mathbb E\sum_{\rm kept}|X_a-\mathbb E(X_a|\mathcal G')|^3\to0,
$$
and such that $(m(K_n)-\mathbb Em(K_n))/\sqrt n\Rightarrow N(0,vp)$. For fixed $L,G$ all this holds up to errors that vanish as $L\to\infty$, $G\uparrow$. So such a choice exists, for both models at once. It depends on $f$ only and is made **before** any $b_n$ is considered. This proves item 1.
Let $\tilde m(K_n)$ be the part of $\tilde m$ in $K_n$. The $X_a$ count inside the windows. So $n\,\mathbb E\sigma_n^2=\mathbb E\operatorname{Var}(\tilde m(K_n)\mid\mathcal G')\le\operatorname{Var}\tilde m(K_n)=vpn+o(n)$. Hence
$$
\mathbb E\sigma_n^2\to vp,\qquad\sigma_n^2\to vp\ \text{in probability}. \tag{8.1}
$$
Also, with $R_n=\mathbb E[\tilde m(K_n)\mid\mathcal G']$, off $\Xi$
$$
m(K_n^c)=\mathbb E[\tilde m\mid\mathcal G']-R_n,\qquad\operatorname{Var}R_n=\operatorname{Var}\tilde m(K_n)-n\,\mathbb E\sigma_n^2=o(n), \tag{8.2}
$$
because the count outside the windows is $\mathcal G'$-measurable off $\Xi$.

**Item 2.** Let $Y_n=n^{-1/2}(\mathbb E[\tilde m\mid\mathcal G']-b_n)$. By Lyapunov's theorem given $\mathcal G'$, and (8.1), the conditional law of $(\tilde m-b_n)/\sqrt n$ is within $o_P(1)$ of $N(Y_n,vp)$, uniformly for distribution functions. So for each $t$
$$
\mathbb E\,e^{it(m-b_n)/\sqrt n}=e^{-t^2vp/2}\,\mathbb E\,e^{itY_n}+o(1), \tag{8.3}
$$
and every limit law on $[-\infty,\infty]$ is $N(0,vp)*\nu$, with $\nu$ a limit law of $Y_n$ on $[-\infty,\infty]$. The bound on $\Pr(|m-x|\le r\sqrt n)$ follows by compactness, since $\Pr(|N(0,vp)-x|\le r)$ is largest at $x=0$.

**Item 3.** By (8.3) the limit is $N(0,vp)$ if and only if $\mathbb Ee^{itY_n}\to1$ for all $t$, that is $Y_n\to0$ in probability. By (8.2) this is the same as $(m(K_n^c)-b_n')/\sqrt n\to0$ in probability with $b_n'=b_n-\mathbb ER_n$.
*Variances.* $\operatorname{Var}\mathbb E[\tilde m\mid\mathcal G']=\operatorname{Var}\tilde m-n\,\mathbb E\sigma_n^2$. By (8.1) this is $o(n)$ if and only if $\operatorname{Var}m\sim vpn$, and by (8.2) if and only if $\operatorname{Var}m(K_n^c)=o(n)$. (Off $\Xi$ $\tilde m=m$, the event $\Xi$ has probability $O(n^{-9})$, and counts are at most $CN$.) $\blacksquare$

## 9. Proof of Theorem 3

Suppose the conclusion is false. Then for every $k$ there are $e_k\le16^{-k}$, $g_k\in\mathcal A_{e_k}$ and $\nu_k$ with $\nu_ke_k\ge\log^{30}\nu_k$ and $\operatorname{Var}m(g_k,\nu_k)\ge4^k\nu_k$. ($\nu_k$ is the sample size.) *Then $\nu_k\ge16^k$ for $k\ge2$:* since $\operatorname{Var}m\le\mathbb EN^2=\nu_k+\nu_k^2$, $\nu_k\ge4^k-1$. So $\log\nu_k\ge1$, and $\nu_ke_k\ge1$.

**The density.** Let $J_k$ be the middle half of $[2^{-k},2^{1-k}]$. Let $f=c_0\,g_k$, transported affinely, on $J_k$, and let $f$ interpolate linearly between the $J_k$ (with a small tent where the two values are equal). Since $g_k$ has mean one, $|g_k-1|\le\sqrt{e_k}\le4^{-k}$. So the energy of $f$ between $J_k$ and $J_{k+1}$ is at most $C2^k16^{-k}$, and on $J_k$ at most $C2^ke_k$. So $f\in H^1[0,1]$, and $f'\ne0$ a.e.
Let $n_k=\nu_k/(c_0|J_k|)\asymp2^k\nu_k\le C\nu_k^2$. The data of $f$ in $J_k$ for $n=n_k$ have the law of the data of $g_k$ for $\nu_k$, and all costs of bins in $J_k$ agree up to one common factor.

**Shoulders.** Use the coordinate of $g_k$ on $J_k$. On the outer thirds $g_k$ is affine with slope $\pm\sqrt{e_k}$. The local unit is about $(\nu_ke_k)^{-1/3}\le\log^{-10}\nu_k$, and $N\ge c\nu_k^{2/3}$. As $\log n_k\le C\log\nu_k$, the points of $[0,\frac14]\cup[\frac34,1]$ are good in the sense of [H1] for $g_k$, at distance at least $C\ell$ from $0$ and $1$. Those in $[\frac1{100},\frac14]\cup[\frac34,\frac{99}{100}]$ are also good for $f$. (Near $\frac13$ and $\frac23$ condition (2) of [H1] can fail, because it sees the middle part.) The length $d_n$ is taken for $n=n_k$ in both problems. So every subinterval of these sets of a fixed positive length holds at least $c\log^{10}\nu_k$ good blocks. Off an event of probability $C\nu_k^{-9}$ one of them decouples, for both problems and also after resampling of data elsewhere ([H1, Lemmas 2 and 4]).

**Comparison.** Let $M=[\frac19,\frac89]$, let $Q=[\frac1{18},\frac{17}{18}]$, and let $\mathcal O$ be the data outside $M$. Write $\|X\|_*=(\mathbb E\operatorname{Var}(X\mid\mathcal O))^{1/2}$. This is a seminorm, at most $\|X\|_2$.

1. *$m(g)$ against $\mathcal O$.* Use Efron–Stein for $m(g_k)$ with $M$ as one piece and blocks and gaps in $[0,\frac19]\cup[\frac89,1]$ as the others. If a piece $i\not\subset M$ is resampled, the counts in $[\frac14,\frac34]$ change with probability at most $C\nu_k^{-9}$, because $[\frac19,\frac14]$ and its mirror image hold many good blocks. There $m\le N$. The counts in $[0,\frac14]$ and $[\frac34,1]$ are controlled as in [H1, Lemma 6] by $\sum_je^{-c|i-j|^{1/4}}\sqrt{N_j}$. So these pieces contribute at most $C\nu_k$, and $\|m(g_k)\|_*^2\ge(4^k-C)\nu_k$.
2. *Counts outside $Q$* do not depend on the data in $M$, off an event of probability $C\nu_k^{-9}$, for both problems. So $m(g_k)$ and $m(f)$ may be replaced by their parts $m_Q$ with first observation in $Q$, at a cost $O(1)$ in $\|\cdot\|_*$. (Counts are at most $CN$, $\mathbb EN^2\le Cn_k^2$, and the exceptional event for $f$ has probability at most $Cn_k^{-9}+e^{-c\log^{5/2}\nu_k}$.)
3. *$m_Q(f)=m_Q(g_k)$* off such an event, because common forced knots lie on both sides of $Q$.

So $\operatorname{Var}m(f,n_k)\ge\|m(f)\|_*^2\ge(4^k-C)\nu_k-C2^k\sqrt{\nu_k}\ge c\,2^kn_k$ for large $k$. This contradicts $\operatorname{Var}m(f,n)\le C_fn$. $\blacksquare$

## 10. Attempts on the full statement

**What would give a counterexample.** By Theorem 3 (read backwards) it is enough to find almost flat profiles with $\nu$ observations on $K$ units whose count has a variance much larger than $\nu$. The mean is at most of order $\sqrt{K\nu}$. So the run needs two states with counts that differ by $r\sqrt\nu$, $r\gg1$, and a single random choice between them. The next two facts speak against it.

*Fact 1 (switching is cheap).* At a fixed place $x$ one can change from one chain to another by inserting a knot at $x$ in both. Splits never raise the bias. So the change costs only the noise of two splits, about one unit. (Exact for fixed chains. For chains that depend on the data this is Lemma X of [V], not proved.) So two states can coexist over a long stretch only if their energies agree there up to $O(1)$ on every part of it.

*Fact 2.* For fixed chains a difference in the counts forces a difference in the energies:

**Lemma 9.** Let $\mathcal A,\mathcal B$ be two partitions of an interval of length $T$ into bins of lengths $a_i$, $b_j$, and $\Pi_{\mathcal A},\Pi_{\mathcal B}$ the projections of $L^2$ onto step functions. Then
$$
\Bigl|\sum_i\sqrt{a_i}-\sum_j\sqrt{b_j}\Bigr|\le\sqrt T\,\|\Pi_{\mathcal A}-\Pi_{\mathcal B}\|_{HS}.
$$
For a Brownian path, $\sqrt{\pi/2}\sum\sqrt{a_i}$ is the mean local time of $W$ on the curve through the knots of $\mathcal A$ (constant $f$), and $\sqrt2\,\|\Pi_{\mathcal A}-\Pi_{\mathcal B}\|_{HS}$ is the standard deviation of the difference of the noise energies.

*Proof.* Let $c$ run over the lengths of the nonempty intersections of a bin $a=a(c)$ and a bin $b=b(c)$. Then $\|\Pi_{\mathcal A}-\Pi_{\mathcal B}\|^2=\sum_cc\,\frac{a+b-2c}{ab}$, and $\sum\sqrt{a_i}-\sum\sqrt{b_j}=\sum_cc\,(a^{-1/2}-b^{-1/2})$. By Cauchy and Schwarz the square of the latter is at most $T\sum_cc\,\frac{(a-b)^2}{ab(\sqrt a+\sqrt b)^2}$. Finally $\frac{(a-b)^2}{(\sqrt a+\sqrt b)^2}\le|a-b|\le a+b-2c$, as $c\le\min(a,b)$. The mean local time at zero of a bridge of length $a$ is $\sqrt{\pi a/2}$, and the noise energy is $\|\Pi\,dW\|^2$. $\square$

So states with counts that differ by $r\sqrt\nu$ have energies that fluctuate against each other by about $r$ units. By Fact 1 the minimizer then changes state about $r^2$ times instead of choosing once. This suggests $\operatorname{Var}m\le C\nu$. **It is not a proof**: the optimal chains depend on the data, and a union bound over chains compares $e^{Cr^2}$ chains with probabilities $e^{-cr^2}$, with no control of the constants.

**What failed.**

| Idea | Where it stops |
|---|---|
| Non-crossing chains (Monge inequality) | The bias has the right sign: $\partial_x\partial_y\frac{(y-x)^3}{12}<0$. The noise term $(\Delta W)^2/h$ has no sign. Two optimal curves can cross many times without a common knot |
| Exact coalescence at the natural scale of an oscillating run | If $u_A,u_B$ are two minimizers and $x$ is a knot of $A$ inside a bin of $B$, then $\lvert u_A-u_B\rvert(x)$ is at least the gap between $nF$ and its chord in that bin. This is a condition at many places at once. I found no event of positive probability, uniform in $f$, that breaks it |
| Good stretches do all the decoupling | They stop the influence outside a run. The variance inside one run stays: Efron–Stein needs $\mathbb E\operatorname{Var}(m\mid\text{data outside }Q)\le CnP(Q)$, and by Theorem 3 a uniform bound of this kind cannot be avoided |
| Penalty $\lambda$ per bin: $m^+$ and $m^-$ lie between difference quotients of the concave function $\lambda\mapsto\min(L+\lambda m)$ | The minimum concentrates by a local comparison. For $K$ units, count per unit $\sqrt N$ and $\lambda=s$ natural units this gives, heuristically, $\mathbb E\lvert m-\mathbb Em\rvert\le C\sqrt N(\sqrt K/s+K\omega(s))$, with $\omega$ the modulus of the mean count per unit in the penalty. Order $\sqrt{KN}$ would need $s\approx1$, where $\omega$ is not small |
| Clark–Ocone | Needs the effect of a shift of the past on the mean future count, for all $f$. This is the same coupling question |
| Oscillation on all scales at once, to make the count grow faster than $\sqrt\nu$ within one correlation length | The gain from fine scales adds up over all visits, by a factor $\sqrt2$ per dyadic scale. So the finest active scale pins the curve, and only boundedly many scales act together (heuristic) |

**Simulation.** $f$ is a square wave of small amplitude with $K$ plateaus of $12$ expected observations. $s$ is the bias of one plateau in a long bin, in units of noise. $s$ of order one or below is the critical range. Poisson model. The curve is found by exact dynamic programming over knots at observations and at the jumps of $f$ (knots inside gaps are left out), with bins of at most 60 plateaus (300 in the last row, no limit for $K\le150$). The count is the number of observations at which $W$ jumps across the curve. For $s=0$ this gives $0.403$ $(0.015)$ with $400$ expected observations, against the limit $2-\frac\pi2=0.429$.

| $s$ | $K$ | $(\mathbb Em)^2/n$ | $\operatorname{Var}m/n$ (SE) |
|---:|---:|---:|---:|
| 0.3 | 16 | 5.4 | 0.75 (0.03) |
| 0.3 | 48 | 13.9 | 1.02 (0.04) |
| 0.3 | 150 | 42.6 | 1.16 (0.07) |
| 0.3 | 400 | 112 | 1.17 (0.04) |
| 0.3 | 1200 | 335 | 1.02 (0.06) |
| 0.1 (6 per plateau) | 1200 | 86 | 1.78 (0.17) |

A second run for $s=0.3$, $K=400$ with bins of up to 120 plateaus gave $1.29$ $(0.08)$. At $s=0.3$ the ratio stops growing between $1$ and $1.3$, while the bound of [H1] grows like $(\mathbb Em)^2/n$. **The ratio can be several times $v\approx0.37$.** For smaller $s$ it is larger, and it should tend to a finite constant as $s\to0$ after rescaling of the length by $s^{-2}$ (heuristic, not tested further). So a universal constant, if it exists, is not close to $v$.

## 11. Check: attempts to refute the proofs

| Possible failure | Outcome |
|---|---|
| Lemma 2: a bin from far away on the left, with the same mean as the block | This is why there are two candidate points. A single point does not suffice. The inequality $\max\lvert g\rvert\ge\frac{\theta S}4$ was also tested on 20000 random profiles, with $A\le10$, all left lengths and left means. The smallest value of $\max\lvert g\rvert/(\theta S)$ was $0.47$ |
| Lemma 2: noise of a long left part, $W(l,p)^2/(p-l)$, has a supremum over scales that grows like $\log\log$ | It enters $d$ with the weight $H_2/h$. So a linear guard is enough, and no scale is counted twice |
| Lemma 2: $f$ on the left much larger than on the block (a zero of $f$ at $\alpha$) | Then $V$ is large, but so is $\lvert g\rvert$: $V\le CH_1\lvert g\rvert$ |
| Lemma 2: the bin leaves $U$ on the right | Excluded by Lemma 1. This is the only use of $\log n$ in lengths. It costs $o(n)$, since the top of $U$ has $k$ bounded below and so short units. A jump of $f$ at $\beta$ does not matter |
| Lemma 4: units on the right shrink geometrically, so $\sqrt u$ blocks do not give a long distance | Case (ii). Then the slope has grown by a power of $u$, and the right guard grows with $\varphi$. With a guard linear in the distance the lemma would be false |
| Lemma 4 near a zero of $f$: few observations on one side | $N\ge\log^{20}n$ in every tame block. The points with smaller $N$ carry $\log^Cn$ bins in all |
| Section 6: a long chain of steps without a block | Geometric, as $k$ doubles each time. This fails if $k$ is not monotone. Then runs can be long, and this is the open case |
| $f'\in\{1,2\}$ oscillating on the local scale, where [H1] has no good points | No good points are used for the forced knots, only slopes in $[1,2A]$. Windows are placed on $G$, where $f$ is differentiable, and fill $[0,1]$ up to probability $\epsilon$ as $n\to\infty$ for fixed $f$ |
| Poles of $f'$ at an end of $U$, outside $H^1$, for example $f\sim(1-x)^a$ near $1$ with $0<a\le\frac12$ | $k$ is then unbounded at the top. Used are only $\int_U\lvert f'\rvert\le F$ and (2.1). The top has length $w_n$, and its $\mu_n$ is at most $C_fn^{-1/9}\log^{4/3}n$. Poles of $f'$ at the bottom are impossible, as $k$ is nondecreasing. An interior pole is a point between two sets $U$ |
| Jumps of $f$ | They lie between sets $U$. To the left of a block $f$ is arbitrary in Lemma 2, up to the bound $F$. On the right the bin ends in $U$ by Lemma 1. Windows lie inside the sets $U$ |
| $f$ tends to zero at a jump, so that $f(\alpha)=0$ from inside $U$ and $f>0$ on the other side | The left guard contains $V(J)$, which is large there, and this is allowed by $V\le CH_1\lvert g\rvert$ |
| Bounded variation instead of absolute continuity | Not covered by this proof. With a singular part $\varphi$ is not bounded by $\int k$ from above, so tame blocks need not have slopes in $[1,2A]$ |
| Simulations with $\operatorname{Var}m/n\approx1.1$ against Theorem 1 | No conflict. There $f'$ changes sign on the local scale, and the wave depends on $n$ |
| Theorem 3: the energy of the planted pieces | $\sum2^ke_k<\infty$ by $e_k\le16^{-k}$. For this reason $e\to0$ is needed in the statement |
| Theorem 3: the variance of $m(g_k)$ could come from the shoulders | Step 1. They contribute at most $C\nu_k$ |

**Weakest points.** (a) Lemma 4, case (ii), and the accounting in section 6 have several cases. The referee rederived both. (b) The step from $H^1$ to absolute continuity and Lemma R were proposed by the referee and checked by me. Nobody else has read them. (c) Section 8 is rewritten after the report. The referee has reread it.

## 12. Quoted and open

| Quoted | From |
|---|---|
| Probability of the shape | [V], Lemma 4, and [D], Lemma B |
| Fine intervals and (5), windows and (8), window limit, Efron–Stein scheme, passage to fixed $n$, conditioning on $\mathcal G'$ | [H1], sections 2 to 7 |
| Subdivision for a function of bounded variation | [H], sections 1 and 4 |
| Constant $v$ | [D], Theorem 4 |

[V, Lemma 3] is no longer used here. Lemma F replaces it.

**Open.**

1. $\operatorname{Var}m\sim vn$, and also $\operatorname{Var}m\le C_fn$, for every $f\in H^1[0,1]$ with $f'\neq0$ a.e. By Theorem 3 this contains a uniform bound for the almost flat densities in $\mathcal A_e$. By Theorem 2 it is, for one $f$, the statement that the count on $K_n^c$, a set of vanishing probability, has variance $o(n)$.
2. In particular: $f'=\pm c$ with infinitely many changes of sign, and monotone $f$ with infinitely many alternations of steps and plateaus with unbounded ratios of slopes.
3. The converse of Theorem 3: whether a uniform bound for all almost flat densities would give the statement for all $f$. I did not prove it. The ends of a run are not forced knots, so the bound would be needed for general conditions at the ends.
4. A proof that the convergence in Theorem 1 is really as slow as in the heuristic of section 1. It would need $v\ne2-\frac\pi2$ or a control of third moments.
5. Densities with poles. Tails are treated in section 14.
6. $f'=0$ on a set of positive probability that contains no interval. [cantor-densities.md](cantor-densities.md) has an example with normal limits and, if $v\ne2-\frac\pi2$, no limit of $\operatorname{Var}m/n$.

*Not open any more:* Theorems 1 and 4 with flat intervals and power-like tails allowed. See [normal-limit.md](normal-limit.md).

**Tails and poles (the first plan).** *Tails are now proved in [section 14](#14-infinite-intervals), without condition (12.1). Poles are open.* Let $f$ be a density on $\mathbb R$ with finitely many inflection points. *Tails look easy under one condition.* A tail is convex and decreasing, so $|f'|$ is monotone, and the end at infinity is the bottom of a set $U$ of infinite length. Lemmas 2 and 4 ask nothing on that side. An unbounded bin has height $0$, and Lemma 2 for it needs a few lines: a cut at $p$ gives the part on the block its own height and leaves the rest at $0$.
What changes is the set with $N<\Lambda_n$, because there may be many observations in it. If
$$
\frac{f(x)^2}{|f'(x)|}\ge c\,P(X>x)\quad\text{far out}, \tag{12.1}
$$
then beyond the first point with $N<\Lambda_n$ there are only $\log^Cn$ expected observations, and the rest of the proof should go through. (12.1) holds for normal, exponential and power tails. It fails for slowly varying tails such as $1/(x\log^ax)$, where $P\{N<\Lambda_n\}=o(n^{-1/2})$ would still be enough, that is $a>2$. [variance-tails.md](variance-tails.md) covers all $a>1$ by a second kind of forced knot. *Poles* are harder by one step. At a pole at the end of the interval, with all bins inside it, no bin can cross the top, and (12.1) with the mass next to the pole should again suffice. At a two-sided pole, or a pole at the edge of the support on the line, Lemma 1 has to be replaced, since its noise bound uses $F<\infty$. The three cases in [V, Lemma 5] are a model. I have not done this. *Without a condition like (12.1)* the count in the far tail has to be controlled at the scale of single observations, and that is not a matter of the present tools.

## 13. Changes after the referee report

Numbers are those of the [report](../reviews/variance-all-referee.md). I checked every repair and found no error in them.

| Section | Change | Point |
|---|---|---|
| Title, 1 | Headline for bounded piecewise convex or concave densities. Class $\mathcal K$ without $k$, with absolute continuity in place of $H^1$. $f$ monotone on each $U$ kept as a condition | section 6 |
| 2, 6 | $H^1$ replaced in three places: the top, the bound for $k$ in "Few observations", the windows. In the first $V\le F$ is enough, $V\to0$ is not needed | section 6 |
| 3 | Full proof of the forced knot for slopes in $[1,\Lambda]$, with constants. Order of the constants in section 2 rewritten | 1 |
| 5 | The distance $s$ in the left guard of Lemma 4 | R1 |
| 6 | The point $z_0$ in $T'$, and skipped levels | R2 |
| 6, 7 | Runs of steps in a reflected $U$ belong to the block after the gap | R4 |
| 7 | Tame blocks near the cut $x_0$ counted again. "Only $C_f$ steps" was false | R3 |
| 8 | Lemma R. Good blocks near $x_0$ centred in $G$. $K_n$ chosen first, $\sigma_n^2\to vp$, items 2 and 3 from one identity | section 4, R5 |
| 9 | Good points only in the outer quarters. Proof of $\nu_k\ge16^k$. Range $ne\ge\log^{30}n$ in the table | R6 |
| 1 | Sentence on plateaus. Slow convergence, with proved and heuristic parts separated | section 5 |
| 12 | Open questions, and a paragraph on tails and poles | |

## 14. Infinite intervals

*By an AI agent. Written proof, not in Lean. [Refereed](../reviews/variance-line-referee.md) by a second agent: correct after repairs. The repairs are made here: the exchange for unbounded bins (one sentence was false), bounded pieces longer than 1, and a shorter bound for $k(z_0)$. Another agent reread them and found them correct.*

> **Theorem 4.** Let $I$ be $[0,1]$, $[0,\infty)$ or $\mathbb R$. Let $f$ be a bounded density on $I$ with $\int|x|^\delta f<\infty$ for some $\delta>0$. Let $I$ be a finite union of intervals on each of which $f$ is convex or concave, and let $f$ be constant on no interval on which $f>0$. Then, with the same $v$ as in Theorem 1,
> $$\operatorname{Var}m^\pm\sim v\,n,\qquad\frac{m^\pm-\mathbb Em^\pm}{\sqrt n}\Rightarrow N(0,v).$$

The bins partition $I$. An unbounded bin has height $0$ and may hold observations, as in [H1, section 7]. Both statements hold for fixed $n$ and in the Poisson model. The normal, logistic, exponential, Laplace, Cauchy, Student, lognormal and Pareto densities are covered, and all bounded Beta and Gamma densities except the uniform. The bins may partition the support of $f$ or a larger interval. Condition (12.1) is not needed.

**The tails.** An unbounded piece at $-\infty$ is convex, and $f$ is increasing there with $f\to0$. (A concave function that is positive on a half-line and integrable does not exist.) So $U=(-\infty,\beta)$, $f$ increasing, $k=f'$ nondecreasing and positive, $A=1$. It is positive because $f'(y)=0$ would give $f\le0$ to the left of $y$, by convexity and $f\to0$. The case $+\infty$ is the reflection. All other pieces are as in Theorem 1. So in the direction in which $k$ increases the infinite end is always the left end. The right guards and the runs of shrinking steps go towards the finite end.

**Intervals with $f=0$** hold no observations and no bins are charged to them, so they join the gaps. Lemma 1 at a top next to such an interval compares two means inside $U$, and Lemma 2 allows any $f$ to the left of the block.

*Proof.* This is the proof of Theorem 1′ with $\alpha=-\infty$ allowed when $f$ is increasing on $U$. I go through the places where $\alpha>-\infty$ or the bounded interval was used.

*Section 2.* The left guard is asked for all intervals $J\subset I$ with right end $y$. (2.1) holds, as $f\le F$. In Lemma 1 the noise of a bounded part of length $h\ge w_n/4$ is at most $C(nP\log n+\log^2n)/h\le C(nF\log n+w_n^{-1}\log^2n)$, also if $h$ is large.

*Unbounded bins (Lemmas 1 and 2).* **Off $\Xi$, every unbounded bin $B$ of every limiting minimizer has $nP(B)\le C_0\log n$.** If not, there is a bounded interval $J\subset B$ with $nP(J)\ge C_0\log n$. If $B$ has a finite end, enlarge $J$ up to this end. $J$ is still bounded. Off $\Xi$, $|W(J)|<nP(J)$ if $C_0$ is large, so $0<N(J)<2nP(J)$. Give $J$ its own height $\frac{N(J)}{n|J|}$ and leave $0$ on the rest of $B$, which is one unbounded bin, or two if $B=\mathbb R$. The loss changes by
$$\frac{N(J)}{n|J|}\Bigl(\frac{N(J)}n-2P(J)\Bigr)<0 .$$
So $B$ was not a bin of a limiting minimizer.
For Lemma 1 take $J=[\beta-w_n,\beta]$. If $f$ increases on $U$, $P(J)\ge c_fw_n$. If it decreases, $f(y)\ge k_1(\beta-y)$ near $\beta$ and $P(J)\ge c_fw_n^2$. In both cases $nP(J)\ge c_fn^{1/3}\log^2n$. For Lemma 2 take the part of $I$ within $\frac R4$ units of $x'$ on the side where $I$ is longer. It has $nP(J)\ge cN(y)\ge c\Lambda_n$. So Lemmas 1 and 2 hold for unbounded bins, and Lemma 3 follows as before.

*Section 5.* Nothing changes. A violation of the left guard beyond $I_{j-q}$ is an event for the process on a half-line, and the bound $Ce^{-cs}$ for it does not use the length of the half-line.

*Section 6, few observations.* If $U$ is bounded, $f$ increasing and $f(\alpha)=0$, the bounds in section 6 become $f\ge\frac4{n|U|}$ and $k\ge\frac4{An|U|^2}$, and the number of levels is still at most $C\log n$ for $n\ge n_0(f)$. Only the case $f$ increasing, $f(-\infty)=0$ is new. Let $nP(-\infty,z_0]=4$. What was used of $\alpha$ is that $k$ and $f$ take at most $C\log n$ dyadic values on $[z_0,\beta-w_n]$. The upper bounds are $f\le F$ and $k\le F/w_n$. The lower bounds are now $f(z_0)\ge n^{-C}$ and $k(z_0)\ge n^{-C}$ for $n\ge n_0(f)$, with $C$ depending on $\delta$:

* By Markov's inequality $P(-\infty,-M]\le\frac1n$ for $M=C_fn^{1/\delta}$. So $\frac3n\le\int_{-M}^{z_0}f\le f(z_0)\,(M+|z_0|)$, and $z_0\ge-M$. So $f(z_0)\ge n^{-C}$.
* At $z_0$ the bound $f(z_0-u)\ge f(z_0)-k(z_0)u$ holds for $0\le u\le f(z_0)/k(z_0)$. So $\frac4n=P(-\infty,z_0]\ge\frac{f(z_0)^2}{2k(z_0)}$, and $k(z_0)\ge\frac n8f(z_0)^2\ge n^{-C}$.

The rest of the claim is unchanged. The second bullet also says $nf(z_0)^2/k(z_0)\le8$, so $z_0$ is not the right end of a component. The part of $A_j\cap T'$ with $2^i\le f<2^{i+1}$ has length at most $2^{i-j}$, since $f'\ge2^j$ there. The interval $(-\infty,z_0]$ holds a Poisson number of observations with mean $4$. So the count on $T'$ has norm at most $\log^{C'}n$, with $C'$ depending on $\delta$.

*What this says about a tail.* The points with $N<\Lambda_n$ have together probability at most $\log^{C'}n/n$. This is where convexity is used in place of (12.1).

*Section 6, rest, and section 7.* The cells start to the right of $z_0$, where the set $U$ is bounded. $G$ is compact, and on a compact set $N\to\infty$, so windows miss $T'$ for large $n$. The errors in Lemma 5 use $m\le N$ and at most $Cn$ pieces, which hold. The cut at $x_0$ for fixed $n$ is local. $\blacksquare$

**What the moment does.** It enters only through the number of dyadic levels, and it can be weakened (referee, finding 4). On $T'$ both $f$ and $k$ are nondecreasing, so the number of dyadic pairs $(i,j)$ that occur is at most the sum of the numbers of levels, not their product. If $\mathbb E\log^p(1+|X|)<\infty$ with $p>2$, this sum is $O(n^{1/p})=o(\sqrt n)$ up to logarithms, and the proof goes through. I do not know whether the theorem needs any condition at all. For the heavier tails $1/(x\log^ax)$ use [variance-tails.md](variance-tails.md).
