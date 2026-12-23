# Is $\operatorname{Var}m\sim vn$ for every density in $H^1[0,1]$?

Continues [variance-h1.md](variance-h1.md) = [H1] and [variance-general.md](variance-general.md) = [V]. Also used: [variance-clt.md](variance-clt.md) = [D], [compact-h1-counts.md](compact-h1-counts.md) = [H].

**Status.** The question is **not decided**. No counterexample was found, and no proof for all of $H^1$. New written proofs, not in Lean. A second agent has [refereed them](../reviews/variance-all-referee.md): the theorems are correct, and the text is being repaired:

| | Statement | Status |
|---|---|---|
| **Theorem 1** | $\operatorname{Var}m\sim vn$ and the normal limit for every $f\in H^1[0,1]$ with finitely many inflection points and $f'\ne0$ a.e., and for a larger class | proved, given [V] and [H1] |
| **Theorem 2** | For every density: the limit theorem holds for the count on sets $K_n$ with $P(K_n)\to P(\mathcal D)$, and every limit law of the full count has the factor $N(0,vP(\mathcal D))$. The target holds exactly if the count on the remaining set varies by $o(\sqrt n)$ | proved, given [H1] |
| **Theorem 3** | If $\operatorname{Var}m=O(n)$ for every single $f\in H^1$ with $f'\neq0$ a.e., then the bound is uniform over all almost flat densities with sloping ends | proved, given [H1] |
| **Lemma 9** | For chains fixed in advance, a difference of mean counts is paid for by a difference of energies | proved |
| Target for all $f\in H^1[0,1]$ | also $\operatorname{Var}m\le C_fn$ | **open**, simulations suggest that it is true |

## 1. Results

$m=m^\pm$, $v$, "first observation" and the Poisson model are as in [H1]. All statements hold for fixed $n$ and in the Poisson model, unless one model is named.

**Class $\mathcal K$.** $f$ is a density in $H^1[0,1]$, and $[0,1]$ is a finite union of closed intervals $U$ with disjoint interiors, such that on each $U$

* $f$ is monotone,
* there are a monotone function $k:U^\circ\to(0,\infty)$ and a number $A\ge1$ with $k\le|f'|\le A\,k$ almost everywhere.

**Theorem 1.** For $f\in\mathcal K$
$$
\operatorname{Var}m^\pm\sim v\,n,\qquad\frac{m^\pm-\mathbb Em^\pm}{\sqrt n}\Rightarrow N(0,v).
$$

*Which densities.*

* **Finitely many inflection points**: $[0,1]$ is a finite union of intervals on which $f$ is convex or concave, and $f'\neq0$ a.e. Cut also at the sign changes of $f'$ and take $k=|f'|$, $A=1$. Nothing is asked of the rate at which $f'$ tends to zero or to infinity. So $f'\sim e^{-1/|x|}$, or $f'$ a step function with infinitely many monotone steps of any size, is allowed. $f$ may have zeros.
* **Finitely many turning points and $c\le|f'|\le C$**: take $k=c$. $f'$ may be any measurable function with these bounds. It may oscillate on the local scale for a sequence of $n$, as long as it keeps its sign on each $U$.

Theorem 2 of [H1] covers neither class: condition (R) there asks that $f$ is nearly affine on the local scale.
*Not covered:* infinitely many sign changes on the local scale, and monotone $f$ with infinitely many alternations of steps and plateaus.

**Theorem 2 (every density on $\mathbb R$).** Let $\mathcal D$ be the set of [H1, Theorem 1], and $p=P(\mathcal D)>0$. ($p=1$ if $f\in H^1[0,1]$ and $f'\ne0$ a.e.) There are finite unions of intervals $K_n$, not random, with $\lim P(K_n)=p$, such that with $m(K_n)$ the number of bins with first observation in $K_n$:

1. $\operatorname{Var}m(K_n)\sim v\,p\,n$ and $(m(K_n)-\mathbb Em(K_n))/\sqrt n\Rightarrow N(0,vp)$.
2. For all numbers $b_n$, every limit law of $(m-b_n)/\sqrt n$ along a subsequence, on $[-\infty,\infty]$, is $N(0,vp)*\nu$ with a probability $\nu$ on $[-\infty,\infty]$. So for every $r$
$$
\limsup_n\sup_x\Pr\bigl(|m-x|\le r\sqrt n\bigr)\le\Pr\bigl(|N(0,vp)|\le r\bigr).
$$
3. $(m-b_n)/\sqrt n\Rightarrow N(0,vp)$ for some $b_n$ if and only if $(m(K_n^c)-b_n')/\sqrt n\to0$ in probability for some $b'_n$. And $\operatorname{Var}m\sim vpn$ if and only if $\operatorname{Var}m(K_n^c)=o(n)$.

**What is lost.** For $f\in H^1[0,1]$ with $f'\neq0$ a.e. the set $K_n^c$ has probability tending to zero. Only the count there is not controlled. Known is $\mathbb E\,m(K_n^c)=o(n^{2/3})$, not that it varies by $o(\sqrt n)$.

**Theorem 3 (uniform boundedness).** For $0<e\le\frac1{16}$ let $\mathcal A_e$ be the set of densities $g\in H^1[0,1]$ with $g'\ne0$ a.e., $\int g'^2\le e$, and $g'$ constant and equal to $\pm\sqrt e$ on $[0,\frac13]$ and on $[\frac23,1]$. Suppose that in the Poisson model $\operatorname{Var}m^+\le C_fn$ for $n\ge1$, for every density $f\in H^1[0,1]$ with $f'\ne0$ a.e. Then there are $C$ and $e_0>0$ with
$$
\operatorname{Var}m^+(g,n)\le C\,n\qquad\text{for all }e\le e_0,\ g\in\mathcal A_e,\ n\text{ with }ne\ge\log^{30}n .
$$
The same holds for $m^-$.

So "for each $f$ separately" is no easier than a uniform bound for almost flat profiles of any shape in the middle. Arguments that use that $f$ is fixed while $n\to\infty$ cannot decide the target alone.

## 2. Proof of Theorem 1: set-up

**Conventions.** As in [H1, section 2]. $F=\sup f$, $E=\int f'^2$. $U=(\alpha,\beta)$ is one interval of the class. By reflection $k$ is nondecreasing on $U$, right-continuous. $f>0$ on $U$, since $f$ is strictly monotone there. Constants $C,c$ and the constants below depend on $A$ and the number of intervals $U$ only. $C_f$ depends on $f$. For $y\in U$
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

* there is an observation $\tau$ in the central interval of length $\frac14$ with the shape property of [V, Lemma 3] for slopes between $1$ and $2A$, and $|W-W(\tau-)|\le B_0$ on $I$,
* *left guard*: $|W(J)|\le B_1+\kappa(|J|+V(J))$ for every interval $J\subset[0,1]$ with right end $y$,
* *right guard*: $|W(J)|\le B_1+\kappa\int_J\varphi$ for every interval $J\subset U$ whose left end is the right end $e_r$ of $I$.

**Nothing about $f$ to the left of $I$ is assumed, and no distance $\log n$ occurs.** The left guard allows more if $f$ is larger there. The right guard allows more if $f'$ grows. These are the two new points against [V] and [H1].

*[V, Lemma 3] for slopes in $[1,\Lambda]$.* This is the remark after its proof, which I checked. The bias of a bin lies between $\frac{h^3}{12}$ and $\Lambda^2\frac{h^3}{12}$, and (3) there needs the lower slope only. Case 1 is unchanged. In Case 2 $\frac13$ becomes $C\Lambda^2$, which gives $M(\Lambda)$. The errors proportional to $a_*$ get the factor $\Lambda^2$, which gives $C_1(\Lambda)$. Then $\rho,\gamma$ are chosen. The probability [V, Lemma 4] does not involve the slope. So $B_0=M+2+\frac{3R}8$ with $M=M(A)$, and $R$ is still free.

*Order of the constants:* $\kappa$; $M,C_1$; $B_1$; $R$; $B_0$; $\rho,\gamma$; $p_0$; $n_0$.

**Top of $U$.** Let $w_n=n^{-1/3}\log n$, and $\Xi$ the event that $W(J)^2\le C(nP(J)\log n+\log^2n)$ fails for some interval $J$ (here $W$ is not scaled). $\Pr(\Xi)\le Cn^{-9}$ in both models [V, (5)].

**Lemma 1.** For $n\ge n_0(f)$, off $\Xi$, no bin of a limiting minimizer contains $[\beta-w_n,\beta]$.

*Proof.* $k\ge k_1>0$ on $[\beta-w_n,\beta]$ for large $n$. Insert the points $\beta-\frac j4w_n$, $j=1,2,3$. The means of $f$ on the two middle parts differ by at least $k_1w_n/4$. So the bias falls by at least $cn^2w_nk_1^2w_n^2=c_fn\log^3n$. All four new parts have length at least $w_n/4$. So their noise is at most $C(nF\log n+w_n^{-1}\log^2n)\le C_fn\log n$. $\square$

## 3. The split lemma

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

*Proof.* If no knot lies in $[\tau+2,\tau+R]$, Lemma 2 applies with $x'=\tau+\frac R2$. If none lies in $[\tau-R,\tau-2]$, take $x'=\tau-\frac R2$. Both are excluded, so [V, Lemma 3] applies. If the problem lives on an interval, its bins stay inside, and guards are only removed. $\square$

## 4. Rows of tame blocks

**Lemma 4.** Poisson model, $n\ge n_0(f)$. Let $I_1,\dots,I_u$ be disjoint tame blocks in one $U$, all in $[\alpha,\beta-w_n]$, with anything between them. The probability that $S_I$ fails for all of them is at most $Ce^{-cu^{1/8}}+Cn^{-20}$. The same holds for "$S_I$ holds for the data and for the data with one other independent piece resampled".

*Proof.* Order them from left to right. Let $y_j,\ell_j,N_j,f_j,k_j$ belong to $I_j$, and $q=\lceil\sqrt u\,\rceil$. For $q<j\le u-q$ let $S_j'$ be $S_{I_j}$ with $\frac12B_1$ in the guards, required only for intervals $J$ in the hull of $I_{j-q},\dots,I_{j+q}$.

*$\Pr(S'_j)\ge p_0$.* The shape has probability at least $2p_0$ [V, Lemma 4]. The guards are independent of it. They fail with small probability if $B_1$ is large: in the time $V$ the process $W$ is a centered Poisson process with variance one per unit of time and jumps $\varepsilon=N_j^{-1/2}$, so $\Pr(\exists v:|W_v|\ge b+\mu v)\le2e^{-c\mu b}$ whenever $\mu\varepsilon\le1$. For the right guard use $V(J)\le|J|+\int_J\varphi\le2\int_J\varphi$, as $\varphi\ge1$ there.

*Left guard beyond $I_{j-q}$.* There $|J|\ge s$, with $s$ the distance from $y_j$ to $I_{j-q}$ in units of $I_j$. A violation needs $|W_v|\ge\kappa(s+v)/2$ for some $v$, or it occurs before. Its probability is at most $Ce^{-cs}$. Now $\ell_i/\ell_j\ge(f_i/f_j)^{1/3}$ for $i<j$, since $k_i\le k_j$. If $f$ decreases on $U$, this is at least 1. If $f$ increases, $f\ge f_j(1-At/\sqrt{N_j})$ at distance $t$ to the left, so $f_i\ge\frac12f_j$ up to $t=\sqrt{N_j}/(2A)$. Hence $s\ge c\min(q,\sqrt{N_j})$.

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

## 5. Which part of $[0,1]$ consists of tame blocks

Lemma 4 has no logarithmic loss. The price is counted here. Fine intervals and the bound (5) are those of [H1, section 2]: the count in a union of fine intervals of probabilities $q_i$ has $L^3$ norm at most $C\sum_i(1+\sqrt{nq_i})$.

*A cell of tame type is cheap:* if $J=[y,y']\subset U$, $|J|\le C\ell(y)$, $k\le2k(y)$ on $J$, $N(y)\ge\Lambda_n$, then $J$ is a union of $C$ fine intervals and $\|m_J\|_3\le C\sqrt{N(y)}$.

**Three exceptional pieces of $U$.** Each has a count with $L^3$ norm $o(\sqrt n)$.

*Top* $[\beta-w_n,\beta]$. By [H1, (3)] $\mu_n\le C[P+F^{2/3}(nw_n^5E)^{1/3}]\to0$.

*Bottom, if $f(\alpha)>0$* or $f$ is decreasing: $[\alpha,y_0]$ with $y_0=\inf\{y:\ell(y)\le y-\alpha\}$. Let $\lambda_0=y_0-\alpha$. As $\ell(y)\to0$ for each fixed $y$, $\lambda_0\to0$. By the definition $k^2\le f/(n\lambda_0^3)$ just before $y_0$, so $\operatorname{osc}(f)^2\le CF/(n\lambda_0)$ on this piece. Since $k$ is bounded near $\alpha$, $\lambda_0\ge c_fn^{-1/3}$, and $f$ varies by at most a factor 2 for large $n$. So the piece is a union of $C$ fine intervals, with count of norm at most $C(1+\sqrt{nF\lambda_0})=o(\sqrt n)$.
The next cell starts at $y_0$ with $N(y_0)\le nF\lambda_0=o(n)$.

*Few observations.* **Claim:** the points of $[\alpha,\beta-w_n]$ with $N(y)<\Lambda_n$ are contained in a set $T'$ that is empty for large $n$ if $f(\alpha)>0$ or $f$ decreases, and otherwise has at most $C\log n$ components, a count of norm at most $\log^Cn$, and $N\le2\Lambda_n$ at the right end of each component.

*Proof.* $k(y)^2(\beta-y)\le E$, so $k\le C_fn^{1/6}$ on $[\alpha,\beta-w_n]$.

* $f$ increasing, $f(\alpha)>0$: $N^{3/2}\ge c_fn^{5/6}$.
* $f$ decreasing: $f(y)\ge k(y)(\beta-y)$. In the left half of $U$, $f$ is bounded below and $k$ above. In the right half $k\ge k_1$ and $N^{3/2}\ge nk(y)w_n^2\ge c_fn^{1/3}\log^2n$.
* $f$ increasing, $f(\alpha)=0$: let $nP[\alpha,z_0]=4$. Right of $z_0$, $f\ge\frac4n$. Also $f(y)\le Ak(y)(y-\alpha)$, so $k\ge\frac cn$. So there are at most $C\log n$ levels $A_j=\{2^j\le k<2^{j+1}\}$, each an interval. Let $f_j=(2^{j+1}\Lambda_n^{3/2}/n)^{1/2}$ and $T'=[\alpha,z_0]\cup\bigcup_j\{y\in A_j:f(y)<f_j\}$. It contains all points with $nf^2/k<\Lambda_n^{3/2}$. In $A_j$ it is an initial interval, and if it is all of $A_j$, it continues in $A_{j+1}$, since $f_{j+1}>f_j$. So a component ends where $f=f_j$, and there $N^{3/2}\le2\Lambda_n^{3/2}$.
  On the part of $A_j\cap T'$ with $2^i\le f<2^{i+1}$ (at most $C\log n$ values of $i$) intervals of length $c(2^i/(n4^j))^{1/3}$ are fine. The part has length at most $2^{i-j}$, because $f'\ge2^j$. So at most $C(1+\sqrt{\Lambda_n})$ of them suffice, each with at most $C\Lambda_n$ expected observations. Sum over $i,j$. $\square$

**Greedy cells.** Let $[c,c')$ be an interval in the rest of $U$. Start at $y=c$ and repeat: if $e(y)=y+(2R+4)\ell(y)\le c'$ and $k\le2k(y)$ on $[y,e(y)]$, take this tame block and go to $e(y)$. Otherwise take the *step* $[y,y')$, $y'=\min(c',\inf\{x>y:k(x)>2k(y)\})\le e(y)$, and go to $y'$. $k$ is bounded on $[c,c')$, so this ends.
Steps are cheap cells. **Consecutive steps shrink geometrically**: at the next step $k$ is at least twice as large and $f$ at most 1.1 times, so $\ell$ and $N$ fall by a factor at most $0.75$. So a run of steps that starts at $y$ has a count of norm at most $C\sqrt{N(y)}$. This is the place where monotonicity of $k$ is used. It replaces condition (R).
If a tame block $[y^-,y]$ precedes the run, $N(y)\le2N(y^-)$.

**Windows.** Take $G$ and the windows $I_a$ of [H1, section 4], with $G\subset\bigcup U^\circ$ compact. For large $n$ all windows lie inside the sets $U$ and miss the exceptional pieces, which shrink to the ends of $U$ (in $T'$ and near $y_0$ either $f\to0$ or $k\to0$ or the distance to an end tends to zero). In a window $k$ is monotone and $|f'|=(1+o(1))|f'(x_a)|$ on $G$, which fills it up to a fraction $o(1)$. So $k$ lies between $(1-o(1))|f'(x_a)|/A$ and $(1+o(1))|f'(x_a)|$, except within $o(1)$ units of the ends.
Cut off end zones of one unit, and run the greedy rule between them. $k$ can double at most $C$ times. So for $L\ge L_0(A)$ a window contains at least $cL$ tame blocks, and at most $C$ steps. All its cells have counts of norm at most $C\sqrt{N_a}$. A run of steps that starts at the right end of a window has norm at most $C\sqrt{N_a}$, since there $k\ge c|f'(x_a)|$.

**Pieces.** The *pieces* are all tame blocks, inside and outside the windows, and the *gaps* between consecutive blocks. In every gap $\Gamma$, with $j$ the block before it,
$$
M_\Gamma=\|m_\Gamma\|_3\le C\sqrt{N_j}+(\text{exceptional pieces in }\Gamma\text{ and runs that start at them}).
$$
The second term is present for boundedly many gaps in each $U$ and those near $T'$, and the sum of all second terms is $o(\sqrt n)$. If $\Gamma$ meets a window $I_a$ (its end zones, or a run that starts at its right end), add $C\sqrt{N_a}$.

## 6. Proof of Theorem 1: end

Let $\hat m_a$ be the count of the window problem, and $T=m-\sum_a\hat m_a$.

**Lemma 5.** Poisson model. $\displaystyle\operatorname{Var}T\le Cn\Bigl[P\bigl([0,1]\setminus\textstyle\bigcup I_a\bigr)+\frac1L\Bigr]+o(n)$, with $C$ depending on $A$ and the number of intervals $U$ only.

*Proof.* This is the proof of [H1, Lemma 6], with Lemmas 3 and 4 in place of Lemmas 2 and 4 there. For a piece $j$ in a window with $h_j$ blocks between it and the nearer end of the window, $\Pr(m_j\ne\hat m_j)\le Ce^{-ch_j^{1/8}}+Cn^{-9}$. If piece $i$ is resampled, $m_j$ changes with probability at most $Ce^{-c|i-j|^{1/8}}+Cn^{-9}$, where $|i-j|$ is the number of blocks strictly between. By Hölder
$$
\|T-T^{(i)}\|_2\le C\sum_je^{-c'|i-j|^{1/8}}\kappa_j+\text{error},\qquad\kappa_j=M_j\text{ outside},\quad\kappa_j=\sqrt{N_a}\,e^{-c'h_j^{1/8}}\text{ in }I_a .
$$
The errors contribute $O(1)$ in total, since $m\le N$ and there are at most $Cn$ pieces. Square, use Cauchy and Schwarz, and sum over $i$. There are at most $C$ pieces $i$ with a given $|i-j|$ on each side, so $\operatorname{Var}T\le C\sum_j\kappa_j^2+C$.
Windows give $C\sum_aN_a\le Cn/L$ [H1, (8)]. Blocks outside give $C\sum N_j\le Cn P([0,1]\setminus\bigcup I_a)$, since a tame block has $nP(I_j)\ge cN_j$. Each block or window is charged by a bounded number of gaps. The exceptional pieces give $o(n)$. $\square$

*End.* Now [H1, section 6] applies with this $T$ in place of the $T$ there. It uses [H1, Lemma 5] on the windows, which concerns the windows alone. For fixed $n$ it cuts at a point $x_0\in G$. Near $x_0$, $f$ and $k$ are bounded above and below, so the units are of order $n^{-1/3}$ and there are only $C_f$ steps. So within $n^{-1/3}\log^{30}n$ of $x_0$ there are at least $\log^{25}n$ tame blocks on each side, and one of them decouples off an event of probability $Cn^{-9}$. The counts in this range have norm $n^{1/3}\log^Cn$. Let $n\to\infty$, then $L\to\infty$ and $G\uparrow$. $\blacksquare$

## 7. Proof of Theorem 2

Notation of [H1, sections 4 and 7]. For fixed $G,L$ let $K=\bigcup_aI_a$. At the end $L=L_n\to\infty$ and $G=G_n\uparrow$ slowly. This defines $K_n$, and $P(K_n)\to p$.

**Item 1.** $m(K)=\sum_a\hat m_a+T_K$ with $T_K=\sum_{j\text{ in windows}}(m_j-\hat m_j)$. Use Efron–Stein with these pieces: the blocks in windows, and the gaps between consecutive ones, **whatever they contain**. Only counts in windows are compared. [H1, Lemmas 2 and 4] hold for the row of all window blocks for any density, since all these points are good [H1, sections 4 and 7]. (Lemma 3 there uses only (2) at two good points.) So as in [H1, Lemma 6] $\operatorname{Var}T_K\le C\sum_aN_a+C\le Cn/L+C$.
The passage to fixed $n$ and the limit law of $\sum_a\hat m_a$, with variance $\frac{v_L}LP(K)n$, are in [H1, section 6]. The first uses only counts in window blocks near $x_0$ here. Let $L\to\infty$, $G\uparrow$.

**Item 2.** By [H1, section 7], off $\Xi$ $m=\tilde m=Z+\sum_{a\text{ kept}}X_a$, where $Z$ is $\mathcal G'$-measurable and the $X_a$ are conditionally independent given $\mathcal G'$, with variances $V_a$ and
$$
\mathbb E\sum_{a\text{ kept}}V_a\ge(1-\epsilon)\,vp\,n,\qquad\epsilon=\epsilon(L,G)\to0,\quad n\ge n_0(L,G).
$$
*In probability.* $\mathbf 1_{\text{kept}}V_a$ is a function of the data within $O_G(n^{-1/3}\log n)$ of $I_a$, and has second moment at most $C_LN_a^2$. So in the Poisson model $\operatorname{Var}\sum\mathbf1_{\text{kept}}V_a\le C_{L,G}\log n\cdot n^{1/3}\cdot n^{4/3}=o(n^2)$. For fixed $n$ split the windows into two groups with data of probability at most $1-c$ each. So $\sigma_n^2=\frac1n\sum_{\rm kept}V_a\ge(1-2\epsilon)vp$ with probability tending to one.
*Normal limit given $\mathcal G'$.* $\mathbb E\sum\mathbb E[|X_a-\mathbb E(X_a|\mathcal G')|^3\mid\mathcal G']\le C_Ln^{1/3}n=o(n^{3/2})$. So with $Y_n=n^{-1/2}(\mathbb E[\tilde m\mid\mathcal G']-b_n)$, uniformly for bounded $t$,
$$
\mathbb E\bigl[e^{it(\tilde m-b_n)/\sqrt n}\mid\mathcal G'\bigr]=e^{itY_n}e^{-t^2\sigma_n^2/2}+o_P(1).
$$
Put $\sigma_0^2=(1-2\epsilon)vp$ and split the normal law with variance $\sigma_n^2$ into $N(0,\sigma_0^2)$ and an independent rest. So a limit law of $(m-b_n)/\sqrt n$ is $N(0,\sigma_0^2)*\nu_\epsilon$ on $[-\infty,\infty]$. This holds for every $\epsilon$. Take a limit point $\nu$ of $\nu_\epsilon$. The bound follows because $\Pr(|N(0,vp)-x|\le r)$ is largest at $x=0$, and by compactness.

**Item 3.** The count $m(K^c)$ of bins outside the windows is $\mathcal G'$-measurable off $\Xi$, because the $X_a$ count inside $I_a$. Hence off $\Xi$
$$
m(K^c)=\mathbb E[\tilde m\mid\mathcal G']-R_n,\qquad R_n=\mathbb E[\tilde m(K)\mid\mathcal G'],\qquad\operatorname{Var}R_n\le\operatorname{Var}\tilde m(K)-\mathbb E\sum_{\rm kept}V_a\le3\epsilon\,vp\,n+o(n) \tag{1}
$$
by item 1, for $L$ large.
*If $(m-b_n)/\sqrt n\Rightarrow N(0,vp)$*: then $\nu_\epsilon=N(0,2\epsilon vp)$, by division of characteristic functions. $\nu_\epsilon$ is the limit of the law of $Y_n+\xi_n$ with $\xi_n$ symmetric given $\mathcal G'$. So $\Pr(|Y_n|\ge\delta)\le2\Pr(|Y_n+\xi_n|\ge\delta)+o(1)\le2\Pr(|N(0,2\epsilon vp)|\ge\delta)+o(1)$. With (1) and $\epsilon\to0$ along $K_n$, $m(K_n^c)$ is concentrated on the scale $\sqrt n$. The converse follows from item 1.
*Variances.* If $\operatorname{Var}m\sim vpn$, then $\operatorname{Var}\mathbb E[\tilde m\mid\mathcal G']\le\operatorname{Var}m-\mathbb E\sum V_a+o(n)\le3\epsilon vpn$, and (1) gives $\operatorname{Var}m(K_n^c)=o(n)$. (The event $\Xi$ has probability $O(n^{-9})$ and counts are at most $CN$.) The converse follows from item 1 and the triangle inequality. $\blacksquare$

## 8. Proof of Theorem 3

Suppose the conclusion is false. Then for every $k$ there are $e_k\le16^{-k}$, $g_k\in\mathcal A_{e_k}$ and $\nu_k$ with $\nu_ke_k\ge\log^{30}\nu_k$ and $\operatorname{Var}m(g_k,\nu_k)\ge4^k\nu_k$. ($\nu_k$ is the sample size.) Note $\nu_k\ge16^k$.

**The density.** Let $J_k$ be the middle half of $[2^{-k},2^{1-k}]$. Let $f=c_0\,g_k$, transported affinely, on $J_k$, and let $f$ interpolate linearly between the $J_k$ (with a small tent where the two values are equal). Since $g_k$ has mean one, $|g_k-1|\le\sqrt{e_k}\le4^{-k}$. So the energy of $f$ between $J_k$ and $J_{k+1}$ is at most $C2^k16^{-k}$, and on $J_k$ at most $C2^ke_k$. So $f\in H^1[0,1]$, and $f'\ne0$ a.e.
Let $n_k=\nu_k/(c_0|J_k|)\asymp2^k\nu_k\le C\nu_k^2$. The data of $f$ in $J_k$ for $n=n_k$ have the law of the data of $g_k$ for $\nu_k$, and all costs of bins in $J_k$ agree up to one common factor.

**Shoulders.** Use the coordinate of $g_k$ on $J_k$. On the outer thirds $g_k$ is affine with slope $\pm\sqrt{e_k}$. The local unit is about $(\nu_ke_k)^{-1/3}\le\log^{-10}\nu_k$, and $N\ge c\nu_k^{2/3}$. As $\log n_k\le C\log\nu_k$, all points of the outer thirds are good in the sense of [H1] for $g_k$ (at distance $C\ell$ from the ends), and at distance at least $\frac1{100}$ from the ends of the thirds also for $f$. So every subinterval of a fixed positive length holds at least $c\log^{10}\nu_k$ good blocks. Off an event of probability $C\nu_k^{-9}$ one of them decouples, for both problems and also after resampling of data elsewhere ([H1, Lemmas 2 and 4]).

**Comparison.** Let $M=[\frac19,\frac89]$, let $Q=[\frac1{18},\frac{17}{18}]$, and let $\mathcal O$ be the data outside $M$. Write $\|X\|_*=(\mathbb E\operatorname{Var}(X\mid\mathcal O))^{1/2}$. This is a seminorm, at most $\|X\|_2$.

1. *$m(g)$ against $\mathcal O$.* Use Efron–Stein for $m(g_k)$ with $M$ as one piece and blocks and gaps in $[0,\frac19]\cup[\frac89,1]$ as the others. If a piece $i\not\subset M$ is resampled, the counts in $[\frac13,\frac23]$ change with probability at most $C\nu_k^{-9}$, and $m\le N$. The counts in the thirds are controlled as in [H1, Lemma 6] by $\sum_je^{-c|i-j|^{1/4}}\sqrt{N_j}$. So these pieces contribute at most $C\nu_k$, and $\|m(g_k)\|_*^2\ge(4^k-C)\nu_k$.
2. *Counts outside $Q$* do not depend on the data in $M$, off an event of probability $C\nu_k^{-9}$, for both problems. So $m(g_k)$ and $m(f)$ may be replaced by their parts $m_Q$ with first observation in $Q$, at a cost $O(1)$ in $\|\cdot\|_*$. (Counts are at most $CN$, $\mathbb EN^2\le Cn_k^2$, and the exceptional event for $f$ has probability at most $Cn_k^{-9}+e^{-c\log^{5/2}\nu_k}$.)
3. *$m_Q(f)=m_Q(g_k)$* off such an event, because common forced knots lie on both sides of $Q$.

So $\operatorname{Var}m(f,n_k)\ge\|m(f)\|_*^2\ge(4^k-C)\nu_k-C2^k\sqrt{\nu_k}\ge c\,2^kn_k$ for large $k$. This contradicts $\operatorname{Var}m(f,n)\le C_fn$. $\blacksquare$

## 9. Attempts on the full statement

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

## 10. Check: attempts to refute the proofs

| Possible failure | Outcome |
|---|---|
| Lemma 2: a bin from far away on the left, with the same mean as the block | This is why there are two candidate points. A single point does not suffice. The inequality $\max\lvert g\rvert\ge\frac{\theta S}4$ was also tested on 20000 random profiles, with $A\le10$, all left lengths and left means. The smallest value of $\max\lvert g\rvert/(\theta S)$ was $0.47$ |
| Lemma 2: noise of a long left part, $W(l,p)^2/(p-l)$, has a supremum over scales that grows like $\log\log$ | It enters $d$ with the weight $H_2/h$. So a linear guard is enough, and no scale is counted twice |
| Lemma 2: $f$ on the left much larger than on the block (a zero of $f$ at $\alpha$) | Then $V$ is large, but so is $\lvert g\rvert$: $V\le CH_1\lvert g\rvert$ |
| Lemma 2: the bin leaves $U$ on the right | Excluded by Lemma 1. This is the only use of $\log n$ in lengths. It costs $o(n)$, since the top of $U$ has $k$ bounded below and so short units |
| Lemma 4: units on the right shrink geometrically, so $\sqrt u$ blocks do not give a long distance | Case (ii). Then the slope has grown by a power of $u$, and the right guard grows with $\varphi$. With a guard linear in the distance the lemma would be false |
| Lemma 4 near a zero of $f$: few observations on one side | $N\ge\log^{20}n$ in every tame block. The points with smaller $N$ carry $\log^Cn$ bins in all |
| Section 5: a long chain of steps without a block | Geometric, as $k$ doubles each time. This fails if $k$ is not monotone. Then runs can be long, and this is the open case |
| $f'\in\{1,2\}$ oscillating on the local scale, where [H1] has no good points | No good points are used for the forced knots, only slopes in $[1,2A]$. Windows are placed on $G$, where $f$ is differentiable, and fill $[0,1]$ up to probability $\epsilon$ as $n\to\infty$ for fixed $f$ |
| Simulations with $\operatorname{Var}m/n\approx1.1$ against Theorem 1 | No conflict. There $f'$ changes sign on the local scale, and the wave depends on $n$ |
| Theorem 3: the energy of the planted pieces | $\sum2^ke_k<\infty$ by $e_k\le16^{-k}$. For this reason $e\to0$ is needed in the statement |
| Theorem 3: the variance of $m(g_k)$ could come from the shoulders | Step 1. They contribute at most $C\nu_k$ |

**Weakest points.** (a) Lemma 4, case (ii), and the accounting in section 5 are new and have several cases. They should be refereed first. (b) [V, Lemma 3] is used for slopes in $[1,2A]$. In [V] this is a remark. Section 2 lists the changes, not a full second proof. (c) Theorem 2 uses [H1, Lemma 4] for rows that run through several windows of a general density. The argument is the one of [H1], but there it is written out for $H^1[0,1]$ only.

## 11. Quoted and open

| Quoted | From |
|---|---|
| Forced knot and probability of the shape | [V], Lemmas 3, 4 |
| Fine intervals, (3), (5), windows and (8), window limit, Efron–Stein scheme, passage to fixed $n$, conditioning on $\mathcal G'$ | [H1], sections 2 to 7 |
| Constant $v$ | [D], Theorem 4 |

**Open.**

1. $\operatorname{Var}m\le C_fn$ for every $f\in H^1[0,1]$ with $f'\neq0$ a.e. By Theorem 3 this contains a uniform bound for almost flat densities.
2. The target for monotone $f$ with infinitely many plateaus, and for $f'=\pm c$ with infinitely many changes of sign.
3. The converse of Theorem 3: whether a uniform bound for all almost flat densities would give the target. I did not prove it. The ends of a run are not forced knots, so the bound would be needed for general conditions at the ends.

By Theorem 2 the target for one $f$ is the statement that the count on $K_n^c$, a set of vanishing probability, has variance $o(n)$.
