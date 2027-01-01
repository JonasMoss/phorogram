# Ties: two best histograms for a strictly monotone density

*By an AI agent. [Refereed](../reviews/ties-referee.md) by a second agent: correct after one small repair, in Theorem 4. That repair and the minor ones are made here, and the referee has not reread them. Proposition 6 was added after the report, so it is not refereed. **Theorem 1 with $j=n-1$ is proved in Lean** (`ties_exist` in [TieMain.lean](../lean/TieBins/TieMain.lean)), by a shorter proof, see the end of section 3. The rest is not in Lean. Theorem 1 was also checked by computer (section 6). What is open is listed in section 7.*

Continues [free-cuts.md](free-cuts.md) = [FC] and Lemma 2 of [cantor-lean.md](cantor-lean.md#5-generic-uniqueness). By the corollary of Proposition 1 in [FC], a strictly monotone density has no free cuts. So $m^-\ne m^+$ needs two different best histograms. The question was: if $f$ is also analytic, is the best histogram almost surely unique?

**The answer is no, for every $n\ge2$.** It is yes for $n=1$, and for generic $f$.

## 1. Results

$f$ is a density on $[0,1]$ and $F$ is its distribution function. A histogram is given by knots and by the numbers of observations in the bins. A knot at an observation may use the left or the right count. A bin $[a,b)$ with $c$ of the $n$ observations has share $p=c/n$ and height $H=p/(b-a)$. The loss is $\int H^2-2\int Hf$, so this bin costs
$$\ell_p(a,b)=\frac{p\,\bigl(p-2(F(b)-F(a))\bigr)}{b-a}.$$
A histogram is *best* if no other allowed histogram has a smaller loss. $m^-\le m^+$ are the extreme numbers of occupied bins of best histograms.

> **Theorem 1 (ties exist).** Let $n\ge2$ and $1\le j\le n-1$. There is a density $f$ on $[0,1]$, strictly decreasing, positive and real analytic on the whole line as a function, such that with positive probability there are two best histograms. One has the contents $(j,n-j)$. The other has the contents $(j+1,n-j-1)$, where a second content $0$ means an empty bin. For $j=n-1$ this gives $m^-=1<2\le m^+$ with positive probability.

The density is explicit up to one number: a mixture of the uniform density and a steep Fermi function,
$$f_{\epsilon,w}=1-w+w\,\frac{s_\epsilon}{\int_0^1s_\epsilon},\qquad s_\epsilon(x)=\frac1{1+e^{(x-z)/\epsilon}},$$
with fixed small $z$, any small $\epsilon$, and a suitable $w=w(\epsilon)$.

> **Theorem 2 (one parameter).** Let $\varphi$ be bounded with $\int\varphi=0$, and let $f_\theta=f_0+\theta\varphi$ be a density for each $\theta$ in an interval $I$. Then there is a countable set $N\subset I$ such that for $\theta\in I\setminus N$ and every $n$, almost surely all best histograms $H$ for $f_\theta$ have the same $\int H\varphi$.

The set $N$ may be nonempty. The family $w\mapsto f_{\epsilon,w}$ of Theorem 1 is of this form, with $f_0=1$ and $\varphi=s_\epsilon/\int_0^1s_\epsilon-1$. As $\epsilon\to0$, both best knots tend to $z$. So $\int H\varphi$ tends to $\frac j{nz}-1$ for the first histogram and to $\frac{j+1}{nz}-1$ for the second. For small $\epsilon$ they differ, so $w(\epsilon)\in N$. For the linear densities $1+\theta(1-2x)$ the theorem says that outside countably many $\theta$ all best histograms have the same mean.

> **Theorem 3 (generic uniqueness).** Let $g$ be a density, let $\varphi_1,\varphi_2,\dots$ be bounded with mean zero and with a span that is dense in $\{h\in L^2:\int h=0\}$. Let $\theta_i$ be independent random numbers with densities, independent of the uniform variables that generate the sample, such that $f_\theta=g+\sum_i\theta_i\varphi_i$ converges uniformly and is a strictly monotone density. Then for almost every $\theta$, for every $n$, almost surely the best histogram is unique and $m^+=m^-$.

For example $g(x)=\frac32-x$ and $\varphi_i(x)=\cos(\pi ix)$, with $\theta_i$ uniform on $[-\delta e^{-i},\delta e^{-i}]$ and $\delta$ small. Then all $f_\theta$ are analytic and strictly decreasing.

> **Theorem 4 (what a tie looks like for fixed $f$).** Let $f$ be strictly monotone on $(0,1)$ and real analytic there. Almost surely, all best histograms have their knots at the same observations, and each of these observations is counted on the same side in all of them. So if a tie has positive probability, then with positive probability one of these holds:
>
> (α) Two different best histograms have no knot at an observation. Then their losses are two numbers that depend on $f$ only, and the tie is one equation for $f$.
>
> (β) Two different best histograms have knots at the same nonempty set of observations, with the same sides. So between two neighbours of these knots, and outside the first and the last, they have the same total number of observations. They differ in the free knots or in the contents there.

Theorem 1 is an example of (α). I do not know if (β) can have positive probability.

For $n=1$ the best histogram is always unique if $f$ is strictly monotone (end of section 2).

## 2. Two facts for decreasing densities

By reflection it is enough to treat strictly decreasing $f$. For a bin $[a,b)$ with height $H>0$ let $\bar f$ be the mean of $f$ on it, and
$$E_l=H^2-2H\bar f+2Hf(a),\qquad E_r=H^2-2H\bar f+2Hf(b).$$
Where $f$ is continuous, $\partial_a\ell_p=E_l$ and $\partial_b\ell_p=-E_r$. Also $E_l>0$, as $f(a)\ge\bar f$.

**No gaps.** Moving the left end $a$ of an occupied bin to the left makes the loss smaller. This needs no continuity: $\ell_p(a,b)=\frac{p^2}{b-a}-2p\bar f$, the first term gets smaller, and $\bar f$ does not get smaller, as $f$ is decreasing. Take any allowed histogram. Move the left end of each occupied bin to the right end of the occupied bin before it, or to $0$. This is allowed, as no observation is passed, and the loss does not go up. It goes down if something moved. The result is a *chain*
$$0=b_0<b_1<\dots<b_N=d$$
of occupied bins, and $[d,1)$ is empty, if $d<1$. Here $d=1$ or $d\ge X_{(n)}$. So every best histogram is given by a chain.

**The case $n=1$.** The chains are $[0,d)$ with $d\ge X_1$, and the loss is $V(d)=(1-2F(d))/d$. $V$ is absolutely continuous on $[X_1,1]$, and $d^2V'(d)=2(F(d)-df(d))-1$ for almost every $d$. As $f$ is strictly decreasing, $F(d)-df(d)=\int_0^d(f-f(d))$ is strictly increasing in $d$. So $V'$ changes its sign at most once, from minus to plus, and is $0$ at most at one point. So the minimum on $[X_1,1]$ is unique.

## 3. Proof of Theorem 1

Let $p=j/n$, $p'=(j+1)/n$, $q=1-p$, $q'=1-p'$, and $F^*=\frac{p+p'}2$.

**One knot.** For a share $r\in\{1/n,\dots,1\}$ let $V_r(y)=\ell_r(0,y)+\ell_{1-r}(y,1)$, with $\ell_0=0$. A short computation gives
$$V_r(y)=\frac{r\,(r-2F(y))}{y(1-y)}-\frac{1-2F(y)}{1-y}.\tag{1}$$
So for any two shares
$$V_r(y)-V_p(y)=\frac{(r-p)\,(r+p-2F(y))}{y(1-y)}.\tag{2}$$
If $F(y)=F^*$ and $r=k/n$, then the numerator is $(k-j)(k-j-1)/n^2$. **It is $0$ for $k=j$ and $k=j+1$, and positive for all other $k$.** This is the whole idea: where $F=(j+\frac12)/n$, the counts $j$ and $j+1$ are equally good. A steep fall of $f$ at that point pulls the best knots of both histograms there. The two best knots are not equal, and an observation fits between them.

**Order of the choices.** First $z$, from $n$ and $j$. Then $\eta_0$. Then a small $\epsilon$, which gives $w(\epsilon)$, $T$, $z_1$ and $z_2$. Last $\delta$, with $z_1-\delta>0$ and $z_2+\delta<1$. The bounds at the end hold for all small $\epsilon$ and $\delta$.

**The step density.** Fix $z\in(0,F^*)$, and for $w\in(0,1)$ let $g_w$ be the density with value $u=1-w+w/z$ on $[0,z)$ and $v=1-w$ on $[z,1]$. Its distribution function has the value $F_w(z)=w+(1-w)z$ at $z$. Let $w^*$ be the number with $F_{w^*}(z)=F^*$. First take $w=w^*$. At the knot $z$, if the density there had the value $t$, the derivative of $V_p$ would be
$$D_p(t)=E_l-E_r=K-2t\Bigl(\frac pz-\frac q{1-z}\Bigr),\qquad K=\frac{pp'}{z^2}-\frac{qq'}{(1-z)^2}.$$
This uses $p-2F^*=-p'$ and $q-2(1-F^*)=-q'$. For $p'$ in place of $p$ we get the same $K$, and
$$D_{p'}(t)=K-2t\Bigl(\frac{p'}z-\frac{q'}{1-z}\Bigr).$$
Let $t_p,t_{p'}$ be the zeros. Take $z$ so small that $K>0$ and $p/z>q/(1-z)$. The bracket is larger for $p'$, so
$$t_{p'}<t_p.\tag{3}$$
As $z\to0$ we have $zt_p\to p'/2$, $zt_{p'}\to p/2$, $zu\to(p+p')/2$ and $zv\to0$. So for small $z$ also
$$v<t_{p'}<t_p<u,\qquad z<pp'.\tag{4}$$
Fix such a $z$. ($z=\frac15$ is small enough for $n=2$.)

*The minimum of $V_p$ and of $V_{p'}$ for the step density is only at $z$.* Let $r$ be $p$ or $p'$. For $y\le z$, $V_r(y)=\frac{K_1}y+\frac{K_2}{1-y}+\text{const}$ with $K_1=r^2>0$ and $K_2=(1-r)^2+2(1-r)(u-v)(1-z)\ge0$. So $V_r$ is convex on $(0,z]$. Its left derivative at $z$ is $D_r(u)<0$. So it is strictly decreasing there. For $y\ge z$ the same formula holds with $K_1=r^2-2r(u-v)z$ and $K_2=(1-r)^2$. The right derivative at $z$ is $D_r(v)>0$. If $K_1\ge0$, then $V_r$ is convex on $[z,1)$, so it is strictly increasing. If $K_1<0$, both terms increase. $\square$

All these inequalities are strict. So there is $\eta_0>0$ such that for $|w-w^*|\le\eta_0$ the minimum of $V_p$ and of $V_{p'}$ for $g_w$ is only at $z$. By (2), the difference of the two minimal values is
$$V_p(z)-V_{p'}(z)=\frac2n\cdot\frac{F_w(z)-F^*}{z(1-z)},\tag{5}$$
which is negative for $w<w^*$ and positive for $w>w^*$.

**The analytic density.** As $\epsilon\to0$, $f_{\epsilon,w}\to g_w$ in $L^1$, uniformly in $w$, and $f_{\epsilon,w}\le C$ with one constant $C$. So the distribution functions converge uniformly. By $\ell_r(a,b)\ge r^2/(b-a)-2rC$, a bin with a fixed share and a length that tends to $0$ has a loss that tends to $\infty$, uniformly in $\epsilon$ and $w$. So the minimal values $A_\epsilon(w)$ of $V_p$ and $B_\epsilon(w)$ of $V_{p'}$ for $f_{\epsilon,w}$ are continuous in $w$. They converge to the values for $g_w$, and the places of the minima converge to $z$, all uniformly for $|w-w^*|\le\eta_0$. Let $0<\eta\le\eta_0$. By (5), $A_\epsilon-B_\epsilon$ is negative at $w^*-\eta$ and positive at $w^*+\eta$ for small $\epsilon$. So there is $w=w(\epsilon)$ between them with
$$A_\epsilon(w)=B_\epsilon(w)=:T.$$
As $\eta$ was arbitrary, we can choose $w(\epsilon)\to w^*$. From now on $f=f_{\epsilon,w(\epsilon)}$. Let $z_1$ be a place of the minimum of $V_p$ and $z_2$ one of $V_{p'}$. Then $z_1,z_2\to z$ as $\epsilon\to0$. At $z_1$ the derivative of $V_p$ is $0$, and $F(z_1)\to F^*$, so $f(z_1)\to t_p$. In the same way $f(z_2)\to t_{p'}$. By (3), $f(z_1)>f(z_2)$ for small $\epsilon$. As $f$ is decreasing, **$z_1<z_2$**.

**The samples.** For $\delta>0$ consider the event that
$$X_{(1)},\dots,X_{(j)}\in(z_1-\delta,z_1),\quad X_{(j+1)}\in(z_1,z_2),\quad X_{(j+2)},\dots,X_{(n)}\in(z_2,z_2+\delta).$$
It has positive probability, as $f>0$. On it, the histogram with contents $(j,n-j)$ and knot $z_1$ is allowed, and so is the one with contents $(j+1,n-j-1)$ and knot $z_2$. Both have the loss $T$, and they are different. It remains to show: *if $\epsilon$ and $\delta$ are small, every allowed histogram has a loss of at least $T$.*

By section 2 it is enough to look at chains $0=b_0<\dots<b_N=d$. The knots $b_1,\dots,b_{N-1}$ have between $1$ and $n-1$ observations on their left, so they lie in the window $[X_{(1)},X_{(n)}]\subset[z_1-\delta,z_2+\delta]$. Its length tends to $0$ as $\epsilon,\delta\to0$. For $\epsilon\to0$ we have
$$T\to T_0=-\frac{pp'}z-\frac{qq'}{1-z}<-1 ,$$
by (4) and $p-2F^*=-p'$, $q-2(1-F^*)=-q'$.

*$N\ge3$.* One occupied bin lies in the window, and its loss tends to $\infty$. Every other bin costs at least $-\int f^2$ over the bin, so all of them together at least $-C$. So the loss is larger than $T$.

*$N=2$.* Let $k$ be the first content and $b$ the inner knot. The second bin is $[b,d)$ with share $(n-k)/n$. The sign of its $E_r$ is the sign of
$$\frac{n-k}n-2\int_b^d(f-f(d))\ \ge\ \frac1n-2\int_{z_1-\delta}^1(f-f(1)).$$
The last integral tends to $\int_z^1(v-v)=0$. So $E_r>0$ for every $d$, and the loss decreases if $d$ moves to $1$. It is at least $V_{k/n}(b)$. For $k=j$ and $k=j+1$ this is at least $T$, by the definition of $A_\epsilon$ and $B_\epsilon$. For other $k$ it tends to
$$T_0+\frac{(k-j)(k-j-1)}{n^2z(1-z)}>T_0,$$
by (2), uniformly for $b$ in the window. So it is larger than $T$.

*$N=1$.* The loss is $V_1(d)$ with $d\in[X_{(n)},1]$. If $j+1=n$, then $p'=1$ and $V_1(d)\ge B_\epsilon=T$. If $j+1<n$, the infimum over $d$ tends to at least the minimum of $V_1$ over $[z,1]$ for the step density $g_{w^*}$. There $V_1(y)=\text{const}+K_1/y$ is monotone, so the minimum is $V_1(z)$ or $V_1(1)$. The first is larger than $T_0$ by (2). The second is $-1>T_0$. So the loss is larger than $T$.

This proves Theorem 1. For $j=n-1$ the histogram with knot $z_2$ has one occupied bin, and the one with knot $z_1$ has two. $\square$

**The proof in Lean** ($j=n-1$) is shorter and has no limits. The fall is at $\frac1{16}$ with steepness $60000n$, and all knots of interest are in $\frac1{16}(1\pm\frac1{80n})$.

* *All competitors at once* (`le_loss`). A longer bin to the left costs less, as $f$ is decreasing. And a cut inside of a bin never helps if the left part is not higher than the right part, which holds if all observations are in a short window. So one induction over the knots leaves only histograms with one or two occupied bins that start at $0$.
* *$z_1<z_2$ without slopes* (`exists_tie`). At the tie $V_p(z_1)=V_{p'}(z_2)=T$, so $V_p(z_2)\ge V_{p'}(z_2)$ and $V_{p'}(z_1)\ge V_p(z_1)$. By (2) $F(z_1)\le F^*\le F(z_2)$, so $z_1\le z_2$. If $z_1=z_2$, both derivatives are $0$ there, so the derivative of the difference (2) is $0$. As $F=F^*$ there, this gives $f(z_1)=0$, which is false.

## 4. Proof of Theorems 2 and 3

**Theorem 2.** Let $M=\sup|\varphi|$. Fix $n$ and a sample $x\in[0,1]^n$. Let
$$\Phi_x(\theta)=\min_H\Bigl(\int H^2-2\int Hf_\theta\Bigr).$$
The allowed $H$ do not depend on $\theta$, so $\Phi_x$ is a minimum of affine functions of $\theta$. It is concave. If $H$ is best for $\theta$, then $-2\int H\varphi$ is a slope of a line that touches $\Phi_x$ at $\theta$ from above. So if two best histograms for $\theta$, in the interior of $I$, have different values of $\int H\varphi$, then $\Phi_x$ has a kink at $\theta$: the left derivative is larger than the right one. Let $J_x(\theta)\ge0$ be the difference. $\Phi_x$ is an infimum over partitions with rational knots, so $J$ is jointly measurable. As $H\ge0$ and $\int H=1$, all slopes lie in $[-2M,2M]$. So for every $x$
$$\sum_\theta J_x(\theta)\le4M.$$
Integrate over $x$ with Lebesgue measure on $[0,1]^n$. For any finite set of parameters, the sum of the numbers $\int J_x(\theta)\,dx$ is at most $4M$. So only countably many $\theta$ have $\int J_x(\theta)\,dx>0$. For all others $J_x(\theta)=0$ for almost every $x$, and also almost surely for a sample from $f_\theta$, as its law has a density. Let $N$ be the union of these countable sets over $n$, together with the ends of $I$. $\square$

**Theorem 3.** Fix $i$ and all $\theta_k$ with $k\ne i$. The set $I$ of the values of $\theta_i$ with $f_\theta\ge0$ almost everywhere is a closed interval, and almost surely $\theta_i\in I$. Use Theorem 2 on $I$: for all but countably many $\theta_i\in I$, almost surely all best histograms have the same $\int H\varphi_i$. $\theta_i$ has a density and $J_x(\theta)$ is jointly measurable, so by Fubini's theorem this holds for almost every $\theta$, for all $i$ and $n$ at once. If $H,H'$ are best, then $H-H'$ is bounded with integral $0$, and orthogonal to all $\varphi_i$. So $H=H'$. By the corollary of Proposition 1 in [FC], almost surely there are no free cuts, so $m^+=m^-$. $\square$

## 5. Proof of Theorem 4

Let $f$ be strictly decreasing and analytic on $(0,1)$.

**Setting.** Fix $0\le a<b\le1$ and positive shares. Consider chains of bins with these shares that start at $a$. Either the last bin ends at $b$, or its end $y\in(a,1)$ is free. Let $\zeta=(\zeta_1<\dots<\zeta_m)$ be all free knots, with the free end included. $\zeta$ lies in an open set $U\subset\mathbb R^m$, and the loss $\Lambda(\zeta)$ of the bins is analytic on $U$. Let $S\subset U$ be the set of points where $\nabla\Lambda=0$ and the Hessian matrix is positive semidefinite.

> **Lemma 5.** $S$ is countable.

*Proof.* Suppose not. Then some $\zeta^*\in S$ is a limit of other points of $S$.

*The Hessian at a stationary point.* It is tridiagonal. For a bin of length $h$ between two free knots, the mixed derivative of its loss is
$$\partial_a\partial_b\ell=-\frac{E_l+E_r}h .$$
By section 2, $E_l>0$ for every occupied bin. At a stationary point $E_r$ of a bin equals $E_l$ of the next bin, or it is $0$ at a free end. So all entries next to the diagonal are strictly negative. By the theorem of Perron and Frobenius, applied to a large multiple of the identity minus the Hessian: the smallest eigenvalue is simple, it has an eigenvector with strictly positive entries, and no other eigenvalue has a nonnegative eigenvector. So at a stationary point the Hessian is positive semidefinite and singular exactly if it has a strictly positive vector in its kernel. Then the kernel has dimension $1$.

*Arcs.* Let $\Gamma$ be the set of points of $S$ that are limits of other stationary points. Let $\zeta\in\Gamma$. The Hessian at $\zeta$ is singular, since otherwise $\zeta$ would be an isolated stationary point. Its kernel is spanned by some $\tau>0$. By the implicit function theorem, the zeros near $\zeta$ of the projection of $\nabla\Lambda$ on the range of the Hessian are an analytic arc $\gamma(s)$ with $\gamma(0)=\zeta$ and $\gamma'(0)=\tau$. The remaining equation $\langle\tau,\nabla\Lambda(\gamma(s))\rangle=0$ is analytic in $s$ and has zeros that accumulate at $0$. So it holds for all $s$. So near $\zeta$ the stationary points are exactly the arc $\gamma$. As $\nabla\Lambda=0$ along $\gamma$, the vector $\gamma'(s)$ is in the kernel of the Hessian at $\gamma(s)$. For small $s$ it is strictly positive. So $\gamma(s)\in\Gamma$ for small $s$, and all coordinates strictly increase along $\gamma$.

*Following the arc down.* Start at $\zeta^*$ and follow the arcs in the direction in which all coordinates decrease, as far as possible, with the first coordinate as the parameter. All coordinates are monotone and bounded below by $a$, so they have limits. $\Lambda$ is constant along the way, since $\nabla\Lambda=0$. No bin shrinks to a point, by the following bounds. They are needed since $f$ may be unbounded near $0$. $F$ is uniformly continuous, so for a share $p$ there is $h_0(p)>0$ such that $F(b')-F(a')\le\frac p4$ if $b'-a'\le h_0(p)$. For such a bin $\ell_p(a',b')\ge\frac{p^2}{2(b'-a')}$, which is positive and tends to $\infty$ as the length tends to $0$. For a longer bin $\ell_p(a',b')\ge-\frac{2p}{h_0(p)}$. So all losses are bounded below, and a bin that shrinks to a point would make $\Lambda$ tend to $\infty$. A free end stays below its value at the start, so it does not come near $1$. So the limit $\bar\zeta$ is in $U$. By continuity $\bar\zeta\in S$, and it is a limit of other stationary points. So $\bar\zeta\in\Gamma$, and the path can be continued along the arc through $\bar\zeta$. This is a contradiction. $\square$

**Proof of Theorem 4.** Suppose that the first statement is false. Then with positive probability there are best histograms $s,s'$ and an index $i$ such that $s$ has a knot at $X_{(i)}$, and one of these holds:

* (A) $s'$ has no knot at $X_{(i)}$.
* (B) $s'$ has a knot at $X_{(i)}$ too. In $s$ the observation is in the bin that ends there, and in $s'$ it is in the bin that starts there.

(If the sides are the other way round, exchange $s$ and $s'$.) By section 2 both are chains. There are only countably many choices of: the case (A) or (B), the contents of $s$ and $s'$, the indices of the observations at which they have knots, whether each of these observations is counted left or right, whether each chain ends at $1$ or before $1$, and an open interval $J$ with rational ends that contains $X_{(i)}$, but whose closure contains no other observation and no other knot of $s$ or $s'$. So one choice has positive probability. (The sets are projections of Borel sets, so they are measurable.) By Fubini's theorem we can fix all other observations such that the set $Q\subset J$ of the values $t$ of $X_{(i)}$ with this choice has positive measure. For $t\in Q$ let $s(t),s'(t)$ be the two histograms, and let $\mu(t)$ be the least loss.

*$\mu$ is constant on $Q$.* Let $t<\tilde t$ be in $Q$. In case (A), $s'(t)$ has no knot in $J$. So it is also allowed if $X_{(i)}=\tilde t$, with the same counts. So $\mu(\tilde t)\le\mu(t)$. In the same way $\mu(t)\le\mu(\tilde t)$. In case (B), the observation is in the bin of $s'(t)$ that starts at $t$. It stays in this bin if it moves to $\tilde t$, as there is no other knot in $J$. So $s'(t)$ is allowed for the sample with $\tilde t$, and $\mu(\tilde t)\le\mu(t)$. In $s(\tilde t)$ the observation is in the bin that ends at $\tilde t$. It stays in this bin if it moves to $t$. So $\mu(t)\le\mu(\tilde t)$.

*$s(t)$ is stationary for almost every $t\in Q$, with the knot at $t$ as a free knot.* Let $t$ be a density point of $Q$. The free knots of $s(t)$, those that are not at an observation, can be moved a little. If $X_{(i)}=\tilde t\in Q$ is near $t$, we may also move the knot from $t$ to $\tilde t$ and keep the counts. The new histogram is allowed for the sample with $\tilde t$, so its loss is at least $\mu(\tilde t)=\mu(t)$, the loss of $s(t)$. Let $\zeta(t)$ be the free knots and the knot $t$ of $s(t)$ between its nearest knots $a<t<b$ at other observations. (If there is none on the left, $a=0$. If there is none on the right, the chain ends at $b=1$ or has a free end. If $t$ is itself the end of the chain, it counts as the free end.) So $\Lambda(\zeta)\ge\Lambda(\zeta(t))$ for all $\zeta$ near $\zeta(t)$ whose coordinate at the place of $t$ is in $Q$. Points of $Q$ accumulate at $t$ from both sides. So $\nabla\Lambda(\zeta(t))=0$. For a vector $e$ whose coordinate at the place of $t$ is not $0$, there are numbers $\eta_k\to0$, not $0$, with $\zeta(t)+\eta_ke$ of this kind, so $e^{\mathsf T}(\nabla^2\Lambda)e\ge0$. By continuity this holds for all $e$. So $\zeta(t)\in S$.

The ends $a,b$ and the shares do not depend on $t$, and different $t$ give different points of $S$. So $S$ is uncountable, against Lemma 5. So almost surely all best histograms have their knots at the same observations, with the same sides.

If this set of observations is empty for two different best histograms, all knots are free. Then the first order conditions hold, and small moves of the knots do not make the loss smaller. So the knots are a point of $S$ for $a=0$ and either $b=1$ or a free end. By Lemma 5 there are countably many such histograms. They depend on $f$ only, and so do their losses. This is (α). If the set is not empty, the sides agree, so the number of observations on the left of each common knot is the same in both. This is (β). $\square$

## 6. Numbers

For $z=\frac15$ and $n=2$, $j=1$: $w^*=0.6875$, $t_p=\frac{10}3$, $t_{p'}=\frac54$, $T_0=-\frac52$. The tie is at

| $\epsilon$ | $w(\epsilon)$ | $z_1$ | $z_2$ | $T$ | $f(z_1)$ | $f(z_2)$ |
|---|---|---|---|---|---|---|
| 0.02 | 0.746827 | 0.17652 | 0.21969 | $-2.53756$ | 3.106 | 1.269 |
| 0.01 | 0.717692 | 0.18534 | 0.20975 | $-2.53084$ | 3.198 | 1.265 |
| 0.005 | 0.702725 | 0.19163 | 0.20488 | $-2.51867$ | 3.256 | 1.259 |
| 0.002 | 0.693625 | 0.19632 | 0.20196 | $-2.50832$ | 3.299 | 1.254 |

In a simulation with 4000 samples of size $2$ the two histograms were both best in about 4.6% of the samples for $\epsilon=0.02$, and in about 2.2% for $\epsilon=0.005$. (All competitors were searched on a grid.)

For one sample of the event of section 3 and for each of the pairs $(n,j)=(2,1),(3,1),(3,2),(4,1),(4,2),(4,3)$, with $z$ between $0.02$ and $0.2$, the best loss over all allowed histograms with knots on a fine grid was equal to $T$ to eight decimals. This search did not use any of the reductions of section 2.

A second program, written by the referee, gave the same table and the same least loss $T$ for five pairs $(n,j)$, and 4.8% and 2.2% in its own simulation.

**Named families.** Here only histograms with two occupied bins that fill $[0,1]$ and a free knot are compared. For the linear densities there is a proof:

> **Proposition 6.** Let $f(x)=1+\theta(1-2x)$ with $0<\theta\le1$, and let $0<p<\frac12$. Then $\min_yV_{1-p}(y)<\min_yV_p(y)$. For $\theta\to0$ the difference is $2p(1-p)(1-2p)\,\theta^3+O(\theta^4)$.

*Proof.* Let $\rho(y)=y(1-y)$. Then $F(y)=y+\theta\rho(y)$, and (1) gives for every share $r$
$$V_r(y)+1=\frac{(r-y)^2}{\rho(y)}-2\theta(r-y).$$
This is negative for $y<r$ close to $r$, and not negative for $y\ge r$. So the minimum of $V_p$ is at $y=p-t$ with some $0<t<p$, and there $V_p+1=\frac{t^2}{\rho(p-t)}-2\theta t$. Now take the share $1-p$ and the knot $1-p-t$, which is in $(0,1)$. As $\rho(1-p-t)=\rho(p+t)$,
$$V_{1-p}(1-p-t)+1=\frac{t^2}{\rho(p+t)}-2\theta t .$$
We have $\rho(p+t)-\rho(p-t)=2t(1-2p)>0$, so this is smaller. For the expansion let $\rho_0=p(1-p)$. The two functions of $t$ are $\frac{t^2}{\rho_0}-2\theta t\pm\frac{(1-2p)t^3}{\rho_0^2}+O(t^4)$, with plus for $p$. Both minima are at $t=\theta\rho_0+O(\theta^2)$. The first two terms are stationary at $\theta\rho_0$, so an error $O(\theta^2)$ in $t$ changes them only by $O(\theta^4)$. So the minimal values are $-\theta^2\rho_0\pm(1-2p)\rho_0\theta^3+O(\theta^4)$. $\square$

So for linear densities and $n=3$ the contents $(2,1)$ always beat $(1,2)$, if both knots are free. The difference is $\frac4{27}\theta^3+O(\theta^4)$. At $\theta=0.01$ this is $1.5\cdot10^{-7}$, as the referee found.

For three other families, $n=3$, I looked for a tie between the least losses of $(1,2)$ and $(2,1)$ only numerically, on a grid of parameters. For truncated exponential densities with rates from $0.2$ to $60$, and for $b(1-x)^{b-1}$ with $1<b\le40$, the contents $(2,1)$ always had the smaller loss. For $ax^{a-1}$ with $0.2<a<1$ it was always $(1,2)$. This says nothing about other pairs of contents or other $n$.

## 7. Open

1. **Ties of type (β).** They need an identity between two loss functions for all positions of the common observation knots in an open set, not only one equation. I expect that they do not exist, but I have no proof.
2. **Named families.** Theorem 2 leaves a countable set of parameters, and only compares $\int H\varphi$. For linear, exponential or Beta densities no tie is known. Only Proposition 6 excludes some.
3. **All but countably many $\theta$ with full uniqueness.** Theorem 3 gives almost every $\theta$. For one parameter it would be enough to exclude ties with equal $\int H\varphi$.
4. **Large $n$.** In Theorem 1 the density depends on $n$. I do not know if one analytic $f$ can have ties with positive probability for infinitely many $n$. Ties of type (α) need a best histogram without a knot at an observation. For large $n$ this should have a probability that tends to $0$. This is expected, not proved.
5. **Half-line and line.** Theorem 1 holds on every bounded interval, by scaling, and for increasing densities, by reflection. The case of an unbounded support is not treated here.
