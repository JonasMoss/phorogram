# The contents law for index below 3/2: a proof made for Lean

*By an AI agent. Refereed ([report A](../reviews/contents-proof-referee-a.md) on sections 0 to 2, [report B](../reviews/contents-proof-referee-b.md) on sections 3 to 7) and repaired. **The theorem is proved in Lean**: `low_contents_law`, and `tame_low_law` for tame densities ([ProfileMain.lean](../lean/TameBins/ProfileMain.lean)), without further hypotheses. The Lean proof takes other routes in places, see the remarks. So it does not check each line of this note, and the repairs have not been read by a referee.*

Milestone 1 of [contents-lean.md](contents-lean.md). [CT] = [contents-tame.md](contents-tame.md), [S] = [sparse-lean.md](sparse-lean.md). The proof is not the one of [CT]: no blocks of the first kind, no Rosenthal inequality, no null sets of $\lambda$.

## 0. Theorem and notation

> **Theorem.** There are laws $\pi^{(p)}$ on $\{1,2,\dots\}$, $1\le p<\frac32$, continuous in $p$, with $\pi^{(1)}$ = sparse law, such that for every $f$ in the class (`Shape`, `LogShape`) with index $p\in[1,\frac32)$
> $$\sup_P\sum_k\Bigl|\frac{D_k(P)}{m(P)}-\pi^{(p)}_k\Bigr|\to0\quad\text{in probability.}$$

This is `ContentsLaw` for index in $[1,\frac32)$. For the whole of `ContentsLaw` two things are missing: continuity at $p=\frac32$ from the left, and densities with index exactly $\frac32$ and $I(f)=\infty$. Both need $\lambda\to\infty$ (part F of the plan).

$p=1$ is `sparse_law`. So let $1<p<\frac32$. $P$ runs through all fits within $\tau$ of the least loss, with $\tau\downarrow0$ first, for a fixed sample.

**The scale $y$.** Fix a region $(r_0,r_1)$ to the right of $z$, as in [S]: $V(x)=n\int_{r_0}^xf$, $Y=V(r_1)$, and $n(x-z)f(x)\le M$ in the region. Here $M$ is any constant, not a small one. $f$ is nonincreasing in the region (this is not in `Frame` or `Chart`, so it is a separate assumption). The $V(X_i)$ in the region are different, almost surely. Put $S(y)=V^{-1}(y)-z$ on $(0,Y)$ and $\lambda(y)=n(x-z)f(x)$ at $x=V^{-1}(y)$. Then
$$
(\log S)'=\frac1\lambda\ge\frac1M,\qquad S'=\frac1{nf}\ \text{ is nondecreasing.} \tag{0.1}
$$
$\Xi$ is the set of the $V(X_i)$ in $(0,Y)$. A bin $[a,b)$ with $c$ observations and mass $y=V(b)-V(a)$ costs $\frac{c(c-2y)}{b-a}$. For constant $\lambda$ we have $S(y)=\text{const}\cdot e^{y/\lambda}$. This is the *model* $\lambda$. Constant factors in $S$ do not matter.

$D_k(P;J)$ is the number of bins of $P$ with $k$ observations whose last observation has its $y$ in $J$. For $k=*$ count all occupied bins.

## 1. The finite problem

Let $S$ be continuous and strictly increasing on $[0,L]$. Data: points $\xi_1<\dots<\xi_N$, $N\ge1$, and ends $s\le\xi_1$, $s'\ge\xi_N$, $s<s'$, all in $[0,L]$. For a list $\mathbf c=(c_1,\dots,c_r)$ with $c_i\ge1$ and $\sum c_i=N$ put $K_i=c_1+\dots+c_i$. A *packing* with this list is a sequence of intervals $(l_i,r_i)$, $l_i<r_i\le l_{i+1}$, with
$$
\xi_{K_{i-1}}\le l_i\le\xi_{K_{i-1}+1},\qquad \xi_{K_i}\le r_i\le\xi_{K_i+1},\qquad \xi_0:=s,\ \ \xi_{N+1}:=s' .
$$
So bin $i$ has the points number $K_{i-1}+1$ to $K_i$, and a point at an end may be counted on the side that is prescribed. The cost is $\sum_i\frac{c_i(c_i-2(r_i-l_i))}{S(r_i)-S(l_i)}$. $W_{\mathbf c}$ is the infimum over the packings with the list $\mathbf c$, $W=\min_{\mathbf c}W_{\mathbf c}$.

The *standard case* is $s'=\xi_N$: the end $s=\xi_0$ is a point that is not counted, and the last point is counted.

**Lemma 1.** $W_{\mathbf c}$ is attained. For fixed $S$ it is a measurable function of the points and the ends.

*Proof.* The conditions with $l_i\le r_i$ describe a compact set. $r_i-l_i\to0$ is possible only if $c_i=1$, and then the cost of bin $i$ tends to $+\infty$. A bin costs less than $0$ only if $r_i-l_i>\frac12$, and then $S(r_i)-S(l_i)$ is at least the minimum of $S(t+\frac12)-S(t)$, which is positive. So the other bins are bounded below. Elsewhere the cost is continuous. For the second claim write $l_i,r_i$ as fixed fractions of the gaps in which they lie. For fixed rational fractions the cost is continuous in the points, and $W_{\mathbf c}$ is the infimum of countably many such functions. $\square$

**Lemma 2 (no gaps).** Let $S'$ be nondecreasing. If a packing has cost $W$, then $l_1=s$ and $r_i=l_{i+1}$ for all $i$. In the standard case also $r_r=s'$.

*Proof.* Otherwise there is an empty stretch of length $h_1>0$ (in $x$) just before a bin of length $h_2$ and height $H>0$. Extend the bin to the left over it. The list does not change. By the split identity the cost falls by
$$
\frac{h_1h_2}{h_1+h_2}\bigl[(H+\Delta)^2-\Delta^2\bigr]>0,
$$
where $\Delta\ge0$ is the mean of $nf$ over the stretch minus the mean over the bin. $\square$

**Proposition 3 (no ties).** Let $S(y)=e^{y/\lambda}$, any $\lambda>0$. In the standard case, for almost all $(\xi_0,\dots,\xi_N)$ there is exactly one list with $W_{\mathbf c}=W$.

*Proof.* Use $x=e^{y/\lambda}$. Then $nf=\lambda/x$, and null sets are preserved. $x_j$ is the place of $\xi_j$. A best packing $P$ has no gaps. So it is a sequence of knots $(t,K)$, a place and the number of points to the left, $x_K\le t\le x_{K+1}$, which starts with $(x_0,0)$ and ends with $(x_N,N)$. The *force* at an inner knot is the derivative of the cost if the knot moves to the right alone.

*Fact (kinks).* Let $W:\mathbb R^m\to(-\infty,\infty]$ be measurable, $e$ a unit vector, $K\in\mathbb N$ and $\beta\in\mathbb Q$. Let $E$ be the set of all $x$ with $W(x)<\infty$ and, for all rational $t\in(0,\frac1{K+1})$,
$$W(x+te)-\beta t<W(x),\qquad W(x-te)+\beta t\le W(x).$$
Then $E$ is a null set. Indeed $E$ is measurable, and $x,x+te\in E$ is impossible: the second condition at $x+te$ contradicts the first one at $x$. So the translates of $E$ by $te$, $t\in(0,\frac1{K+1})$ rational, are disjoint (`null_of_shift` in Lean, where $\beta=0$ is `ae_not_slope`). $\square$

So almost surely $W$ does not have slopes $\le\alpha$ to the right and $\ge\alpha'$ to the left (in the sense $W(x-te)\le W(x)-\alpha't$) with $\alpha<\alpha'$. If a shift leaves the order of the points, put $W=\infty$.

*Step 1 (common forces).* For a best packing $P$ and an inner point $x_j$ move $x_j$ and the knot of $P$ at this place, if there is one, together by a small $r$. The packing stays admissible for both signs of $r$, and its cost changes at the rate $G_P(x_j)$, the force of this knot ($0$ if there is no knot). The least cost $W$ is at most this cost. If two best packings had different rates, $W$ would have a kink in the direction of $x_j$, with a rational $\beta$ between the rates. So for almost all points all best packings have the same forces at all points. At places that are no points every force is zero, since the knot can move alone. In the same way all best packings have the same last energy at $x_N$.

*Step 2 (the number of a knot).* A knot at $x_j$ has the number $j-1$ or $j$. In the first case it can move to the left alone, in the second case to the right alone. So the sign of a force that is not zero determines the number, and it is the same for all best packings.

*Step 3 (from right to left).* Let $P,Q$ be best. Both start at $x_N$ with the same number and the same energy. From there both run as chains of stationary bins to the next place with a force that is not zero, or to $x_0$. By Step 1 this is the same place $x_i$ for both. By Lemma A of [contents-lean.md, section 2](contents-lean.md) (in Lean, `chain_goal`) different lists are possible only if $x_i/x_j$ lies in a countable set that depends on $\lambda$ and on the lists only. This is a null set. So the lists agree, and with them the bins and the energy at the left end of the part, since a chain is determined by its counts, its start and its energy. The common force at $x_i$ gives the same energy for the next bin. By induction the lists of $P$ and $Q$ agree. $\square$

*In Lean:* `no_tie_goal` (`ProfileTie*.lean`). This is the proof found there. An earlier version, which is the one in report A, cut the packings into parts and needed the least cost of each part.

So for almost all points the *gap* $g_\lambda(\xi)=\min_{\mathbf c\ne\mathbf c^*}W_{\mathbf c}-W$ is positive, where $\mathbf c^*=\mathbf c^*_\lambda(\xi)$ is the best list. If $N=1$ there is one list only, and we put $g_\lambda=1$. From here on we are in the standard case.

**Lemma 4 (stability).** Say that $\tilde S$ is $\kappa$-close to $S$ if for some $A>0$
$$e^{-\kappa}\le\frac{\tilde S(t)-\tilde S(s)}{A\,(S(t)-S(s))}\le e^\kappa\qquad(0\le s<t\le L).$$
Let $S(y)=e^{y/\lambda}$ and $g_\lambda(\xi)>0$. There is $\kappa_0(\xi)>0$, measurable in $\xi$, such that for every $\tilde S$ that is $\kappa_0$-close to $S$ the list $\mathbf c^*_\lambda(\xi)$ is the only best list for $\tilde S$.

*Proof.* The numerators of the costs do not depend on $S$. So for each packing $|A\,\widetilde{\rm cost}-{\rm cost}|\le(e^\kappa-1)\sum_i|{\rm cost}_i|$. The negative parts add up to at most $B_0:=\sup\frac{L\,(t-s)}{S(t)-S(s)}\le L\lambda$, since $c^2-2cy\ge-y^2$ and $S'\ge\frac1\lambda$. So $\sum|{\rm cost}_i|\le{\rm cost}+2B_0$. Hence for $\eta=e^\kappa-1<1$
$$
A\tilde W_{\mathbf c^*}\le W+\eta(W+2B_0),\qquad A\tilde W_{\mathbf c}\ge(1-\eta)W_{\mathbf c}-2\eta B_0\ge(1-\eta)(W+g)-2\eta B_0 .
$$
The second is larger than the first if $\eta(2W+g+4B_0)<g$. ($W+2B_0\ge0$, so the bracket is positive.) So $e^{\kappa_0}-1=\frac12\min\bigl(1,\frac g{2W+g+4L\lambda}\bigr)$ will do. $\square$

**Lemma 5 (uniform stability).** Let $\Xi$ be a Poisson process of rate one on $[0,L]$, and let $0<\varepsilon<M$. The points $\xi_0<\dots<\xi_N$ are those between two points of $\Xi$ that are chosen by any rule. For each $\eta>0$ there is $\kappa>0$ such that for **each** $\lambda\in[\varepsilon,M]$ there is an event $A_\lambda$ of probability at most $\eta$, off which the following holds: for all pairs of points of $\Xi$ and all $\tilde S$ that are $\kappa$-close to $e^{y/\lambda}$ there is only one best list, and it is $\mathbf c^*_\lambda$.

*Proof.* Given the number of points, they have a density, so Proposition 3 holds for all pairs at once, almost surely. For one $\lambda_0$ the least $\kappa_0$ over all pairs is positive almost surely and measurable. So there is $\kappa$ with $\Pr(\kappa_0<2\kappa)\le\eta$. If $\lambda$ is close to $\lambda_0$, then $e^{y/\lambda}$ is $\kappa$-close to $e^{y/\lambda_0}$ on $[0,L]$. So the claim holds with this $\kappa$ for $\lambda$ in a neighbourhood of $\lambda_0$. Finitely many of these cover $[\varepsilon,M]$. Take the least $\kappa$. $\square$

*Remark.* One event for all $\lambda$ at once is impossible: the best list changes with $\lambda$, and where it changes there is a tie.

*In Lean:* `local_goal`, `meas_goal`, `stable_of` (`ProfileStable*.lean`) and `stretch_goal` (independent stretches, `ProfileStretch.lean`). There the points and $S$ move at the same time. So Lemma 4 is a special case, and the set of points with a given best list is open.

## 2. Knots after isolated points

Here $\Xi$ is any finite set and the setting is that of section 0. $D$ is the domain. We drop the empty bins of $P$. Then $P$ is still a fit (it has to cover the observations only) with the same loss and the same $D_k$. So a place that is not inside an occupied bin may be used as a knot. $q=n^2\tau$ is the tolerance on the scale of the costs.

**Constants.** $M$ is given, and $B\ge1$ will be a constant from section 3. $\mu=\frac18$ and $\rho(u)=(e^{u/M}-1)^{-1}$. Choose $u_0=u_0(M,B)>0$ with
$$
(B+1+2u)^2\rho(u)^2+2\rho(u)(3u+B+2)\le\frac\mu2\qquad(u\ge u_0), \tag{2.1}
$$
then an integer $G\ge B+8+2u_0+2M$, and $T=2G+1$. Let $h_n$ be such that $n^2\rho^2+2\rho(2n+1)\le\frac\mu2$ for $\rho=\rho(h_n)$. $h_n=C_M\log(n+1)$ will do.

**Blocks.** A block at $b$ is *good* if

* (H0) $\Xi$ has no point in $[b,b+G)$, one point in $[b+G,b+G+1)$, called $\sigma_b$, and no point in $[b+G+1,b+T)$,
* (H1) $\#\Xi\cap[a,b]\le\frac32(b-a)+B$ for all $0\le a\le b$,
* (H2) $\#\Xi\cap[b+T,b+T+u]\le B+2u$ for all $0\le u\le h_n$.

It is *inner* for $P$ if no bin of $P$ that starts to the left of $r_0$ reaches a place with $V\ge b$, and if $b+T+h_n<Y$.

**Lemma 6.** If $q$ is small enough (depending on the sample), the following holds for each $P$ and each good block $b$ that is inner. There is an occupied bin $[l,r)$ of $P$ whose only observation is the one at $\sigma=\sigma_b$, and $V(r)<b+T$. There is a place $a$, $r_0\le a\le l$, with $V(a)\le b+G-2M-2$ such that no occupied bin of $P$ meets $(a,l)$, and $a$ is not inside a bin.

*Proof.* Recall `not_late` ([S, Lemma D2], in Lean): let $a$ be a knot, $[l,r)$ the first occupied bin after $a$, $a<w<r$, $c$ the number of observations in $[a,w)$, $A=V(w)-V(a)$, $u=V(r)-V(w)$. If $1\le c\le2A-\mu(1+A)$ and $w-z\le\rho\,(r-w)$ and $c'^2\rho^2+2\rho(u+c'+1)\le\frac\mu2$ with $c'$ the number of observations in $[w,r)$, then $q(w-z)\ge\frac\mu2$. So for small $q$ this does not occur. (One $q$ works for all blocks, since $w-z$ is bounded for a fixed sample. Only finitely many $c'$ matter.) By (0.1) $w-z\le\rho(u)(r-w)$ as long as $V(r)\le Y$, and with $\min(u,Y-V(w))$ in place of $u$ in general.

*First gap.* Let $V(w)=b+B+4$. Suppose an occupied bin $[a,r)$ has an observation to the left of $w$ and $r>w$. Its start $a$ is not to the left of $r_0$, since the block is inner. The observations in $[a,w)$ have $y\le b$. So with $A=b-V(a)+B+4$ (H1) gives $c\le\frac32(b-V(a))+B=\frac32A-\frac B2-6$, and
$$2A-\mu(1+A)-c\ge\tfrac38A-\tfrac18+\tfrac B2+6>0 .$$
If $u\ge u_0$, then by (H0) and (H2) $c'\le1+B+2u$ for $u\le h_n$, and $c'\le n$ in general. So (2.1) or the choice of $h_n$ gives a contradiction. So $V(r)<b+B+4+u_0$. (If there is an observation exactly at $r_0$, $c$ may be larger by one. The margin allows this.)

*The place $a$.* Let $[l,r)$ be the bin of $P$ with the observation at $\sigma$. By the first step it has no observation to the left of $w$, so $\sigma$ is its first observation. If there is an occupied bin with an observation to the left, let $a$ be the larger one of $r_0$ and the right end of the last such bin. If this bin starts to the left of $r_0$, then $a=r_0$ or $V(a)<b$. Otherwise the first step gives $V(a)<b+B+4+u_0$. If there is no such bin, let $a$ be the smaller one of $l$ and $w$. In all cases $V(a)\le b+B+4+u_0\le b+G-2M-2$, by the choice of $G$, and $a$ is not inside an occupied bin. $r_0\le a\le l$ holds because the block is inner.

*Second gap.* Let $w'$ be the place with $V(w')=b+G+1$. $[l,r)$ is the first occupied bin after $a$. Suppose $r>w'$ and $u=V(r)-V(w')\ge u_0$. We have $c=1$ and $A\ge2M+3$, so $c\le2A-\frac18(1+A)$. Again $c'\le B+2u$ for $u\le h_n$. This is a contradiction. So $V(r)<b+G+1+u_0\le b+T$. $\square$

**Lemma 7 (the exchange).** Let $a\le l\le x<r$ be places in the region, $x$ the place of the only observation in $[a,r)$, and $V(x)-V(a)\ge M+\frac12$. Then the bin $[l,r)$ costs at least as much as the closed bin $[a,x]$ would cost, that is
$$
\frac{1-2(V(r)-V(l))}{r-l}\ \ge\ \frac{1-2(V(x)-V(a))}{x-a} .
$$

*Proof.* Put $A=V(x)-V(a)$, $A'=V(x)-V(l)\le A$, $d=V(r)-V(x)$. $V$ is concave in the region, since $f$ is nonincreasing. So $x-l\ge\frac{A'}A(x-a)$. By (0.1) $r-x\ge(e^{d/M}-1)(x-z)\ge\frac dM(x-a)$. So
$$
(2A-1)\frac{r-l}{x-a}\ge(2A-1)\Bigl(\frac{A'}A+\frac dM\Bigr)\ge2A'-\frac{A'}A+2d\ge2(A'+d)-1 ,
$$
because $2A-1\ge2M$. $\square$

**Proposition 8 (between two blocks).** Let $b<b'$, $b+T\le b'$, be good inner blocks with the points $\sigma<\sigma'$. Let $\mathbf c^*$ be the only best list of the finite problem for $S$ and the points of $\Xi$ in $[\sigma,\sigma']$, $\xi_0=\sigma$, $\xi_N=\sigma'$. If the tolerance is small enough (depending on the sample), then the occupied bins of $P$ with last observation in $(\sigma,\sigma']$ have the list of counts $\mathbf c^*$.

*Proof.* Let $x,x'$ be the places of $\sigma,\sigma'$, and let $[l,r)$, $a$ and $[l',r')$, $a'$ be as in Lemma 6. By Lemma 6 the bins in question are those between $[l,r)$ and $[l',r')$ and the bin $[l',r')$. Let $C$ be the sum of their costs. $a$ and $r'$ are knots of $P$. Between them put instead: the bin $[a,x+\eta)$, and then a best packing for the finite problem, with ends moved to the right by at most $\eta$ where a point at an end has to be counted on the left, and with an empty bin where there is a gap, also in front of $r'$. As $\eta\to0$ its cost tends to ${\rm cost}[a,x]+W$. So
$$
{\rm cost}[l,r)+C\le{\rm cost}[a,x]+W+2q .
$$
By Lemma 7 $C\le W+2q$. (In Lemma 6 $V(x)-V(a)\ge2M+2$.) Now replace in the list of $P$ the bin $[l',r')$ by $[a',x']$. By Lemma 6 all occupied bins before $[l',r')$ end at $a'$ or to the left of it. This gives a packing of the finite problem with the same list $\mathbf c$. By Lemma 7 its cost is at most $C$. So $W_{\mathbf c}\le W+2q$. There are finitely many lists, so $\mathbf c=\mathbf c^*$ if $q$ is small. $\square$

**Lemma 9 (no bin from outside).** Let $|\#\{i:X_i\in[a,b)\}-(V(b)-V(a))|\le E$ for all $a<b$, $h\ge3E$, $2h\le Y$ and $2n^2\rho(h)\le\frac{h^2}{16}$. If the tolerance is small, no bin of $P$ that starts to the left of $r_0$ reaches a place with $V\ge2h$.

This is [S, Lemma D1], in Lean as `no_cross`. With $E=4n^{2/3}$ the first condition holds off an event of probability $o(1)$ (`err_fail`). So with $b_n=24n^{2/3}$ all blocks with $b\ge b_n$ and $b+T+h_n<Y$ are inner, if $Y\ge b_n$ and $n$ is large.

*In Lean:* `block_goal` (`ProfileBlock*.lean`), all of this section, with one tolerance for all blocks: there are finitely many triples of two points and a list. Lemma 2 is not needed here.

## 3. The law of large numbers

$\Xi$ is a Poisson process of rate one on $(0,\infty)$ first.

**Constant $B$.** For $b\ge0$ the event (H1) and the event (H2), with $u$ up to $\infty$, have probability at least $\frac12$ each, if $B$ is a large absolute constant. The probability that (H1) fails for some $a\le b-s$, or (H2) for some $u\ge s$, is at most $Ce^{-cs}$. (H0), (H1), (H2) are independent, since they use disjoint intervals. ((H1) uses $(0,b]$ and (H0) uses $[b,b+T)$. A point at $b$ has probability zero.) So a block is good with probability at least $p_0=p_0(M)>0$.

**Stretches.** Let $L$ be a large multiple of $T$. A block $b=jT$ *belongs* to the stretch $I=(iL,(i+1)L]$ if $[b-\sqrt L,b+T+\sqrt L]\subset I$. It is *locally good* if (H0) holds, (H1) for all $a\in I$, $a\le b$, and (H2) for all $u$ with $b+T+u\in I$. So this depends on $\Xi\cap I$ only. Let $\sigma^-\le\sigma^+$ be the points of the first and of the last locally good block of the stretch.

* $N_I=\#\Xi\cap I$. $\ {\rm edge}_I$ is the number of points of $\Xi\cap I$ outside of $(\sigma^-,\sigma^+]$. If there are no two locally good blocks, ${\rm edge}_I=N_I$.
* $Z^k_I(\lambda)$ is the number of entries $k$ in $\mathbf c^*_\lambda$ for the points in $[\sigma^-,\sigma^+]$, and $Z^*_I(\lambda)$ the length of this list. They are 0 if there are no two locally good blocks, or if the best list is not unique.
* $e^k_L(\lambda)=\mathbb EZ_I^k(\lambda)$. This does not depend on $I$, because a shift of $y$ multiplies $e^{y/\lambda}$ by a constant.

**Lemma 10.** $\mathbb E\,{\rm edge}_I\le\eta_1(L)L$ with $\eta_1(L)\to0$, for fixed $M$. The probability that some locally good block of $I$ does not satisfy (H1) for all $0\le a\le b$, or (H2) for all $u\ge0$, is at most $\eta_1(L)$.

*Proof.* The second claim is the bound $\frac LT\,Ce^{-c\sqrt L}$. For the first take $J$ blocks at distances $JT$ from each other. With the guards (H1), (H2) cut off at distance $\frac J3$ their events are independent. So none is good with probability at most $(1-p_0)^J+JCe^{-cJ/3}=:\epsilon_J$. Do this at the left and the right end of the stretch, just after the distance $\sqrt L$, with $J^2T\le\sqrt L$. So off an event of probability $2\epsilon_J$ the edge has at most the points of two intervals of length $3\sqrt L$. Off this event use $N_I$ and the Cauchy-Schwarz inequality: $\mathbb E(N_I;\cdot)\le2L\sqrt{2\epsilon_J}$. $\square$

**Proposition 11.** Let $f$ be a density and $z,r_0,r_1$ regions as in section 0, depending on $n$, with fixed $M$. Let $J_n=(\alpha_n,\beta_n)$ be intervals with $24n^{2/3}\le\alpha_n$, $\beta_n+2h_n<Y_n$, $\beta_n+2h_n\le\frac n2$ and $\beta_n-\alpha_n\to\infty$. Let $0<\varepsilon\le\lambda_n\le M$ on $J_n$, and let
$$
\sup\{|\lambda_n(y)-\lambda_n(y')|:\ y,y'\in J_n,\ |y-y'|\le L\}\to0\qquad\text{for each }L . \tag{3.1}
$$
For each large $L$ and each $k\in\{*,1,2,\dots\}$, for all large $n$ the following holds with probability at least $1-\eta(L)$: all $P$ close enough to the least loss satisfy
$$
\Bigl|D_k(P;J_n)-\int_{J_n}\tfrac1L\,e^k_L(\lambda_n(y))\,dy\Bigr|\le\eta(L)\,|J_n| .
$$
Here $\eta(L)\to0$ depends on $L$, $M$, $\varepsilon$ only.

*Proof.* *Transfer.* The points of $\Xi$ in $(0,\beta_n+2h_n]$ come from a sample. Every event about them has at most $C$ times its probability for the Poisson process (`sample_le` in Lean, an absolute constant $C$, outer measures, any property of the points). So upper bounds of probabilities may be proved for the Poisson process. The tolerance may depend on the sample: there are finitely many stretches, blocks and lists.

*One stretch.* Take the stretches $I\subset J_n$. Their number is $\sim|J_n|/L\to\infty$. Let $\lambda_I$ be the value of $\lambda_n$ at the left end of $I$. By (0.1)
$$
\frac{S'(y)}{S'_{\rm model}(y)}={\rm const}\cdot\frac{\lambda_I}{\lambda_n(y)}\exp\int\Bigl(\frac1{\lambda_n}-\frac1{\lambda_I}\Bigr),
$$
so on $I$ $S$ is $\kappa_n$-close to the model $\lambda_I$, with $\kappa_n\to0$ by (3.1), uniformly in $I$. Call $I$ *bad* if a locally good block of $I$ is not good, or if for two points of $\Xi\cap I$ the best list for $S$ is not unique or not $\mathbf c^*_{\lambda_I}$. By Lemmas 5 and 10 this has probability at most $2\eta_1(L)$ for large $n$. If $I$ is not bad and has two locally good blocks, Proposition 8 gives that the bins of $P$ with last observation in $(\sigma^-,\sigma^+]$ have the list $\mathbf c^*_{\lambda_I}$. So always
$$
|D_k(P;I)-Z_I^k(\lambda_I)|\le{\rm edge}_I+N_I\mathbf 1_{I\text{ bad}} .
$$
The mean of the right side is at most $\eta_1L+2L\sqrt{2\eta_1}$. Sum over $I$ and use Markov's inequality: the sum is at most $\sqrt{\eta_2(L)}\,|J_n|$ off an event of probability $\sqrt{\eta_2(L)}$, with $\eta_2=\eta_1+2\sqrt{2\eta_1}$. No independence is needed here. (If "bad" is not measurable, use a measurable hull for each $I$.)

*Main term.* The $Z^k_I(\lambda_I)$ are measurable functions of $\Xi\cap I$ by Lemma 1. So they are independent, with second moments at most $2L^2$. By Chebyshev $\sum_IZ_I^k(\lambda_I)=\sum_Ie_L^k(\lambda_I)+o(|J_n|)$ in probability. $e^k_L$ is continuous (next lemma), so $\sum_Ie^k_L(\lambda_I)=\int_{J_n}\frac1Le^k_L(\lambda_n)dy+o(|J_n|)$ by (3.1). The incomplete stretches at the ends hold $O(L)$ points. So $\eta(L)=(C+2)\sqrt{\eta_2(L)}$ will do. $\square$

**Lemma 11a (many bins).** Under the same assumptions there is $c=c(M,\varepsilon)>0$ such that for all large $n$, with probability at least $\frac12$, all $P$ close enough to the least loss satisfy $D_*(P;J_n)\ge c\,|J_n|$.

*Proof.* Each good block $b$ gives a bin with last observation $\sigma_b$, by Lemma 6. The numbers of locally good blocks in the stretches are independent. By Chebyshev there are at least $\frac{p_0}{2T}|J_n|$ of them with a probability that tends to one, for large $L$. By Lemma 10 and Markov at most $\frac{\sqrt{\eta_1}}T|J_n|$ of them are not good, off an event of probability $\sqrt{\eta_1}$. Take $L$ large. $\square$

**Lemma 12.** $e_L^k$ is continuous on $(0,\infty)$, for each $k\in\{*,1,2,\dots\}$.

*Proof.* By Lemma 5, as $\lambda\to\lambda_0$ the best lists for $\lambda$ and $\lambda_0$ agree for all pairs of points off an event of small probability. Use $Z\le N_I$ and the Cauchy-Schwarz inequality. $\square$

*In Lean:* `error_law_goal` and `many_goal` (`ProfileLln*.lean`), all of this section, both from one event (`Lln.core`). The route differs: guards are checked on unit cells, and far guards by a union bound, so their independence is not needed. The first and the last isolated point of a stretch replace the estimate at the edges. Bad stretches are handled with $N\le aN^2/L+L/(4a)$.

## 4. The functions $\rho_k$

$L$ is still there. It goes away by applying Proposition 11 to one density with two values of $L$.

**Examples.** For $1<s<2$ let $f_s(x)=\frac{c_s}{x\log^sx}$ on $[e,\infty)$. With $z=0$ and $u=\log x$: $\lambda_n=c_snu^{-s}$, so $\lambda_n=\lambda$ at $u=(c_sn/\lambda)^{1/s}$, and $dy=\lambda_n\,du$. The part of the line where $\lambda_n\in[\lambda_0,\lambda_1]$ has $y$-length ${\rm const}\cdot n^{1/s}$. All assumptions of Proposition 11 hold for this part if $s<\frac32$, with $r_0$ at $\lambda_n=M:=2\lambda_1$ and $r_1=\infty$. ((3.1): $|\frac{d\lambda_n}{dy}|=\frac su\to0$.)

**Proposition 13.** There are continuous functions $\rho_k:(0,\infty)\to[0,1]$, $k\in\{*,1,2,\dots\}$, with $\rho_*=\sum_{k\ge1}\rho_k>0$, such that $\frac1Le_L^k\to\rho_k$ uniformly on compact sets as $L\to\infty$. So Proposition 11 holds in the form
$$
D_k(P;J_n)=\int_{J_n}\rho_k(\lambda_n(y))\,dy+o(|J_n|)\quad\text{in probability, uniformly in }P .
$$

*Proof.* The definitions of blocks, and so $e_L^k$, depend on $M$. (A region with the bound $M$ is also one with the bound $2M$. For $\lambda_n\le M$ use the blocks for $2M$.) Fix $0<\varepsilon<M$ first. Let $\lambda_0\in[\varepsilon,\frac M2]$, and apply Proposition 11 to $f_{5/4}$, with $J_n$ the part with $\lambda_n\in[\lambda_0,(1+\kappa)\lambda_0]$. For two values $L,L'$ with $\eta(L)+\eta(L')<1$ the two events have a common sample for large $n$, and near fits exist for every tolerance (`ae_links`). So
$$
\Bigl|\frac{e_L^k(\lambda_0)}L-\frac{e_{L'}^k(\lambda_0)}{L'}\Bigr|\le\eta(L)+\eta(L')+\omega(\kappa),
$$
where $\omega(\kappa)\to0$ as $\kappa\to0$, for fixed $L,L'$, by continuity. ($|J_n|$ cancels.) So the sequence is uniformly Cauchy on $[\varepsilon,\frac M2]$, and the limit is continuous. The limit does not depend on $M$: it is the limit in probability of $D_k(P;J_n)/|J_n|$ as $n\to\infty$ and then $\kappa\to0$, for which no $M$ is needed. And for $\delta>0$ the probability that $D_k(P;J_n)$ and $\int\rho_k$ differ by more than $\delta|J_n|$ has an upper limit of at most $\eta(L)$ for all large $L$, so it tends to zero. $\rho_k\le1$, since $Z\le N_I$.

*Sum.* A list has at most $\frac{N_I}K$ entries that are larger than $K$. So $0\le\rho_*-\sum_{k\le K}\rho_k\le\frac1K$.

*Positive.* By Lemma 11a the mean of $\rho_*$ over $J_n$ is at least $c(M,\varepsilon)$. Let $\kappa\to0$. $\square$

**Lemma 14 (large $\lambda$).** $\rho_*(\lambda)\le C\lambda^{-1/3}$ for all $\lambda>0$.

*Proof.* Take $f_{5/4}$ and $J_n$ as above, with $\kappa=1$ and $\lambda_0=\lambda$. $J_n$ is an interval of $u$ of length $v_n\to\infty$, and $|J_n|\ge\lambda v_n$. Cut it into unit intervals of $u$. (The bound in `MeetD` is nonnegative almost surely, since near fits exist.) By `few_goal` the mean number of bins that meet $J_n$ is at most $(v_n+1)C(2e\lambda)^{2/3}$. It is at least $\frac12\int_{J_n}\rho_*dy$ for large $n$. So some $\lambda'\in[\lambda,2\lambda]$ has $\rho_*(\lambda')\le C'\lambda^{-1/3}$. Do the same with small $\kappa$ in place of 1: the bound holds for some $\lambda'\in[\lambda,(1+\kappa)\lambda]$, with the same $C'$. Let $\kappa\to0$ and use continuity. $\square$

**Lemma 15 (small $\lambda$).** Let $q_k$ be the sparse law, $q_*=1$, and $w(\lambda)=\lambda^{-20/21}$. For every $\kappa\in(0,\frac12)$ and $k\in\{*,1,2,\dots\}$, as $s\to0$
$$
\int_{(1-\kappa)s}^s\rho_k(\lambda)w(\lambda)d\lambda\Big/\int_{(1-\kappa)s}^sw(\lambda)d\lambda\ \to\ \frac{\sqrt e}2q_k .
$$

*Proof.* Take the example $f_{21/20}$. There $dy=\lambda_ndu$ and $u\propto\lambda_n^{-20/21}$, so $dy\propto w(\lambda)d\lambda$. Let $J$ be the part with $\lambda_n\in[(1-\kappa)s,s]$. Let $Y_s$ be the $y$-length of $\{\lambda_n\le s\}$. It is of order $n^{20/21}$, so `Sparse.frame_goal` applies to $\{\lambda_n\le s\}$ and to $\{\lambda_n\le(1-\kappa)s\}$: given $\epsilon$, for all $s\le\delta(\epsilon)$ and large $n$, with probability at least $1-2\epsilon$, $D_k$ is within $\epsilon Y_s$ of $\frac{\sqrt e}2q_kY_s$, and the same for $(1-\kappa)s$. Subtract. $|J|=c_\kappa Y_s$ with $c_\kappa>0$. Compare with Proposition 13. $\square$

## 5. The laws $\pi^{(p)}$

For $1<p<\frac32$ put
$$
\Phi_k(p)=\int_0^\infty\rho_k(s)\,s^{-1/p}\,ds,\qquad\pi^{(p)}_k=\frac{\Phi_k(p)}{\Phi_*(p)},\qquad\pi^{(1)}=q .
$$
(With $\psi_k(s)=s\rho_k(s)$ this is the formula in [CT].)

**Lemma 16.** $0<\Phi_*(p)<\infty$, $\sum_{k\ge1}\pi_k^{(p)}=1$, and $p\mapsto\pi_k^{(p)}$ is continuous on $[1,\frac32)$.

*Proof.* Near 0 use $\rho\le1$ and $\frac1p<1$. Near $\infty$ use Lemma 14 and $\frac13+\frac1p>1$. Continuity for $p>1$ by dominated convergence. Let $p\downarrow1$. $\int_1^\infty\rho_*s^{-1/p}ds$ stays bounded. For small $\delta$ and $\kappa$ cut $(0,\delta)$ into the intervals $[(1-\kappa)^{j+1}\delta,(1-\kappa)^j\delta]$. On each of them $s^{-1/p}/w(s)$ is constant up to a factor $1+O(\kappa)$. So by Lemma 15 $\int_0^\delta\rho_ks^{-1/p}ds=\bigl(\frac{\sqrt e}2q_k+O(\kappa)+o_\delta(1)\bigr)\int_0^\delta s^{-1/p}ds$, and the last integral tends to $\infty$ as $p\downarrow1$. So $\pi_k^{(p)}\to q_k$. $\square$

*In Lean:* `profile_of` (`ProfileRho*.lean`, section 4) and `laws_goal` (`ProfileLaws*.lean`, section 5). In the examples $n$ times the mass to the right of a place is a constant times $\lambda_n^{1-1/s}$, exactly. So the comparison with means over $\lambda$ is an equation for each $n$. Near $p=1$ the clean statement is $(1-\frac1p)\,\Phi_k(p)\to\frac{\sqrt e}2q_k$.

## 6. The ends

Let $f$ be in the class with index $p\in(1,\frac32)$. As in [S, section 5] the ends are $\pm\infty$ and the sides of the points where $f$ is not bounded, if $f$ is not zero there. At these ends $f$ falls with the distance $t$ (`dead_or_falls`). All other sides are `Dead` and belong to Lemma 18. An end is written as $t=e^{\pm u}$, $u\to\infty$, $\psi(u)=tf$, and $-\frac{u\psi'(u)}{\psi(u)}\to p_*\in[-\infty,\infty]$ (`exists_drop_lim`).

**Lemma 17.** At each end $p_*\ge1$. The index $p$ is the least $p_*$. Call the ends with $p_*=p$ *leading*.

*Proof.* $\int^\infty\psi\,du<\infty$. For $\sigma>0$ and large $u\le w$
$$
\Bigl(\frac wu\Bigr)^{-p_*-\sigma}\le\frac{\psi(w)}{\psi(u)}\le\Bigl(\frac wu\Bigr)^{-p_*+\sigma} \tag{6.1}
$$
if $p_*<\infty$, and $\psi(u)=O(u^{-A})$ for all $A$ if $p_*=\infty$. On the end $\ell(X)=u+O(1)$. So $\mathbb E\,\ell(X)^q$ over the end is finite for $q<p_*-1$ and infinite for $q>p_*-1$. (In Lean `light_moment` and `rest_moment` give the finite moments for $q\le1$. This is enough, since the index is below $\frac32$.) $\square$

**One leading end.** Let $a_n$ be the solution of $n\psi(a_n)=1$. It exists for large $n$ and is unique if we ask for it far out, where $\psi$ decreases. By (6.1) with $\frac\sigma2$ $a_n\ge n^{1/(p+\sigma)}$ for large $n$, so $a_n\ge n^{2/3+c}$ with some $c>0$. And $a_n\le n^{1/(p-\sigma)}=o(n)$. By integration of $\frac{u\psi'}\psi\to-p$
$$
n\psi(a_nv)\to v^{-p}\quad\text{uniformly on compact subsets of }(0,\infty). \tag{6.2}
$$
Let $0<v<\frac14$.

* *Inside:* $u_0\le u\le2va_n$. Shells of $u$-length one and `few_goal` give at most $C\sum(n\psi(u))^{2/3}\le C\int_{u_0}^{2va_n}\bigl(\frac u{a_n}\bigr)^{-\frac23(p+\sigma)}du\le C'v^{1-\frac23(p+\sigma)}a_n$ bins in mean, if $\frac23(p+\sigma)<1$.
* *Outside:* $u\ge\frac{a_n}v$. At most $n\int_{a_n/v}^\infty\psi\,du\le C'v^{p-\sigma-1}a_n$ observations in mean.
* *Middle:* $2va_n\le u\le\frac{a_n}v$. The region of section 0 is the part $u>va_n$, with $M=2v^{-p}$. At infinite ends $y$ grows with $u$, at poles it falls. The middle is $J_n$. By (6.2) $|J_n|$, and the $y$-lengths of the two parts of the region outside of $J_n$, are of order $a_n$. So $\alpha_n\ge24n^{2/3}$ and $Y_n-\beta_n\ge2h_n$. $\lambda_n$ lies between two positive constants on $J_n$. (3.1): $|\frac{d\lambda_n}{dy}|=\frac{|\psi'|}\psi\le\frac{p+1}u\to0$. $f$ is nonincreasing in $t$ at these ends. By Proposition 13 and (6.2)
$$
D_k(P;J_n)=\int_{2va_n}^{a_n/v}\rho_k(\lambda_n)\lambda_n\,du+o(a_n)=a_n\int_{2v}^{1/v}\rho_k(w^{-p})w^{-p}dw+o(a_n) .
$$
  The integral is $\frac1p\int\rho_k(s)s^{-1/p}ds$ over $v^p\le s\le(2v)^{-p}$. For $v\to0$ it tends to $\frac1p\Phi_k(p)$.

**Lemma 18 (the rest).** All other places together meet $o(\min_ia_n^{(i)})$ bins in mean, the minimum over the leading ends.

*Proof.* Bounded sets away from the ends: $O(n^{2/3})$ by `few_goal`, as in [S, section 5]. An end with $p_*>p$: choose $p<p'<\min(p_*,\frac32)$. Then $\psi(u)\le C(1+u)^{-p'}$. With $a'=n^{1/p'}$ the part $u\le a'$ meets at most $C\sum_{u\le a'}(nu^{-p'})^{2/3}+C\le C'a'$ bins, and the part beyond has at most $Cn(a')^{1-p'}=Ca'$ observations. $a'=o(n^{1/(p+\sigma)})$ if $p+\sigma<p'$. $\square$

*In Lean:* `tails_goal` (`ProfileTails*.lean`). It is shorter in three places. The two exponents $\frac{p+1}2$ and $\frac p2+\frac34$ are enough for the inside and the outside part. (6.2) is needed pointwise only, since $\psi$ is monotone. (3.1) follows from two facts: $u^2\psi(u)$ increases, and places at a distance of at most $L$ have $|u-u'|\le\frac L\varepsilon$.

## 7. The end of the proof

Let the leading ends be $i=1,\dots,N_0$. Ends to the left are reflected, as in [S, section 6]. Let $U$ be the bound of `MeetD` for the number of bins that meet a place outside of the middle parts $J^{(i)}$. By section 6 its mean is at most $\delta(v)\sum_ia_n^{(i)}$ for large $n$, with $\delta(v)\to0$ as $v\to0$. A bin that is counted in no $D_k(P;J^{(i)})$ or in more than one meets a place outside, or it has its first and its last observation in different middle parts. There are fewer than $N_0$ of the second kind. So for $k=*$ and for all $k$
$$\Bigl|D_k(P)-\sum_iD_k(P;J^{(i)})\Bigr|\le U+2N_0 .$$
Given $\epsilon$ choose $v$ with $\delta(v)\le\epsilon^2$, then $n$ large. By Markov's inequality and Proposition 13, with probability at least $1-2\epsilon$ for all $P$ close enough to the least loss, and for $k=*$ and all $k\le K$
$$
\Bigl|D_k(P)-\frac{\Phi_k(p)}p\sum_ia_n^{(i)}\Bigr|\le4\epsilon\sum_ia_n^{(i)} .
$$
So $D_k(P)/m(P)\to\pi_k^{(p)}$ for each $k$. Both are probability vectors, so the convergence is in total variation. $\blacksquare$

The proof also gives the count: $m(P)\sim\frac{\Phi_*(p)}p\sum_ia_n^{(i)}$ in probability.

*In Lean:* `low_of` (`ProfileAssembly*.lean`): `LowContentsLaw` follows from `ProfileGoal` (section 4) and `LawsGoal` (section 5). The case $k=*$ needs no argument of its own, since it is the sum over $k\ge1$.

**Examples and uniqueness.** For $s>1$ the density $f_s(x)=\frac{s-1}{x\log^sx}$, $x>e$, is in the class and has index $s$. So each $p\in(1,\frac32)$ occurs, and the theorem determines the laws $\pi^{(p)}$, $1\le p<\frac32$. *In Lean:* `ex_index`, `ex_law`, `low_law_unique` (`ProfileExample.lean`). `low_laws` puts existence and uniqueness together.
