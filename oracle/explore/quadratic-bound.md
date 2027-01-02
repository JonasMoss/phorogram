# The excess of a pilot is quadratic

*Written by an AI agent. No human has read this. A second AI agent has checked the proofs in sections 2 to 6 and found them correct after small repairs, which are made here ([report](../reviews/quadratic-bound-referee.md)). The conjecture in section 7 and the plans in section 10 are not proved. No literature search was done. It proves most of item 1 of [the second-order note](second-order.md#6-the-theorem-to-aim-for), section 6.*

## The answer

Yes, per natural length. In the local model the excess $x(\eta)$ per unit length of a pilot with slope $1+\eta$ satisfies $c\eta^2\le x(\eta)\le K\eta^2$ for $|\eta|\le\frac14$. On $[0,T]$ the bound $X_T(\eta)\le K\eta^2T$ holds if $T\ge K\log^2(1/|\eta|)$, and for the mean over $T\in[T_0,2T_0]$ for every $T_0\ge1$. For a *single* short $T$ there is an extra term $K|\eta|e^{-c\sqrt T}$ that I cannot remove.

**Why.** Adding a drift to the noise turns the pilot into the oracle of a line with slope $1+\eta$, and a change of scale turns that into the oracle for slope 1. So no density of near-ties is needed. One needs only that the bins at $x$ hardly depend on the noise far away.

## 1. Setting

$W$ is Brownian motion on $[0,T]$. For a partition $P$ into bins $I$ of length $h$ and midpoint $m$ let
$$
N=\sum\frac{(\Delta W)^2}h,\quad B=\sum\frac{h^3}{12},\quad M=\sum\int_I(u-m)\,dW=\sum\Bigl[\tfrac h2(W_l+W_r)-\int_IW\Bigr],\quad S_{p,q}=N+pB+2qM .
$$
So $c=N+B$, $Q=B+M$, and the pilot minimizes $S_{1+2\eta,\eta}$. Edges lie on a mesh of width $\delta=T/N_0$. Let $P_{p,q}$ be the best partition, almost surely unique ([Proposition 2](second-order.md#1-what-is-proved)), $V_T(\eta)=\mathbb E\min S_{1+2\eta,\eta}$ and $X_T(\eta)=V_T(\eta)-V_T(0)-\eta V_T'(\eta)$, with $V_T'=2\mathbb EQ$.

*All edges* means the infimum over all finite partitions. By continuity of paths this $V_T$ is the limit of those on refining meshes. It is concave. We use the one-sided derivative that makes $X_T$ larger. Then $X_T$ bounds the mean excess of every best partition, since $2\mathbb EQ$ lies between the two derivatives. $C\approx0.22$ is the oracle's cost per unit length. $K,c>0$ are absolute and change from line to line.

## 2. Results

All **Paper**.

**Theorem 1.** *There are absolute $K,c,\delta_0>0$ such that for $|\eta|\le\frac14$:*

1. *for $T_0\ge1$ and $T_0/N_0\le\delta_0$, with mesh $T/N_0$ on $[0,T]$: $\ \frac1{T_0}\int_{T_0}^{2T_0}X_T(\eta)\,dT\le K\eta^2T_0$. The same holds with all edges;*
2. *with all edges, for every $T\ge1$: $\ X_T(\eta)\le K(\eta^2T+|\eta|e^{-c\sqrt T})$;*
3. *with all edges, $V_T/T\to v$, and $x(\eta)=v(\eta)-v(0)-\eta v'(\eta)$ satisfies $c\eta^2\le x(\eta)\le K\eta^2$. Also $v'(0)=\frac23C$.*

**Corollary 2 (nearly best is enough).** *If $|\eta|\le\frac18$ and a partition $P$ has $c+2\eta Q\le\min(c+2\eta Q)+\omega$, then $\mathbb E[c(P)-c(P_0)]\le2\mathbb E\omega+2V_T(\eta)-V_T(0)-V_T(2\eta)$, and the last three terms are at most $K(\eta^2T+|\eta|e^{-c\sqrt T})$.*

*Proof.* $c(P)=2(c+2\eta Q)-(c+4\eta Q)\le2\min(c+2\eta Q)+2\omega-\min(c+4\eta Q)$. And $2V(\eta)-V(0)-V(2\eta)=\int_0^\eta(V'(s)-V'(\eta+s))ds\le|\eta||V'(0)-V'(2\eta)|$, which section 6 bounds. $\square$

**Corollary 3 (random slope).** *If the slope error is a random number $Z$, independent of $W$, with $|Z|\le\frac14$, then 1 holds with $\mathbb EZ^2$ in place of $\eta^2$.* (Condition on $Z$.)

## 3. Two identities

**Drift.** Replace $W$ by $W+\beta u^2/2$. Then $N$ becomes $N-2\beta M-\beta^2B$ plus a term that is the same for all $P$, and $M$ becomes $M+\beta B$. Hence
$$
P_{p,q}(W+\beta u^2/2)=P_{p+2q\beta-\beta^2,\;q-\beta}(W).\tag{1}
$$
(Use $\sum m\Delta W=\int u\,dW-M$ and $\sum m^2h=T^3/3-B$.) A *constant* drift $W+\gamma u$ changes no best partition, and neither $B$ nor $M$.

**Scale.** With $u=\lambda t$, $W(u)=\sqrt\lambda\,\widetilde W(t)$, the terms $N,B,M$ on $[0,T]$ are $N,\lambda^3B,\lambda^{3/2}M$ on $[0,T/\lambda]$, with the same number of mesh cells.

Let $a=1+\eta$ and $P^a=P_{a^2,0}$, the oracle for slope $a$. By (1) $P_{1+2\eta,\eta}(W)=P^a(W-\eta u^2/2)$. Let
$$
\Psi(w)=aB(P^a(w))+M(P^a(w),w).
$$
Since $M(P,W-\eta u^2/2)=M(P,W)-\eta B$, we get $\mathbb EQ(P_{1+2\eta,\eta})=\mathbb E\Psi(W-\eta u^2/2)$. Put $F(T)=\mathbb EQ(P_{1,0})$ on $[0,T]$. The scale $\lambda=a^{-2/3}$ gives $\mathbb E\Psi(W)=a\cdot a^{-2}\mathbb EB+a^{-1}\mathbb EM=a^{-1}F(Ta^{2/3})$. So
$$
\tfrac12V_T'(\eta)=a^{-1}F(Ta^{2/3})+\bigl[\mathbb E\Psi(W-\eta u^2/2)-\mathbb E\Psi(W)\bigr].\tag{2}
$$

**Lemma 1 (the bracket).** *It is at most $|\eta|\,T\sup|\mathbb E[\Phi(P_{p,q})W(s)]|$ times an absolute constant. The supremum is over $\Phi\in\{B,M\}$, $s\in[0,T]$, $q=\theta\eta$, $p=a^2-\theta^2\eta^2$, $\theta\in[0,1]$.*

*Proof.* By Cameron and Martin the bracket is $-\eta\int_0^1\mathbb E[\Psi(W-\theta\eta u^2/2)\int u\,dW]\,d\theta$. By (1) the partition in it is $P_{p,q}(W)$ with these $p,q$, and $\Psi=(a-\theta\eta)B+M(W)$ there. Now $\int_0^Tu\,dW=TW(T)-\int_0^TW(s)\,ds$. And $\mathbb E[\Phi W(T)]=0$: it is the derivative of $\mathbb E\Phi(W+\gamma u)$, which is constant. $\square$

## 4. Long bins and distant noise

From here $|\eta|\le\eta_0$ and $|q|\le\eta_0$, $|p-1|\le3\eta_0$ for a small absolute $\eta_0$, except that Lemma 2 needs only $p\in[0.45,2]$, $|q|\le0.3$. This covers $p=1+2\eta$, $q=\eta$ for $|\eta|$ slightly above $\frac14$. A *window* is a mesh interval $w$, with its own best partition. $I_x^w$ is its bin that contains $x$ ($x$ not on the mesh).

**Lemma 2.** *If $\delta\le\frac1{32}$, then $\Pr(|I_x^w|\ge h)\le Ke^{-ch^3}$ for $h\ge1$, uniformly in $w$.*

*Proof.* Let $h=|I_x^w|\ge1$ and let $O$ be the oscillation of $W$ on the bin. Cut it into four mesh pieces of lengths in $[\frac7{32}h,\frac9{32}h]$. This lowers $pB$ by at least $0.035h^3$, raises $N$ by at most $19O^2/h$ and $2qM$ by at most $4|q|hO\le1.2hO$. As the bin was best, $O\ge h^2/100$. For $h\in[2^j,2^{j+1}]$ this has probability at most $Ke^{-c8^j}$. Sum over $j$. $\square$

Let $\varphi_x^w$ be $|I|^2/12$ or $M_I/|I|$ for $I=I_x^w$. Then $B$ or $M$ is $\int_w\varphi_x^wdx$. As $|M_I|\le|I|O$, Lemma 2 bounds all moments of $\varphi_x^w$. In particular $\mathbb E|B|,\mathbb E|M|\le KT$ for $T\ge1$.

**Lemma 3 (distant noise).** *Let $\delta\le\delta_0$. Let $w,w'$ be windows containing $x$ such that on each side of $x$ either they end at the same point, or both reach at least $R\ge1$ beyond $x$. Then $\Pr(I_x^w\ne I_x^{w'})\le Ke^{-c\sqrt R}$.*

**Lemma 4 (a forced cut).** *There are absolute $p_0,\eta_0,\delta_0>0$ such that for $\delta\le\delta_0$, $\ell\ge4$ and every $y$ there is an event $E$, depending only on the increments of $W$ on $[y-\ell-1,y+\ell+1]$, with $\Pr(E)\ge p_0$, on which there is a mesh point $z$, $|z-y|\le1$, with this property: every window that contains $[y-\ell-1,y+\ell+1]$, and whose best partition has no bin of length $\ge\ell/2$ that meets $[y-\ell/2-1,y+\ell/2+1]$, has a cut at $z$.*

*Proof of Lemma 3 from Lemma 4.* On a side where both windows reach $R$ beyond $x$ take $\ell=\sqrt R$ and at least $c\sqrt R$ points $y$ with disjoint noise. Outside an event of probability $(1-p_0)^{c\sqrt R}+KRe^{-c\ell^3}$ one of the events $E$ occurs and there are no long bins (Lemma 2 at $KR$ points). So both partitions have a common cut on each side of $x$ (a common end is one). Between two common cuts both are best for the same problem, so they agree. Small $R$ are covered by $K$. $\square$

**Lemma 5.** *$|\mathbb E[\Phi(P_{p,q})W(s)]|\le K$ for $\Phi\in\{B,M\}$ and all $T\ge1$, $s\in[0,T]$, $\delta\le\delta_0$.*

*Proof.* Fix $x$ and let $w_k=[x-2^k,x+2^k]\cap[0,T]$ (rounded to the mesh), up to the first that is all of $[0,T]$. Write $\varphi^k=\varphi_x^{w_k}$. Let $w_k=[\alpha,\omega]$. A variable $Y$ that depends on the increments in $w_k$ has $\mathbb E[YW(s)]=\mathbb E[Y(W(s\wedge\omega)-W(\alpha))]$ if $s\ge\alpha$, and $0$ otherwise. So always $|\mathbb E[YW(s)]|\le\|Y\|_2\,2^{(k+1)/2}$. If $s\ge\omega$ and $Y=\varphi^k$, it is $\mathbb E[\varphi^k(W(\omega)-W(\alpha))]=0$, by the constant drift.
Let $d=|x-s|$, and start at the largest $k_0\ge0$ with $2^{k_0}\le d/2$, or at $k_0=0$ if $d<2$. In the first case $\mathbb E[\varphi^{k_0}W(s)]=0$, in the second it is at most $K$. By Lemma 3 and the moments $\|\varphi^{k+1}-\varphi^k\|_2\le Ke^{-c2^{k/2}}$. So $|\mathbb E[\varphi_x^{[0,T]}W(s)]|\le K\sum_{k\ge k_0}2^{k/2}e^{-c2^{k/2}}\le Ke^{-c\sqrt d}$. Integrate over $x$. $\square$

## 5. Proof of Lemma 4

Shift $z$ to $0$ and let $W(0)=0$. Here $h$ is a level of $W$, not a length. Fix small numbers in this order: $h=10^{-3}$, then $\theta$, then $\varepsilon$ with $\varepsilon^2\ll\theta$, and $\tau,\delta_0,\eta_0$. Put $\Lambda=10/h$. Let $E_z$ be the event that at mesh points

* (a) $W(u)\le-\Lambda|u|$ for $0<|u|\le\tau$, a sharp peak,
* (b) $W(u)\le-2$ for $\tau\le|u|\le1-\tau$, two wells,
* (c) $W(u)\le h+\varepsilon$ for $1-\tau\le|u|\le1$, and $|W(u)-h|\le\varepsilon(1+|u|)$ for $1\le|u|\le\ell$.

**Its probability.** Right of $z$: the first mesh step is below $-\Lambda\delta-\sqrt\delta$ with probability at least $c$. From there Brownian motion stays below the line $-\Lambda u$ up to $\tau$ and ends in $[-4,-3]$ with probability at least $c\sqrt\delta$ (reflection and Girsanov). Then it follows the tube in (b), (c) with probability at least $c$, also for $\ell=\infty$, since the tube widens linearly. The left side is independent. So $\Pr(E_z)\ge c\delta$. For two points $z,z'$ with $|z-z'|\le\tau$ the events exclude each other by (a). There are at least $c\tau/\delta$ mesh points with $|z-y|\le\tau/2$. So their union $E$ has probability at least $p_0$, whatever $\delta$ and $\ell$.

**First comparison.** Let $P$ be best for its window, $l_0=-1-X$ its last cut $\le-1$ and $r_0=1+Y$ its first cut $\ge1$. They exist within $[-\ell,\ell]$. Let $P'$ have the cuts of $P$ outside $(l_0,r_0)$, the cut $0$, and, if $X\ge\theta$, the last mesh point before $-1$ and a cut that halves the rest of $[l_0,-1]$. The same on the right. Let $N_P,B_P$ be the parts of $N,B$ in $[l_0,r_0]$. For $P'$,
$$
N\le2h^2+\upsilon(1+X^3+Y^3),\qquad B\le\tfrac16+\tfrac{X^3+Y^3}{48}+\upsilon(1+X^3+Y^3).
$$
Here $\upsilon$ is as small as we like by the choice above. In $2q(M_P-M_{P'})$ only the trapezoids count, as $\int W$ cancels. If $-D$ is the lowest value of $W$ at a cut of $P$, then $N_P\ge4(D-\varepsilon(2+X+Y))_+^2/(2+X+Y)$. So $|2q(M_P-M_{P'})|\le\upsilon(1+X^3+Y^3+N_P)$. Also $12B_P\ge X^3+Y^3+12\kappa$, where $12\kappa$ is the sum of the cubes of the lengths $|I\cap[-1,1]|$, as $(x+y)^3\ge x^3+y^3$. So $S(P)-S(P')$ is at least
$$
(1-\upsilon)N_P+(\tfrac1{16}-\upsilon)(X^3+Y^3)+\kappa-\tfrac16-2h^2-\upsilon .
$$

* *No cut in $|u|<1-\tau$.* Then $\kappa\ge\frac23-\upsilon$, and this is positive.
* *A cut in a well*, at a level $\le-2$. Then $N_P\ge4(2-\varepsilon(2+X+Y))_+^2/(2+X+Y)$, and with $\kappa\ge0$ and $X^3+Y^3\ge\frac14(X+Y)^3$ this is positive.

Both are impossible. So *there are cuts $n_1<\dots<n_k$ in $|u|\le\tau$, and no others in $|u|<1-\tau$.* Then $\kappa\ge\frac16-\upsilon$, hence $N_P\le3h^2$ and $X,Y\le4h^{2/3}$.

**The neighbours are higher.** Let $l'\le-1+\tau$ be the cut before $n_1$, and $A=W(l')$. Then $A>h/4$. This is clear if $l'=l_0$. Otherwise $A\le h/4$ would give $N_P\ge(h/2)^2/(5h^{2/3})=h^{4/3}/20>3h^2$. The same on the right.

**Second comparison.** Replace $n_1,\dots,n_k$ by the one cut $0$. Put $v_i=-W(n_i)\ge\Lambda|n_i|$. The bin from $l'$ has length between $1-2\tau$ and $1.1$, and $A\le2h$. Its noise falls by at least $2Av_1/1.1-8h^2|n_1|$ and $pB$ rises by at most $0.4|n_1|$. In total this gains at least $v_1(0.45h-1/\Lambda)\ge0.2\,hv_1$. The same with $v_k$ on the right. The bins between the $n_i$ had $N,B\ge0$. All cuts of $P$ in $[l_0,r_0]$ have $|W|\le2h$, as $N_P\le3h^2$ bounds $D$. So the trapezoids change by at most $K(v_1+v_k)$, also when some $v_i$ between is larger than $v_1+v_k$, since $n_k-n_1\le(v_1+v_k)/\Lambda$, so $2qM$ rises by at most $K\eta_0(v_1+v_k)\le0.1\,h(v_1+v_k)$. So the score falls unless $v_1=v_k=0$, that is $n_1=n_k=0$. As $P$ is best, $0$ is a cut of $P$. $\square$

## 6. Proof of Theorem 1

**Reduction.** $V_T'$ is decreasing, so $X_T(\eta)=\int_0^\eta(V_T'(s)-V_T'(\eta))ds\le|\eta|\,|V_T'(0)-V_T'(\eta)|$. By Lemma 2 this is at most $K|\eta|T$ for $|\eta|\le\frac14$, which is enough for $|\eta|\ge\eta_0$. For $|\eta|\le\eta_0$, (2) and Lemmas 1 and 5 give, if $\delta\le\delta_0/2$,
$$
\tfrac12|V_T'(0)-V_T'(\eta)|\le|F(T)-a^{-1}F(Ta^{2/3})|+K|\eta|T .\tag{3}
$$

**Part 1.** $|F(T)|\le KT$. The number of cells is the same for all $T$, so $\int_{T_0}^{2T_0}a^{-1}F(Ta^{2/3})\,dT=a^{-5/3}\int F$ over $[a^{2/3}T_0,2a^{2/3}T_0]$. This differs from $\int_{T_0}^{2T_0}F$ by at most $K|\eta|T_0^2$. Since the sign of $V_T'(0)-V_T'(\eta)$ does not depend on $T$, the mean of (3), without absolute values inside, is at most $K|\eta|T_0$. Let $N_0\to\infty$ and use Fatou: derivatives of concave functions converge where the limit is differentiable, and the other $\eta$ follow by monotonicity, from values slightly farther from $0$.

*No kink at 0.* A bound on $X_T$ alone does not exclude a kink. But we have just bounded the mean over $T$ of $|V_T'(0)-V_T'(\pm\eta)|$ on each mesh. Add the two bounds and refine the mesh: with all edges the mean of $V_T'(-\eta)-V_T'(\eta)$ is at most $K|\eta|T_0$ for almost every small $\eta$. It is at least the mean of $V_T'(0-)-V_T'(0+)$, which is therefore $0$. So $V_T$ is differentiable at $0$ for almost every $T$.

**Part 2.** On one mesh of width $\delta$, for $T<T'\le2T$,
$$
|F(T')-F(T)|\le K(T'-T)+Ke^{-c\sqrt T} .\tag{4}
$$
Indeed $F=\int_0^T\mathbb E\varphi_x\,dx$. For $x\le T/2$ compare the windows $[0,T]$ and $[0,T']$ by Lemma 3. Compare the points at the same distance $\le T/2$ from the right end in the same way. What is left has length $T'-T$. Now let $\delta\to0$. For almost every $T$, $F$ tends to $\frac12V_T'(0)$ on every refining sequence of meshes, so (4) holds in the limit for almost all $T,T'$ with rational $T'/T$. Use it in (3) for $T'=Ta^{2/3}$, with $a^{2/3}$ from the dense set of rational values. (If $T'<T$, exchange them. $T'$ may be slightly below $1$, which changes only constants, here and above.) This gives $|V_T'(0)-V_T'(\eta)|\le K(|\eta|T+e^{-c\sqrt T})$ for almost every $T$, and by monotonicity for all $|\eta|\le\eta_0$. Since $V_T(\eta)$ is continuous in $T$, $X_T$ satisfies the bound for every $T$.

**Part 3.** $V_T$ is subadditive in $T$ and $|V_T|\le KT$, so $V_T/T\to v$. Part 2 for $\pm\eta$ gives $v'(-\eta)-v'(\eta)\le K|\eta|$ in the limit. So $v$ has no kink at $0$, $|v'(0)-v'(\eta)|\le K|\eta|$ and $x\le K\eta^2$. For the lower bound let $G(p,q)$ be the limit of $\frac1T\mathbb E\min S_{p,q}$. It is concave, and even in $q$, because $W\to-W$ changes only the sign of $M$. So $G(p,q)\le G(p,0)=Cp^{1/3}$ and
$$
v(\eta)\le C(1+2\eta)^{1/3},\qquad v(0)=C .
$$
As $v$ has no kink, $v'(0)=\frac23C$. Let $\eta>0$ (the other sign is the same) and $y(\eta)=C+\frac23C\eta-v(\eta)$. It is convex, $y'(s)\le Ks$, and $y(\eta)\ge\frac13C\eta^2$ for small $\eta$, so $y'(\eta)\ge y(\eta)/\eta\ge\frac13C\eta$. Hence $x(\eta)=\int_0^\eta(y'(\eta)-y'(s))ds\ge\int_0^\eta(\frac13C\eta-Ks)_+ds=c\eta^2$. For larger $\eta$ use that $x$ does not decrease. $\square$

## 7. The constant

If $x(\eta)=\chi\eta^2+o(\eta^2)$, the last argument gives $\chi\ge\frac49C\approx0.10$. And (2) suggests
$$
\chi=\frac C9+k,\qquad k=-\lim\mathbb E[M(P_{1,0})\,W(s)]\quad(s,\ T-s\to\infty)
$$
(**Conjecture**). On a fixed mesh the limit $k$ exists by section 4. What is missing is that the covariances are continuous at $(p,q)=(1,0)$ *uniformly in the mesh*. Uniqueness of the best bins with all edges should give this.

## 8. Checks

**Simulation**, [program](../sim/quadratic-bound/check.cpp), [output](../sim/quadratic-bound/output.txt), [commands](../sim/quadratic-bound/run.sh).

* Identity (1): the same bins in 2000 of 2000 random cases, score identity exact to $10^{-13}$.
* Lemma 4: in 20,000 random paths with (a) to (c) all best partitions cut at the peak. Without the wells none do. This used $\eta_0=10^{-6}$.
* Lemma 5: $\mathbb E[MW(s)]$ at $s=T/2$ is $-1.28,-2.16,-2.48,-2.48$ for $T=4,8,16,32$ (errors up to $0.07$), and $0$ at $s=T$. So it is bounded, and $k\approx2.48$ on the mesh $\frac1{16}$ used.
* So $\chi\approx2.5$. Directly, $X_T/(\eta^2T)$ at $T=32$ and $\eta=\pm0.02$ is $2.29$ and $2.59$.
* Lemma 3: the bin at $x$ changes with probability $0.38,0.14,0.02$ for windows of radius $3.8,5.7,8.5$.
* Short $T$: $X_T/(\eta^2T)$ is $0.06$ to $0.07$ at $T=1$ and about $0.3$ at $T=2$, for $|\eta|$ from $0.02$ to $0.2$. So the extra term in part 2 seems to come from the proof.

## 9. What did not work, and doubts

* **Drift alone** on all of $[0,T]$ with Cauchy and Schwarz gives $K\eta^2T^2$, as $\int u\,dW$ has variance $T^3/3$. Lemma 5 repairs this.
* **Forcing cuts at block ends** costs $O(1)$ per block, and not $O(\eta^2)$.
* **Density of near-ties.** A drift does not separate two partitions with equal heights at the moved edge. The change of scale does this, but it cannot be written as a drift.
* **Short $T$.** One needs that $F$ is Lipschitz in $T$ without the term $e^{-c\sqrt T}$ in (4).
* **Least certain:** Lemma 4, above all the first comparison and the uniform probability. The constants are absurdly small, so $K$ is of no practical use.

## 10. Next step

**Slope error that varies.** Let the pilot be $u+\eta\psi(u)$ with $|\psi'|\le1$. The drift step works as before and leaves the oracle of a line with slope $1+\eta\psi'(u)$. But the change of scale is then different at each place, and is no longer an identity. What is missing is one statement: *if $p$ in $S_{p,0}$ varies with $u$ and changes by at most $\eta$, then $\mathbb E\varphi_x$ changes by at most $K\eta$.* Without it, Corollary 2 gives an excess of at most $K(\eta^2+\rho)T$ plus ends if the slope error stays within $\rho$ of the constant $\eta$. This is linear in $\rho$. The same gap stops independent errors in blocks.

**For densities**, to get $o(\frac1n)$ uniformly over $\mathcal F_\beta$, $\beta>\frac74$ ([problem 8](../open-problems.md#a-the-next-term)), one needs besides:

1. The statement above for a slope and a noise level that both vary, as $f'$ and $f$ do. Here $f'\ge a$ makes the natural length bounded and the relative slope error $\eta=(g'-f')/f'$ small.
2. The excess for the sample itself. Replacing the sample by Brownian motion, or $f$ by its tangent, changes scores by about $n^{-1/3}$ per natural length. Corollary 2 charges this linearly, and $o(n^{-1/3})$ is wanted. So the argument must be run with counts, where a drift becomes a change of density.
3. A pilot from the same data. Lemma 1 treats $\eta$ as fixed. A split sample, or a pilot that hardly depends on the noise nearby, would do.

$f'\ne0$ enters in three places: the change of scale ($\lambda=a^{-2/3}$), Lemma 2, where the bias must punish long bins, and the smallness of $\eta$. The drift step does not need it.
