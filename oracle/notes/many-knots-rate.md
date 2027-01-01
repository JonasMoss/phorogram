# The rate for many knots

**Status.** Complete proofs on paper, written by an AI agent. Two other agents refereed them, one the [upper bound](../reviews/many-knots-upper-referee.md) (Theorems 1 and 3) and one the [lower bound](../reviews/many-knots-lower-referee.md) (Theorem 2). Neither found an error in a proof. Their small repairs are made here. No human has read the proofs. Theorem 2 is also proved in Lean, by [another argument](#55-the-proof-in-lean) that covers every $G\ge T$. The upper bound for equal grids is proved in Lean too, for all $n\ge1$ and $G\ge T$, again by [another argument](#45-the-proof-in-lean). Theorem 1 for general $d$-fine sets is **Paper**. The simulation in section 6 (two linear densities, equal grids) agrees with both halves. For $n=10^3$ it also shows the break at $G\approx n$.

Notation: $T=n^{1/3}$. $f$ is a density in $H^1[0,1]$, $Q=\int f'^2$, $V=\int|f'|\le\sqrt Q$, $M=\sup f$, so $1\le M\le1+\sqrt Q$. $X_1,\dots,X_n$ is the sample, $F_n$ and $F$ are the distribution functions and $E=F_n-F$. The loss of a partition $\pi$ is $L(\pi)=\int(H_\pi-f)^2$. $L_*$ is the infimum over all finite partitions, $L_S$ the infimum over those with knots in $S$, and $L_G=L_S$ for $S=\{0,\frac1G,\dots,1\}$. We always assume $0,1\in S$. Call $S$ **$d$-fine** if it meets every closed interval of length $d$ in $[0,1]$.

Everything is easier to read without scaling: $n^{-2/3}(G/T)^{-1/2}=(nG)^{-1/2}$.

## 1. Results

**Subsequent result.** For $G\ge n$ see the
[upper](grid-excess-upper.md) and [lower](grid-excess-lower.md) proofs
and their [AI review](../reviews/grid-excess-ref.md). For a fixed
nonuniform $H^1$ density and $n$ sufficiently large, the optimal
expected excess over deterministic menus of at most $G+1$ points
and that of the equal grid both have order
$$
 \begin{cases}
 (nG)^{-1/2}, & n^{1/3}\le G\le n,\\
 G^{-1}, & G\ge n .
 \end{cases}
$$
The two orders agree at $G=n$. No asymptotic leading constant is claimed.

**Theorem 1 (upper bound).** There is $K$ that depends only on $Q$ such that for every $n\ge1$ and $\frac1n\le d\le n^{-1/3}$ there is a function $R\ge0$ of the sample with
$$\mathbb ER\le K\Bigl(\frac dn\Bigr)^{1/2}\qquad\text{and}\qquad L_S\le L_*+R\ \text{ for every }d\text{-fine }S,\text{ almost surely.}$$
The set $S$ may depend on the sample. In particular $\mathbb E(L_G-L_*)\le K(nG)^{-1/2}$ for $T\le G\le n$.

**Theorem 2 (lower bound).** Let $f\in H^1[0,1]$ be a density that is not uniform, and $C_0\ge1$. There are $c>0$ and $n_0$, depending on $f$ and $C_0$, such that for all $n\ge n_0$, all $T\le G\le C_0n$ and every set $S$ of at most $G+1$ points that is fixed before the sample is seen
$$\mathbb E(L_S-L_*)\ge c\,(nG)^{-1/2}.$$

**Corollary.** For every $f\in H^1[0,1]$ that is not uniform there are $0<c_f\le C_f$ and $n_f$ with
$$c_f(G/T)^{-1/2}\le n^{2/3}\,\mathbb E(L_G-L_*)\le C_f(G/T)^{-1/2}\qquad(n\ge n_f,\ T\le G\le n).$$

<a id="in-lean"></a>**Lean** for the lower half ([`menu_excess`](../lean/MenuOrder/Main.lean)): *let $f\in H^1[0,1]$ be a density that is not uniform. There are $c>0$ and $n_0$ such that for all $n\ge n_0$, all integers $G\ge T$ and every set $M\subset[0,1]$ of at most $G$ points that is fixed before the sample is seen, $\mathbb E(L_{M\cup\{0,1\}}-L_*)\ge c\min\{(nG)^{-1/2},G^{-1}\}$.* This contains Theorem 2 for every $C_0$ and the theorem of [the other note](grid-excess-lower.md). [`menu_excess_ranges`](../lean/MenuOrder/Main.lean) states the two ranges apart. The hypotheses are checked for $f=\frac12+x$.

**Lean** for the upper half ([`grid_upper`](../lean/MenuOrder/Upper.lean)): *let $f\in H^1[0,1]$ be a density. There is $C>0$ such that for all $n\ge1$ and all integers $G\ge T$, $\mathbb E(L_G-L_*)\le C\min\{(nG)^{-1/2},G^{-1}\}$.* [`grid_order`](../lean/MenuOrder/Upper.lean) states both halves together, for $f$ not uniform. This contains the corollary, and Theorem 3 with the exact order in place of its bounds in the mean.

**Lean** for uneven menus ([`menu_upper`](../lean/MenuOrder/Menus.lean)): *let $f\in H^1[0,1]$ be a density. There is $C>0$ such that for all $n\ge1$, all $0<d\le n^{-1/3}$ and every $d$-fine set $S$ that is fixed before the sample is seen, $\mathbb E(L_S-L_*)\le C\min\{(d/n)^{1/2},d\}$.* Equal grids are the case $d=\frac1G$. [`menu_order`](../lean/MenuOrder/Menus.lean) adds the lower bound for finite $S$. Not in Lean: that $C$ depends only on $Q$, the variable $R$ of Theorem 1 that serves all $d$-fine sets at once, and the statement in probability in Theorem 3(b).

**Lean** for the case of fixed $\lambda$ ([`excess_order`](../lean/MenuLower/Order.lean)): *for $f\in H^1[0,1]$ not uniform there are $c,K>0$ such that for all large $\lambda$ and then all $n\ge n_0(\lambda)$, with $G=\lfloor\lambda T\rfloor$, $\mathbb EL_G-\mathbb EL_*\le K(nG)^{-1/2}$, and $\mathbb EL_S-\mathbb EL_*\ge c(nG)^{-1/2}$ for every menu $S$ of $G$ points besides $0,1$.* This follows from the limits for fixed $\lambda$, not from the proofs below.

**Theorem 3 (beyond $n$).** (a) $\mathbb E(L_G-L_*)\le\frac Kn\bigl(\frac nG\bigr)^{1/100}$ for $G\ge n$. (b) With probability at least $1-Mn^2/G$, $L_G-L_*\le K/G$. Also $\mathbb E(L_G-L_*)\le Kn^2/G$. $K$ depends only on $Q$.

*What happens near $G=n$.* The range in the corollary may be extended to $G\le C_0n$ for any fixed $C_0$, by Theorem 1 with $d=\frac1n$ for the upper half. It cannot be extended to all $G$: by Theorem 3(b) $L_G-L_*=O_P(1/G)$ for $G\gg n^2$, which is far below $(nG)^{-1/2}$, and the means are of smaller order for $G\gg n^5$. *Original heuristic:* the true order for $G\ge n$ is $\frac1G$. A knot of the free optimum is at an observation or between two of them. (Both occur. For $n=1$, $f=2x$, $X_1=0.6$ the only optimal knot is $1-\frac1{\sqrt2}$.) If one of the two cells next to it contains no other observation, rounding it to that side changes $E$ by $O(\frac1G)$ only. A second observation in the cell has probability of order $\frac nG$ and costs $\frac1n$. The simulation shows this order from $G\approx2n$ on. The later proofs above establish the order.

**Status of the steps.** "Quoted" is a textbook fact.

| Step | Status |
|---|---|
| Lemma 0, moments of the empirical process | proved from Doob and Rosenthal (quoted) |
| Lemmas 1 to 5, algebra and rounding | proved. Lemmas 2, 3 and 8 also checked numerically |
| Lemmas 6 to 8 and Proposition 9 (flagged knots are rare) | proved |
| Section 4, Theorems 1 and 3 | proved |
| Lemma 10, choice of the centres | proved from the maximal inequality of Hardy and Littlewood (quoted) |
| Lemma 11, geometry | proved. The numbers are recomputed in `margins.py` |
| Lemma 12, probability | proved from the functional central limit theorem for martingales and the support of the Brownian law (quoted) |
| Order $\frac1G$ for $G\ge n$ | proved in the linked follow-up notes |

**What is used from the older notes.** The tax on wild knots and the exchange with a fresh path are from [mesh-upper.md](wip/mesh-upper.md). The geometry of section 5 is that of [mesh-lower.md](wip/mesh-lower.md). Three things are new.

* No normal approximation is needed. Given the number of observations in a block, their places are independent with density proportional to $f$. So they may be drawn again.
* The tax is proportional to the jump $|\bar f_J-\bar f_I|$ of the best step function, not to the lengths. This removes every assumption on $f'$.
* Rounding is done at random, so that every knot moves by $0$ on average.

## 2. Algebra

$K$ is a constant that may change from line to line. In sections 2 to 4 it depends only on $Q$. Bins are $(i,j]$. For a bin $I$ of length $w$ let $\bar f_I$ be the mean of $f$, $b(I)=\int_I(f-\bar f_I)^2$, $D_I$ the increment of $E$ and $s_I=D_I/w$. Then
$$L(\pi)=\sum_I\Bigl(b(I)+\frac{D_I^2}{|I|}\Bigr).$$
At an interior knot $k$ with bins $I$, $J$ on its left and right, of lengths $a$, $b$, let
$$\lambda=a+b,\qquad\phi_k=|\bar f_J-\bar f_I|,\qquad\kappa_k=s_J-s_I .$$
Merging $I$ and $J$ changes the loss by exactly
$$\frac{ab}\lambda\bigl(\phi_k^2-\kappa_k^2\bigr).\tag{2.1}$$

**Lemma 0.** (Also for any other law $P$ without atoms and any number of points.) Let $W$ be an interval, $p_W=P(W)$, and $r\ge1$ an integer. Then
$$\mathbb E\sup_{s,t\in W}|E(t)-E(s)|^{2r}\le K_rn^{-2r}\bigl((np_W)^r+np_W\bigr).$$
*Proof.* Let $p_W\le\frac12$ and let $l$ be the left end. $\frac{E(t)-E(l)}{1-P(l,t]}$ is a martingale in $t$. Its last value is at most $2|E(W)|$. Use Doob's inequality and Rosenthal's inequality for the binomial law, and $|E(t)-E(s)|\le|E(t)-E(l)|+|E(s)-E(l)|$. If $p_W>\frac12$, cut $W$ into two parts of equal mass. $\square$

**Lemma 1.** For every partition $\sum_k\phi_k\le2V$ and $\sum_k\phi_k^2\le8\sqrt Q\,\bigl(\sum_Ib(I)\bigr)^{1/2}$. If $t\in I$, then $(f(t)-\bar f_I)^2\le2\bigl(b(I)\int_If'^2\bigr)^{1/2}$.

*Proof.* $\phi_k\le\int_{I\cup J}|f'|$. For the last claim, $f-\bar f_I$ vanishes at some $t_0\in I$, and $(f(t)-\bar f_I)^2=2\int_{t_0}^t(f-\bar f_I)f'$. Then $\phi_k^2\le2(\bar f_J-f(k))^2+2(f(k)-\bar f_I)^2$, and the inequality of Cauchy and Schwarz gives the second claim. $\square$

**The penalized cost.** Let $\mathcal K=\{0,\delta,2\delta,\dots,1\}$ with $\frac1\delta\in\mathbb N$, $0<p\le1$, and let $\chi_k\in\{0,1\}$ be *flags* for the interior points of $\mathcal K$. They may depend on the path $E$. For partitions with knots in $\mathcal K$ let
$$\Psi(\pi)=L(\pi)+\sum_I\frac{p^2}{|I|}+p\sum_k\chi_k\phi_k .$$
Let $\pi^\circ$ be the minimizer, the first one in a fixed order.

**Lemma 2 (optimal knots).** At every interior knot of $\pi^\circ$
$$\frac{ab}\lambda\phi_k\ge\frac p2,\qquad\frac1a+\frac1b\le\frac{2\phi_k}p,\qquad\min(a,b)\ge\frac p{2\phi_k},\qquad|\kappa_k|\le2\phi_k .$$
Every bin has $|s_I|\le4V$.

*Proof.* Remove $k$. The loss changes by (2.1). The penalty falls by $p^2(\frac\lambda{ab}-\frac1\lambda)\ge\frac34p^2\frac\lambda{ab}$. The mean over $I\cup J$ differs from $\bar f_I$ by $\frac b\lambda\phi_k$ and from $\bar f_J$ by $\frac a\lambda\phi_k$. So $\phi$ at the two neighbouring knots grows by at most $\phi_k$ in total. The tax grows by at most $p\phi_k$. With $x=\frac{ab}\lambda$
$$x\kappa_k^2+\frac{3p^2}{4x}\le x\phi_k^2+p\phi_k .$$
So $\phi_k>0$, and $y=\frac{x\phi_k}p$ satisfies $\frac34\le y^2+y$, that is $y\ge\frac12$. The next two claims are the same as the first, since $x\le\min(a,b)$. Also $\kappa_k^2\le\phi_k^2+\frac{p\phi_k}x\le3\phi_k^2$. For the last claim, $\sum_ID_I=0$. So there are slopes $\le0$ and slopes $\ge0$, and $|s_I|\le\sum_k|\kappa_k|\le4V$. $\square$

**Lemma 3 (the price).** $\Psi(\pi^\circ)\le L_{\mathcal K}+Kp$.

*Proof.* The tax is at most $2Vp$. Let $v(e)$ be the least value of $L+\sum_I\frac e{|I|}$. As before, $\frac34e\frac\lambda{ab}\le\frac{ab}\lambda\phi_k^2$ at the knots of a minimizer, so $\frac1a+\frac1b\le\frac2{\sqrt{3e}}\phi_k$ and $\sum_I\frac1{|I|}\le1+\frac{4V}{\sqrt{3e}}$. Hence $v(4e)\le v(e)+3e+4\sqrt{3e}\,V$. Sum over $e=p^24^{-j}$, $j\ge1$: $v(p^2)\le v(0)+p^2+4\sqrt3\,Vp$. $\square$

Put $F^\circ=L(\pi^\circ)$. If $\delta\le n^{-1/3}$ and $p\le n^{-2/3}$, then
$$\mathbb EF^\circ\le\mathbb EL_{\mathcal K}+Kp\le Kn^{-2/3}.\tag{2.2}$$
To see this take bins with lengths between $n^{-1/3}$ and $3n^{-1/3}$ in $\mathcal K$ (one bin if $n$ is small), and $b(I)\le|I|^2\int_If'^2$, $\mathbb ED_I^2\le P(I)/n$.

## 3. Rounding

### 3.1 Two regimes

Let $c_1\in(0,\frac12]$ be small. It is fixed in Lemma 7, before $A$. Both are chosen for the bound $1+\sqrt Q$ of $M$, so they depend only on $Q$. Put $\eta=\frac1{100}$.

| | mesh | $\omega$ | $\sigma$ | $q$ | $p$ |
|---|---|---|---|---|---|
| Case A | $\frac{c_1}n\le\delta\le n^{-1/3}$ | $\delta$ | $(\delta/n)^{1/2}$ | $1$ | $\sigma$ |
| Case B | $\delta<\frac{c_1}n$ | $\frac1n$ | $\frac1n$ | $\frac1{n\delta}$ | $q^{-\eta}\sigma$ |

So $\sigma=(\omega/n)^{1/2}$ and $\delta=\omega/q$ in both cases. $\sigma$ is the size of the noise over a length $\omega$. Put $\nu=n\sigma=(n\omega)^{1/2}\ge\sqrt{c_1}$. In both cases $\sigma\le n^{-2/3}$, so (2.2) holds. For $k\in\mathcal K$ let
$$X_k=\frac1\sigma\sup\{|E(t)-E(k)|:t\in[0,1],\ |t-k|\le6\omega\}.$$
By Lemma 0 $\mathbb EX_k^{2r}\le K_r$. In case B let $\mathrm{dbl}_k$ be the event that both $(k-\delta,k]$ and $(k,k+\delta]$ contain observations.

*Flags.* In case A $\chi_k=1$ if $X_k>A$, with a constant $A$ chosen in Lemma 7. In case B $\chi_k=1$ if $\mathrm{dbl}_k$ holds.

### 3.2 Case A

For intervals $J$ let
$$\Xi(t)=\sup\Bigl\{\frac{nD_J^2}{|J|}\cdot\frac\delta{|J|}:\ |J|\ge\delta,\ \mathrm{dist}(t,J)\le|J|\Bigr\}.$$
Then $\mathbb E\Xi(t)\le K$. For $2^m\delta\le|J|<2^{m+1}\delta$ the interval $J$ lies within $2^{m+2}\delta$ of $t$. By Lemma 0 with $r=1$ the part for this $m$ has mean at most $K2^{-m}$.

**Lemma 4.** Let case A hold with $\delta\le\frac18$. For every sample and every $2\delta$-fine $S$
$$L_S\le\Psi(\pi^\circ)+K\sigma\sum_k\phi_k(1+X_k^2)+K\sigma\int\Xi|f'|+K\bigl(\delta^2+\delta\sqrt{F^\circ}\bigr).$$

*Proof.* If $\pi^\circ$ has one bin, the claim is clear.

*A sparse part of $S$.* There is a finite $S'\subset S$ with $0,1\in S'$ and gaps in $[2\delta,6\delta]$. Start at $z=0$. While $z+4\delta\le1$, go on to a point of $S$ in $[z+2\delta,z+4\delta]$. At the end add $1$ if $1-z\ge2\delta$. Otherwise replace $z$ by $1$.

*Random rounding.* Let $U$ be uniform on $[0,1]$ and independent of the sample. For $k\notin S'$ with neighbours $s<k<s'$ in $S'$ let $\hat k=s'$ if $U<\frac{k-s}{s'-s}$, and $\hat k=s$ otherwise. For $k\in S'$ let $\hat k=k$. The order of the knots is kept, weakly. We have $|\hat k-k|\le6\delta$ and $\mathbb E_U\hat k=k$. For a bin $I=(i,j]$ of length $w$ let $\hat I=(\hat i,\hat j]$, $\hat w=|\hat I|$, $u_k=\hat k-k$, $x_k=E(\hat k)-E(k)$, $\Delta u=u_j-u_i$, $\Delta x=x_j-x_i$. Either $\hat w=0$ or $\hat w\ge2\delta$. In the second case $\hat w\ge w-12\delta$ gives $\hat w\ge\frac w7$.

*Squares.* With $z=\Delta x-s_I\Delta u$, and $\frac{z^2}{\hat w}=0$ if $\hat w=0$ (then $z=0$),
$$\frac{D_{\hat I}^2}{\hat w}-\frac{D_I^2}w=2s_I\Delta x-s_I^2\Delta u+\frac{z^2}{\hat w}.$$

* $\sum_I2s_I\Delta x=-2\sum_k\kappa_kx_k\le4\sigma\sum_k\phi_kX_k$, by Lemma 2.
* $\mathbb E_U\sum_Is_I^2\Delta u=0$.
* $\frac{z^2}{\hat w}\le\frac{7z^2}w\le K\frac{x_i^2+x_j^2}w+K\frac{\delta^2s_I^2}w$. The first part sums to at most $K\sum_kx_k^2(\frac1a+\frac1b)\le K\frac{\sigma^2}p\sum_k\phi_kX_k^2$, and $p=\sigma$.

*The term $\delta^2s_I^2/w$.* For every bin $J$ and $t$ with $\mathrm{dist}(t,J)\le|J|$ we have $s_J^2\le\frac{\Xi(t)}{n\delta}$.

* If $I$ has a neighbour $J$ with $|J|\le w$, let $k$ be the common knot. Then $\frac1w\le\frac1{|J|}\le\frac{2\phi_k}p$ and $\phi_k\le\int_{I\cup J}|f'|$. Since $\frac\delta n=\sigma^2$, the term is at most $\frac{2\delta}{np}\int_{I\cup J}\Xi|f'|=2\sigma\int_{I\cup J}\Xi|f'|$.
* Otherwise take a neighbour $J$, which is longer. By Lemma 2 $s_I^2\le2s_J^2+8\phi_k^2$. The first part is bounded as before, because $I$ is within $|J|$ of $J$. The second part gives $8\delta\phi_k^2$, since $w\ge\delta$. By Lemma 1 this sums to $K\delta\sqrt{F^\circ}$.

*Bias.* Use the old means on the new bins. This can only raise the cost. The new error is at most $\sum_Ib(I)+\sum_I\int_{\hat I\setminus I}(f-\bar f_I)^2$. The set $\hat I\setminus I$ has length at most $12\delta$ and lies within $6\delta$ of the ends of $I$. For $t$ in it, near the end $k$,
$$(f(t)-\bar f_I)^2\le2(f(t)-f(k))^2+2(f(k)-\bar f_I)^2\le12\delta\int_{|s-k|\le6\delta}f'^2+4\Bigl(b(I)\int_If'^2\Bigr)^{1/2}.$$
Each $s$ is within $6\delta$ of at most $13$ points of $\mathcal K$. The sum over $I$ is at most $K\delta^2+K\delta\sqrt{F^\circ}$.

$L_S$ is at most the mean over $U$ of the new loss. $\square$

### 3.3 Case B

**Lemma 5.** Let $\frac1{2\delta}\in\mathbb N$ and $0<p\le1$. For every sample and every choice of the flags
$$L_{2\delta\mathbb Z\cap[0,1]}\le\Psi(\pi^\circ)+K\Bigl(\delta+\frac{\delta^2}p\Bigr)\Bigl(1+\sqrt{F^\circ}\Bigr)+K\sum_k\phi_k1_{\mathrm{dbl}_k}\Bigl(\sigma X_k+\frac{\sigma^2X_k^2}p\Bigr).$$

*Proof.* Move each odd knot $k$ to $k-\delta$ if $(k-\delta,k]$ contains no observation. Otherwise move it to $k+\delta$ if $(k,k+\delta]$ contains none, and to $k-\delta$ if both contain some. Even knots stay. The order is kept, weakly. Now $|x_k|\le M\delta+1_{\mathrm{dbl}_k}\sigma X_k$. New bins have $\hat w=0$ or $\hat w\ge2\delta$, and in the second case $\hat w\ge\frac w2$. Use the same expansion. By Lemma 2

* $|2\sum\kappa_kx_k|\le4\sum\phi_k|x_k|$.
* $|\sum_Is_I^2\Delta u|\le\delta\sum_k|\kappa_k||s_I+s_J|\le K\delta$, since $|s|\le4V$.
* $\sum_I\frac{z^2}{\hat w}\le K\sum_k\frac{\phi_k}p(x_k^2+\delta^2)$ if there are at least two bins.

The bias is as in Lemma 4. $\square$

### 3.4 What has to be shown

**Proposition 9.** In case A $\mathbb E\sum_k\phi_kX_k^2\le K$. In case B with $q\le n^4$ $\mathbb E\sum_k\phi_k1_{\mathrm{dbl}_k}(1+X_k^2)\le Kq^{-2\eta}$. The sums are over the knots of $\pi^\circ$.

The knots are chosen after the path is seen. So this is the main point.

*Scales.* For $m\ge0$ let $\varrho_m=8\cdot256^m\omega$ and
$$B_m^-(k)=(k-\varrho_m,k],\qquad B_m^+(k)=(k,k+\varrho_m].$$
$k$ is *calm* at level $m$ if the increments of $E$ over $B_m^-(k)$ and $B_m^+(k)$ are at most $A_m\sigma$ in absolute value, with $A_m=\frac A8\,64^m$. In case B put $A=1$. Otherwise $k$ is *wild* at level $m$. These words are used if the blocks lie in $[0,1]$.

*The last level.* Let $\mathfrak r=\frac{n^{-1/3}}\delta$ in case A and $\mathfrak r=n^{1/3}$ in case B. So $\mathfrak r\ge1$. Let $\ell\ge0$ be the integer with $256^\ell\le\mathfrak r^{1/8}<256^{\ell+1}$. Put
$$m_0=\frac p{4\varrho_\ell},\qquad W_k=[k-2\varrho_\ell,k+2\varrho_\ell]\cap[0,1],\qquad y_k=\max_{W_k}f .$$
$k$ is *regular* if $y_k>0$ and $y_k\le2\min_{W_k}f$. If $k$ is not regular, $\frac{y_k}2\le\int_{W_k}|f'|$, so
$$y_k^2\le16\,\varrho_\ell\int_{W_k}f'^2.\tag{3.1}$$

**Lemma 6.** In case A $\mathbb E[X_k^2;X_k>A]\le Ky_k^2$ if $A\ge2c_1^{-1/2}$. In case B $\mathbb E[(1+X_k^2)1_{\mathrm{dbl}_k}]\le Ky_k^2q^{-2}$.

*Proof.* *Case A.* The interval $|t-k|\le6\delta$ is in $W_k$. Let $h\le12n\delta y_k=12\nu^2y_k$ be $n$ times its mass and $N$ the number of observations in it. We have $A\ge2c_1^{-1/2}\ge1$. If $h\ge1$, Lemma 0 with $r=4$ gives $\mathbb E[X_k^2;X_k>A]\le\mathbb EX_k^8\le Kh^4\nu^{-8}\le Ky_k^4$. Let $h<1$. If $N\le1$, then $X_k\le\frac2\nu\le A$. So $X_k>A$ needs $N\ge2$, and then $X_k\le\frac{N+1}\nu$. Hence $\mathbb E[X_k^2;X_k>A]\le K\,\mathbb E[X_k^8;N\ge2]\le Kh^2\nu^{-8}\le K\nu^{-4}y_k^2$.

*Case B.* $X_k\le N+12M$, where $N$ counts the observations with $|t-k|\le\frac6n$. The mean of $(1+N^2)$ times the number of pairs of observations, one in each of the two cells, is at most $K(n\delta y_k)^2$. $\square$

### 3.5 A fresh path

Fix $k$ and $m$ with the blocks in $[0,1]$. Let $Z$ be the sample in which every observation in $B_m^-(k)$ is replaced by a new point with the law $P$ conditioned on $B_m^-(k)$, and the same for $B_m^+(k)$. The new points are independent of each other and of everything else, given the blocks of the observations. Write $X$ for the first sample and $E^Z$ for the path of $Z$.

* *Exchange.* $(X,Z)$ and $(Z,X)$ have the same law. Given which observations are in which block, and the places of the others, the points of $X$ and of $Z$ in the blocks are independent with the same law.
* $E^Z=E$ outside the two open blocks, and at $k$. So $k$ is calm at level $m$ for $X$ if and only if it is for $Z$.

Let $H_X=\frac1\sigma\sup|E(t)-E(k)|$ over the two blocks, and $H_Z$ the same for $Z$. Since $6\omega\le\varrho_m$, $X_k\le H_X$.

**Lemma 7.** The constants $c_1$ and $A$ can be chosen such that the following holds, with constants that depend on $r$ and $Q$ only. Let $k$ be regular, $m\le\ell$, and $k$ calm at level $m$ for $X$. Given $X$:

* (a) $k$ is not flagged for $Z$ with probability at least $\frac34$.
* (b) $H_Z\le h_m:=K256^m$ with probability at least $\frac34$, and $\mathbb E[H_Z^{2r}\mid X]\le K_r256^{2rm}$.
* (c) If $m\ge1$, $k$ is wild at level $m-1$ for $Z$ with probability at most $K_r4^{-2rm}$, for every $r$.
* (d) In case B, $\mathrm{dbl}_k$ holds for $Z$ with probability at most $Kq^{-2}$.

*Proof.* The blocks are in $W_k$. Let $N$ be the number of observations in $B=B_m^+(k)$. Calm gives $|N-nP(B)|\le A_m\nu$. For an interval $(k,t]\subset B$ let $\theta=\frac{P(k,t]}{P(B)}$. Since $k$ is regular, $\theta\le2\frac{t-k}{\varrho_m}$. The increment of $E^Z$ over $(k,t]$ is
$$\underbrace{\tfrac1n\bigl(\mathrm{Bin}(N,\theta)-N\theta\bigr)}_{\text{noise}}+\underbrace{\theta\bigl(\tfrac Nn-P(B)\bigr)}_{\text{drift}} .$$
Lemma 0 for $N$ points bounds the noise. In units of $\sigma=\frac\nu n$ its moment of order $2r$, also of the supremum up to $t$, is at most $K_r\frac{(N\theta)^r+N\theta}{\nu^{2r}}$. Also $N\theta\le nP(k,t]+\theta A_m\nu$.

(d) and (a) in case B. Here $\nu=1$ and $N\le8M256^m+64^m$. One cell next to $k$ contains a point of $Z$ with probability at most $N\cdot\frac{2\delta}{\varrho_m}\le\frac Kq$. The two sides are independent given $X$. This is (d). Since $q>\frac1{c_1}$, (a) holds if $c_1$ is small. This fixes $c_1$.

(a) in case A. Let $t-k\le6\delta$. Then $\theta\le\min(1,\frac{3}{2\cdot256^m})$, so the drift is at most $\frac A4\sigma$ for every $m\ge0$. The noise has $N\theta\le6M\nu^2+\frac A4\nu$. With $r=1$ the noise exceeds $\frac A2\sigma$ with probability at most $\frac K{A^2}(1+\frac A\nu)$, and $\nu\ge\sqrt{c_1}$. This is at most $\frac18$ if $A$ is large. The other side is the same. So $X_k\le\frac{3A}4$ for $Z$ with probability at least $\frac34$. This fixes $A\ge2c_1^{-1/2}$, after $c_1$.

(b) The drift is at most $A_m\sigma$, and $N\le8M256^m\nu^2+A_m\nu$.

(c) Let $t=k+\varrho_{m-1}$. Then $\theta\le\frac1{128}$, so the drift is at most $\frac{A_m\sigma}{128}=\frac12A_{m-1}\sigma$. So the noise is more than $\frac12A_{m-1}\sigma$. Its moment of order $2r$ is at most $K_r256^{rm}\sigma^{2r}$, and $\frac{256^{rm}}{64^{2rm}}=4^{-2rm}$. $\square$

**Lemma 8 (one flagged knot).** Let $k$ be an interior knot of the optimal partition for $X$ whose two bins have lengths at least $2\varrho_m$. Let $k$ be flagged for $X$ and not for $Z$. Let $H\ge\frac1\sigma\sup|E-E^Z|$. Then
$$\phi_k\le K(1+H^2)\Bigl(\frac\sigma p\Bigr)^2\Lambda_k(Z),\qquad\Lambda_k(Z)=\sum\{\phi_l:\ l\text{ a knot of the optimal partition for }Z,\ |l-k|<2\varrho_m\}.$$

*Proof.* The flag of $l$ depends on the path within $6\omega$ of $l$, and $6\omega<\varrho_m$. So the flags for $X$ and $Z$ differ only if $|l-k|<2\varrho_m$. Take the optimal partition for $X$. At its knots the two paths agree, and only the flag of $k$ differs. So $\min\Psi^Z\le\min\Psi^X-p\phi_k$. Now take the optimal partition for $Z$, and $x_l=E(l)-E^Z(l)$, which is $0$ for $|l-k|\ge\varrho_m$. By Lemma 2 for $Z$
$$\min\Psi^X-\min\Psi^Z\le-2\sum_l\kappa_lx_l+2\sum_lx_l^2\Bigl(\frac1a+\frac1b\Bigr)+p\Lambda_k(Z)\le\Bigl(4H\sigma+\frac{4H^2\sigma^2}p+p\Bigr)\Lambda_k(Z).$$
Add the two inequalities, and use $p\le\sigma$. $\square$

### 3.6 Proof of Proposition 9

The knots with $X_k\le A$ contribute at most $2VA^2$ in case A. So only flagged knots matter, in both cases. Let $k$ be a flagged interior knot of $\pi^\circ$. One of these holds.

1. $k$ is not regular.
2. $\phi_k>m_0$ and $X_k\le(1+A)2^\ell$.
3. $k$ is *bad*: $X_k>(1+A)2^\ell$, or the blocks of level $\ell$ are in $[0,1]$ and $k$ is wild at level $\ell$.
4. $k$ is regular and not bad, and $\phi_k\le m_0$.

**Case 1.** Use $\phi_k\le2V$ and sum over all $k\in\mathcal K$ that are not regular. By (3.1) $\sum_ky_k^2\le K\varrho_\ell\cdot\frac{\varrho_\ell}\delta Q$. By Lemma 6 case A gives at most $K\frac{\varrho_\ell^2}\delta=K256^{2\ell}\delta\le K\mathfrak r^{1/4}\delta\le K$. Case B gives at most $K\frac{\varrho_\ell^2}{\delta q^2}=\frac{K256^{2\ell}}{nq}\le\frac Kq$.

**Case 2.** By Lemma 1 the sum is at most $K4^\ell\sum_k\frac{\phi_k^2}{m_0}\le\frac{K4^\ell}{m_0}\sqrt{F^\circ}$. Here $\mathbb E\sqrt{F^\circ}\le Kn^{-1/3}$.

* In case A $\frac1{m_0}=32\cdot256^\ell\frac\delta\sigma=32\cdot256^\ell(n\delta)^{1/2}$, and $n^{-1/3}(n\delta)^{1/2}=\mathfrak r^{-1/2}$. So the mean is at most $K\,1024^\ell\mathfrak r^{-1/2}\le K\mathfrak r^{5/32-1/2}\le K$.
* In case B $\frac1{m_0}=32\cdot256^\ell q^\eta$. The mean is at most $K1024^\ell q^\eta n^{-1/3}\le Kq^\eta n^{5/96-1/3}\le Kq^{-2\eta}$, since $q^{3\eta}\le n^{12/100}$.

**Case 3.** $\phi_k(1+X_k^2)\le\frac{\phi_k^2}{m_0}+m_0(1+X_k^2)^2$. The first part is bounded as in case 2. In the second part sum over all points of $\mathcal K$. Its mean is at most $\frac{m_0}\delta\max_k\mathbb E[(1+X_k^2)^21_{\text{bad}}]\le K\frac{m_0}\delta\max_k\mathbb P(k\text{ bad})^{1/2}$. By Lemma 0 and Markov's inequality, for every $r$, $\mathbb P(X_k>2^\ell)\le K_r4^{-r\ell}$ and $\mathbb P(k\text{ wild at level }\ell)\le K_r4^{-2r\ell}$. Since $256^{\ell+1}>\mathfrak r^{1/8}$, $\mathbb P(k\text{ bad})\le K_r'\mathfrak r^{-r}$ for every $r$.

* In case A $\frac{m_0}\delta\le\frac\sigma{\delta^2}=\mathfrak r^{3/2}$. Take $r=3$.
* In case B $m_0\le1$ and $\frac1\delta=nq\le n^5$. Take $\mathbb P(\text{bad})\le Kn^{-12}$. The second part is at most $\frac Kn\le Kq^{-1/4}$.

**Case 4.** By Lemma 2 both bins at $k$ have length at least $\frac p{2m_0}=2\varrho_\ell$. So $W_k\subset[0,1]$, and $k$ is calm at level $\ell$. Let $m\le\ell$ be the least level at which $k$ is calm. If $m\ge1$, $k$ is wild at level $m-1$. From now on $m$ and $k$ are fixed, before the sample is drawn: a regular $k\in\mathcal K$ with $W_k\subset[0,1]$ and $m\le\ell$. Put $\phi_k=0$ if $k$ is not a knot. Let $\mathcal E(X)$, a function of $X$ only, be the event that $k$ is a knot of $\pi^\circ$ in case 4 with this $m$. Let $\mathcal B$ be the event that $k$ is not flagged for $Z$ and $H_Z\le h_m$. By Lemma 7 $\mathbb P(\mathcal B\mid X)\ge\frac12$ on $\mathcal E(X)$. On $\mathcal E(X)\cap\mathcal B$ use Lemma 8 with $H=H_X+H_Z$:
$$\phi_k(1+X_k^2)\le K\Bigl(\frac\sigma p\Bigr)^2h_m^2(1+H_X^2)^2\Lambda_k(Z).$$
So
$$\mathbb E[\phi_k(1+X_k^2)1_{\mathcal E(X)}]\le2K\Bigl(\frac\sigma p\Bigr)^2h_m^2\,\mathbb E\bigl[(1+H_X^2)^2\Lambda_k(Z)1\{k\text{ calm at }m\}1\{X\text{ wild at }m-1,\ \text{flagged}\}\bigr].$$
For $m=0$ the word "wild" is dropped. Exchange $X$ and $Z$. The right side becomes
$$2K\Bigl(\frac\sigma p\Bigr)^2h_m^2\,\mathbb E\bigl[\Lambda_k(X)1\{k\text{ calm at }m\}J\bigr],\qquad J=\mathbb E\bigl[(1+H_Z^2)^21\{Z\text{ wild at }m-1,\ \text{flagged}\}\mid X\bigr].$$
By Lemma 7 and Hölder's inequality, for every $r$,
$$J\le K_r256^{4m}4^{-rm}\ \text{(case A)},\qquad J\le K_r256^{4m}4^{-rm}\,q^{-3/2}\ \text{(case B)}.$$
In case B the exponents are $\frac34$ for $\mathrm{dbl}_k$ and $\frac18$ for each of the two other factors.

Each knot $l$ is within $2\varrho_m$ of at most $K256^mq$ points $k\in\mathcal K$. So $\sum_k\Lambda_k(X)\le K256^mq$ for every sample. Sum over $k$ and $m$, with $r=30$:

* Case A: at most $K\sum_m256^{(2+1+4)m}4^{-rm}\le K$.
* Case B: at most $Kq^{2\eta}\cdot q\cdot q^{-3/2}\le Kq^{-2\eta}$. $\square$

*Remark.* In case B there are $q$ possible places of the knot in each cell of length $\frac1n$. This costs the factor $q$. The two observations next to the knot give $q^{-2}$. This is why the sum over the scales below $\frac1n$ converges.

## 4. Proof of Theorems 1 and 3

**One step.** *Case A.* If $\delta\le\frac18$, there is $R_\delta\ge0$, a function of the sample, with $\mathbb ER_\delta\le K\sigma=K(\delta/n)^{1/2}$ and $L_S\le L_{\mathcal K}+R_\delta$ for every $2\delta$-fine $S$. Let $R_\delta$ be the positive part of the right side of Lemma 4 minus $L_{\mathcal K}$. It does not contain $S$. So the inequality holds for every sample and all $S$ at once, also if $S$ is chosen from the sample. The bound for the mean follows from Lemmas 3 and 4, Proposition 9 and $\mathbb E\int\Xi|f'|\le KV$. For the bias, $\delta^2\le\sigma$ and $\delta n^{-1/3}\le\sigma$ because $\delta\le n^{-1/3}$. If $\delta>\frac18$, then $n<512$, and $R_\delta=M$ works, since one bin has loss at most $\int f^2\le M$.

*Case B.* $\mathbb E(L_{2\delta\mathbb Z\cap[0,1]}-L_{\mathcal K})\le\frac Knq^{-\eta}$.

* Let $q\le n^4$. Use Lemmas 3 and 5 and Proposition 9. The flagged part is at most $\frac Knq^{-2\eta}(1+q^\eta)$. Also $\delta=\frac1{nq}$ and $\frac{\delta^2}p=\frac{q^{\eta-2}}n$.
* Let $q>n^4$. The probability that some $\mathrm{dbl}_k$ holds is at most the mean number of pairs of observations closer than $2\delta$. This is at most $2Mn^2\delta=\frac{2Mn}q\le\frac{2M}nq^{-1/2}$. On this event the difference is at most $M$. Off this event Lemma 5 gives at most $K(p+\delta+\frac{\delta^2}p)$ for every sample, because $F^\circ\le M+K$.

**Theorem 1.** Let $G_0=\lceil\frac1d\rceil$, $\delta_j=\frac{2^{-j}}{G_0}$ and $\mathcal K_j$ the mesh of width $\delta_j$. Then $\frac d2\le\delta_0\le d\le2\delta_0$ and $\delta_0\ge\frac1{2n}\ge\frac{c_1}n$. A $d$-fine set is $2\delta_0$-fine, and $\mathcal K_j$ is $2\delta_{j+1}$-fine. So
$$L_S-L_{\mathcal K_J}\le R_{\delta_0}+\sum_{j<J}(L_{\mathcal K_j}-L_{\mathcal K_{j+1}}),\qquad\mathbb E(L_{\mathcal K_j}-L_{\mathcal K_{j+1}})\le\begin{cases}K(\delta_{j+1}/n)^{1/2}&\delta_{j+1}\ge\frac{c_1}n,\\ \frac Kn(n\delta_{j+1})^\eta&\text{otherwise.}\end{cases}$$
The first bounds add up to $K(d/n)^{1/2}$ and the second to $\frac Kn\le K(d/n)^{1/2}$. Finally $L_{\mathcal K_J}\downarrow L_*$ almost surely: move the knots of a fixed finite partition up to the next point of $\mathcal K_J$. $F_n$ is continuous from the right, so the loss converges. (With bins $[i,j)$ move them down. The supremum in $X_k$ does not change if left limits are added, and the points of $\mathcal K_j$ are almost surely not observations. So Lemma 4 holds with the same $R_\delta$, also if $S$ contains observations.) So $R=R_{\delta_0}+L_{\mathcal K_0}-L_*$ works. $\square$

**Theorem 3(a).** If $G\ge\frac n{c_1}$, start the sum at the mesh $\frac1G$. Only case B occurs, and the sum is $\frac Kn(\frac nG)^\eta$. For $n\le G<\frac n{c_1}$ use Theorem 1.

**Theorem 3(b).** With probability at least $1-Mn^2/G$ no two observations are closer than $\frac1G$. Then no $\mathrm{dbl}_k$ holds on any mesh of width $\delta=\frac{2^{-j}}G$, $j\ge1$. Use Lemmas 3 and 5 with $p=\delta$ and no flags: $L_{2\delta\mathbb Z\cap[0,1]}\le L_{\mathcal K}+K\delta$ for this sample. Sum over $j$. On the exceptional event the loss of one bin is at most $M$. $\square$

### 4.5 The proof in Lean

The proof in Lean compares grids with $N$ and $\frac N2$ cells and adds up the differences. There are two ranges. The last two points treat menus that are not equal grids.

* *Up to a multiple of $n$ cells.* Charge a small price for every bin and a larger price for every *flagged* knot, one with much noise close to it. All unflagged odd knots move one step to the left, or all one step to the right. In the mean of the two the first order terms cancel, and the loss grows by at most $C(nN)^{-1/2}$ ([`round_mean`](../lean/MenuOrder/Round.lean)). That flagged knots are rare is shown as in section 3: the points on both sides of a knot are drawn again, and the new sample seldom has a flag there ([`rare_knot`](../lean/MenuOrder/Rare.lean)). The sum over doubled grids is [`few_cells`](../lean/MenuOrder/Few.lean).
* *More cells.* A knot is flagged if both cells next to it hold observations. An unflagged knot moves to an allowed place in its empty cell, for instance to an even grid point. This costs $C/N$ in total ([`shove`](../lean/MenuOrder/Shove.lean)), for every menu that meets each closed cell ([`many_step`](../lean/MenuOrder/Many.lean)). A flagged knot has to pay a high price unless it is in a set $S$ of exempted places. The points of $S$ are taken away in random order ([`gap_all`](../lean/MenuOrder/Sum.lean)). The change for one point $k$ is bounded by drawing the observations on both sides of $k$ again, in the first blocks on either side whose mean height is not large. The two blocks may have different lengths. The probability that both cells next to $k$ hold observations is of order $(n/N)^2$ ([`pair_prob`](../lean/MenuOrder/Pair.lean)). For two samples with the same counts outside the blocks, the best histogram for one is changed into one for the other that has no knot in the blocks ([`no_knots`](../lean/MenuOrder/Clear.lean)).
* *Free knots.* For fixed data $L_G\to L_*$ along doubled grids ([`grid_to_free`](../lean/MenuOrder/Limit.lean)). So the sum of the differences bounds the excess, by $C/G$ ([`many_cells`](../lean/MenuOrder/Many.lean)).
* *Uneven menus, up to a multiple of $n$ cells.* Take the grid with $N=\lfloor\frac1{2d}\rfloor$ cells. Every grid point has an allowed place within a quarter of a cell. All knots of the priced partition move there at once ([`near_sum`](../lean/MenuOrder/NearSum.lean)). No averaging is needed. If a knot moves over the short stretch $D$ and $a$ is the mean height of a bin next to it, the terms with $f$ add up to $\int_D(f-a)^2$, which is of second order. The noise $x$ of the stretch enters through $x^2$ times the range of $f$ on the two bins. Given the number of observations in each cell, their places are independent. So the mean of $x^2$ is at most a multiple of the squared noise of the cell and its count ([`part_mean`](../lean/MenuOrder/Part.lean), [`move_mean`](../lean/MenuOrder/MoveMean.lean)). The loss grows by at most $C(nN)^{-1/2}$ against the grid ([`near_step`](../lean/MenuOrder/NearStep.lean)).
* *Uneven menus, the ends of the range.* For $N\ge Cn$ take $N=\lfloor\frac1d\rfloor$ and use `many_step`. If $N$ is at most a multiple of $T$, one fixed partition with allowed knots near all grid points is good enough ([`coarse_menu`](../lean/MenuOrder/Coarse.lean)).

## 5. The lower bound

In this section $K$ is an absolute constant, and constants that depend on $f$ and $C_0$ are named.

### 5.1 The centres

Since $f$ is not constant, $f'\ne0$ on a set of positive measure, and $f'=0$ almost everywhere on $\{f=0\}$. So there is a Lebesgue point $x_0\in(0,1)$ of $f'$ in $L^2$ with $\varphi=f(x_0)>0$ and $\beta=f'(x_0)\ne0$. Let $\epsilon>0$ be a small absolute constant, chosen in Lemma 11. *Natural units* are
$$\rho=\Bigl(\frac\varphi{n\beta^2}\Bigr)^{1/3}\text{ for lengths},\qquad\Bigl(\frac{\varphi\rho}n\Bigr)^{1/2}\text{ for }E,\qquad\frac\varphi n\text{ for the loss.}$$

**Lemma 10.** Let $\mu\in(0,1)$. There are $h>0$, depending on $f$ and $\epsilon$, and $\varkappa>0$, depending on $f$, $\epsilon$ and $C_0$ but not on $\mu$, such that the following holds for $n\ge n_0(\mu)$, $T\le G\le C_0n$ and every $S$ with at most $G+1$ points. Put $J=[x_0-h,x_0+h]$. There are $S\subset\tilde S$ and points $e_1,\dots,e_N\in[x_0-\frac h2,x_0+\frac h2]$ with

* (i) the gaps of $\tilde S$ in $J$ are at most $\mu\rho$, and $e_i\in J\setminus\tilde S$ are in different gaps;
* (ii) if $r_i\rho$ is the distance from $e_i$ to the nearer end of its gap, the distance to the other end is at most $3r_i\rho$, and $n\varphi\rho r_i\ge\varkappa$;
* (iii) $\sum_ir_i^{3/2}\ge c\,(n/G)^{1/2}$ with $c=c(f,\epsilon,\mu)>0$;
* (iv) for each $e=e_i$ and $H=\frac h{2\rho}$ the function $\tilde f(y)=\frac{f(e+\rho y)-f(e)}{\beta\rho}$ satisfies $\int_{-t}^t(\tilde f'-1)^2\le2\epsilon^2t$ for $0<t\le H$. So $|\tilde f(y)-y|\le2\epsilon|y|$ for $|y|\le H$. Also $|\frac f\varphi-1|\le\epsilon$ on $J$.

*Proof.* The set of $e\in[x_0-\frac h2,x_0+\frac h2]$ with $\sup_{t\le h/2}\frac1{2t}\int_{e-t}^{e+t}|f'-\beta|^2>\epsilon^2\beta^2$ has measure at most $\frac K{\epsilon^2\beta^2}\int_J|f'-\beta|^2$, by the maximal inequality. Since $x_0$ is a Lebesgue point, this is at most $\frac h4$ if $h$ is small. Let $\mathcal G$ be the rest. Points of $\mathcal G$ satisfy (iv).

Add points to $S$ until (i) holds. This takes at most $\frac{K_f}\mu T$ points. The gaps of $\tilde S$ inside $[x_0-\frac h2,x_0+\frac h2]$ have total length at least $h-2\mu\rho$. Drop the gaps whose middle half misses $\mathcal G$. Their middle halves have total length at most $\frac h4$, so they have total length at most $\frac h2$. Let $N_0$ be the number of gaps, and drop those shorter than $\frac h{8N_0}$. The remaining ones have total length at least $\frac h4$ for large $n$. In each choose $e_i\in\mathcal G$ in the middle half. A gap of length $g$ has $r_i\rho\ge\frac g4$, and the other distance is at most $\frac{3g}4$.

For $\varkappa$: $N_0\le G+2+\frac{K_f}\mu T$. If this is at most $3G$, then $n\varphi\rho r_i\ge\frac{n\varphi h}{96\,G}\ge\frac{\varphi h}{96\,C_0}=:\varkappa$. Otherwise $G\le\frac{K_f'}\mu T$, and $n\varphi\rho r_i$ is of order $n^{2/3}$ at least, so more than $\varkappa$ for $n\ge n_0(\mu)$.

For (iii): $N_0\le K_{f,\mu}G$. By Hölder's inequality $\sum g_i^{3/2}\ge(\frac h4)^{3/2}N_0^{-1/2}$, and $\rho^{-3/2}=|\beta|(n/\varphi)^{1/2}$. $\square$

### 5.2 The event

Fix a centre $e$ and use natural units with $e$ as the origin. Write $w(t)$ for the height of $E$ above $E(e)$. The cost of a bin $I$ is $\tilde b(I)+\frac{w(I)^2}{|I|}$ with $\tilde b(I)=\int_I(\tilde f-\text{mean})^2$. *Mesh points* are the points of $\tilde S$. The centres are not mesh points. Let $t_-<0<t_+$ be the mesh points next to $e$, and $r=\min(|t_-|,t_+)$. So $|t_\pm|\le\min(3r,\mu)$. Constants:
$$\theta=\tfrac15,\qquad B=100,\qquad\varsigma=10^{-3},\qquad\zeta=10^{-6}.$$
The numbers $c_3\in(0,1)$, $K_3$ and $\Lambda\ge100$ depend on $\varkappa$, $M$ and $\varphi$, not on $\mu$ or $n$. They are chosen in Lemma 12. The event $A_e$ says for all real $t\notin(t_-,t_+)$ in $[0,1]$ (in natural units):

1. $w(t)\ge c_3\sqrt r+B|t|$ for $|t|\le\varsigma$, and $w(t_+)\le K_3\sqrt r$;
2. $5\le w(t)$ for $\varsigma<|t|<1-\varsigma$, $w(t)\ge-\theta-\zeta$ for $1-\varsigma\le|t|\le1$, and $w(t)\le7$ for $|t|\le1$;
3. $|w(t)+\theta|\le\zeta$ for $1\le|t|\le\Lambda$, and $|w(t)|\le\frac{|t|}{10}$ for $|t|\ge\Lambda$.

**Lemma 11.** Let $\epsilon$ be small, then $\mu$ small, depending on $c_3$ and $K_3$, then $n\ge n_0$. Let $\mathcal A$ be the set of centres for which $A_e$ holds. Then
$$L_{\tilde S}\ge L_{\tilde S\cup\mathcal A}+\frac{c_3}{10}\cdot\frac\varphi n\sum_{e_i\in\mathcal A}\sqrt{r_i} .$$

*Proof.* *The points of $\mathcal A$ are more than $\Lambda-1$ apart.* Let $e<e'$ be in $\mathcal A$ at distance $s\le\Lambda-1$. They are in different gaps. If $s<1-\varsigma$, then $E(e')>E(e)$ by $A_e$ and $E(e)>E(e')$ by $A_{e'}$. If $s\ge1-\varsigma$, let $z=e'+\frac12$. Then $E(z)\ge E(e')+5$, $E(e')\ge E(e)-\theta-\zeta$ and $E(z)\le E(e)-\theta+\zeta$. This is a contradiction.

*The claim for one centre.* Let $\pi$ be a best partition with knots in $\tilde S$. It exists, since $\tilde S$ is finite. We show: for $e\in\mathcal A$ there are knots $u<e<v$ of $\pi$ within $2$ of $e$, with at least one knot between them, such that the bins $[u,e]$, $[e,v]$ cost less than $\pi$ between $u$ and $v$ by at least $\frac{c_3}{10}\sqrt r$. The intervals $[u,v]$ are disjoint for different $e$, so all replacements can be made together. This is the lemma.

Put $e=0$. If two partitions with knots in $\tilde S$ agree outside $[A,A']$, then $\pi$ is not worse than the other one. Let $a_-$ be the last mesh point $\le-1$ and $a_+$ the first one $\ge1$. Let $A=-1-x$ be the last knot $\le a_-$ and $A'=1+x'$ the first knot $\ge a_+$. "Small" means: as small as we like if $\epsilon$, then $\mu$, are small.

*Bias of bins near $0$.* For $I\subset[-45,45]$ (iv) gives $|\tilde b(I)-\frac{|I|^3}{12}|\le K\epsilon$, and $\tilde b(I)\le\frac{|I|^3}6+K\epsilon^2|I|$.

**(a) $x,x'\le40$.** Let $x>40$ and let $I=[A,z]$ be the bin that starts at $A$. So $z>a_-\ge-1-\mu$.

* Let $I\subset[-H,H]$. Cut $I$ at a mesh point $g$ within $\mu$ of $-20$. Then $A<-41$ and $\lambda=|I|\ge39$. The jump of the means of $\tilde f$ is at least $\frac\lambda2-K\epsilon\lambda\ge\frac\lambda3\ge13$: write it as an integral of $\tilde f'$ against a hat function on $I\subset[-2\lambda,2\lambda]$ and use (iv). The slopes of $w$ on the two pieces are at most $\frac{0.3+\max(0.3,|A|/10)}{|A|-20-\mu}\le0.3$ and $\frac{0.3+\max(7,|z|/10)}{z+20-\mu}\le0.5$ in absolute value. By (2.1) the cut lowers the cost. A contradiction.
* Let $I\not\subset[-H,H]$. Then $I$ contains $[-H,-1]$ or $[1,H]$, up to $\mu$. Take the first case. Cut $I$ at mesh points within $\mu$ of $-\frac H2,-\frac{3H}8,-\frac H4$. The means of $\tilde f$ on the two middle pieces differ by at least $\frac H{16}$. So the cuts lower the bias by at least $2\cdot\frac H9\cdot\frac{H^2}{32^2}$, whatever $\tilde f$ is elsewhere. All four pieces have slopes at most $K$, by condition 3. So the squares grow by at most $K|I|\le\frac K\rho=\frac{2KH}h$. For $n\ge n_0$ the number $H$ is large, and this is a contradiction.

The other side is the same. From now on everything happens in $[-41,41]\subset[-\Lambda,\Lambda]$. Let $\Gamma$ be the cost of $\pi$ from $A$ to $A'$.

*An upper bound for $\Gamma$.* Let $\lambda_0=10^{-3}$. Use this partition. It has the knot $t_+$. On the left, if $x<\lambda_0+\mu$, it has the bin $[A,t_+]$. Otherwise it has the bin $[a_-,t_+]$ and bins with lengths in $[\lambda_0,3\lambda_0]$ between $A$ and $a_-$. The same on the right. The two bins at $t_+$ cost at most $2\bigl(\frac{(1+\lambda_0)^3}{12}+(\theta+\zeta)^2\bigr)$ plus something small. The short bins are flat by condition 3. They cost at most $80\bigl(\frac{9\lambda_0^2}6+\frac{4\zeta^2}{\lambda_0^2}\bigr)$ plus something small. In total
$$\Gamma\le0.2490 .\tag{5.1}$$

**(b) No knot of $\pi$ has $\varsigma<|t|<1-\varsigma$.** Its height is at least $5$. The distance from $A$ is at most $2+x\le42$, including for positive $t$, and $w(A)<0$. Cauchy–Schwarz gives squared increment cost at least $25/(2+x)\ge25/42>0.2490$, contradicting (5.1).

**(c) $\pi$ has a knot with $|t|\le\varsigma$.** If not, a bin covers $[-1+\varsigma,1-\varsigma]$ and costs at least $\frac{8(1-\varsigma)^3}{12}-K\epsilon>0.66$.

Let $g\le g'$ be the first and the last of these knots. They are mesh points, so they are not in $(t_-,t_+)$. Let $u$ be the knot before $g$ and $v$ the one after $g'$. By (b) $u=A$ or $u\in(-1-\mu,-1+\varsigma]$, and similarly for $v$.

**(d) The neighbours are low.** Let $\Gamma_-$ be the cost from $A$ to $g$. If $u\ne A$, the first bin is at least $x-\mu$ long and $[u,g]$ is at least $1-2\varsigma$ long. If $u=A$, the bin $[A,g]$ is at least $1+x-\varsigma$ long. Since $w(g)>0$, the squares are at least $\frac{(\theta-\zeta)^2}{1+x+\varsigma}$. Hence
$$\Gamma_-\ge\frac{x^3}{12}+\frac1{12}+\frac{\theta^2}{1+x}-0.0007\ge0.1155 .\tag{5.2}$$
The part from $g'$ to $A'$ has the same bound. By (5.1) $\Gamma_-\le0.1335$. With (5.2) this gives $x\le0.8$. Suppose $w(u)>-0.05$. Then $u\ne A$, and the squares from $A$ to $u$ are at least $\frac{(0.15-\zeta)^2}{x+\varsigma}$. So
$$\Gamma_-\ge\frac{x^3}{12}+\frac1{12}+\frac{0.0224}{x+\varsigma}-0.0007\ge0.1370,$$
a contradiction. So $-\theta-\zeta\le w(u)\le-0.05$ and $1-\varsigma\le|u|\le1.8+\mu$. The same holds for $v$.

**(e) Replacement.** Replace the knots from $g$ to $g'$ by $0$. The bins between $g$ and $g'$ disappear. On the left the bin $[u,g]$ of length $\alpha\in[1-2\varsigma,1.9]$ becomes $[u,0]$ of length $\alpha-g$.

* *Bias.* If $g\ge0$, it does not grow. If $g<0$, it grows by at most $\int_g^0(\tilde f-\text{mean over }[u,g])^2\le4|g|$.
* *Squares.* With $y=w(g)\ge c_3\sqrt r+B|g|$ and $w(0)=0$,
$$\frac{w(u)^2}{\alpha-g}-\frac{(y-w(u))^2}\alpha\le w(u)^2\Bigl|\frac1{\alpha-g}-\frac1\alpha\Bigr|-\frac{2y|w(u)|}\alpha\le0.05|g|-0.052\,y .$$

Together at most $4.05|g|-0.052(c_3\sqrt r+100|g|)\le-\frac{c_3}{20}\sqrt r$. The right side is the same, with $g'$ and $v$. $\square$

*The error terms.* In (e) all errors are multiples of $|g|$, and none is a small constant. This matters, since the gain $\sqrt r$ is itself small. In (a) to (d) small constants are allowed, because the margins are fixed: $0.1335$ against $0.1370$ is the narrowest.

### 5.3 The probability

**Lemma 12.** The constants $c_3,K_3,\Lambda$ can be chosen, depending on $\varkappa,M,\varphi$ only, such that for all $\mu\le\mu_0$ and $n\ge n_0$ there is $c_4>0$, not depending on $n$, $G$ or $i$, with $\mathbb P(A_{e_i})\ge c_4r_i$.

*Proof.* Let $e=e_i$, $r=r_i$ and let $\mathbb B=[e-\Lambda\rho,e+\Lambda\rho]$. Let $A'_e$ be the part of $A_e$ that concerns $|t|\le\Lambda$.

**Step 1: Poisson.** Compare the observations in $\mathbb B$ with a Poisson process on $\mathbb B$ with intensity $nf$. Let $P=P(\mathbb B)$, which is of order $n^{-1/3}$. For a configuration with $N$ points the density of the first law with respect to the second is
$$\frac{n!}{(n-N)!\,n^N}(1-P)^{n-N}e^{nP}=\exp\Bigl(-\frac{(N-nP)^2}{2n}+O(1)\Bigr)\qquad\text{if }|N-nP|\le\sqrt{nP}.$$
The error is $O(nP^3+NP^2+N^3n^{-2}+Nn^{-1})$. On $A_e'$ the increment of $E$ over $\mathbb B$ is at most $2\zeta$ in natural units, so $|N-nP|\le\sqrt{nP}$. So the probability of $A_e'$ is at least $c$ times its probability for the Poisson process.

For the Poisson process the two sides of $e$ are independent. In natural units the jumps have the size $j=(n\varphi\rho)^{-1/2}$, which tends to $0$. On the right, $w$ is a compensated Poisson process with jumps $+j$ and rate $gj^{-2}$. On the left, as a function of $|t|$, it has jumps $-j$ and the drift $+\frac gj$. Here $g=\frac f\varphi\in[1-\epsilon,1+\epsilon]$. By Lemma 10(ii) $rj^{-2}\ge\varkappa$, so $j\le\sqrt{r/\varkappa}$. We show that each side has probability at least $c\sqrt r$.

**Step 2: the first gap.** There are $c_3,K_3,c>0$ depending on $\varkappa$ with $\mathbb P(3c_3\sqrt r\le w(t_\pm)\le K_3\sqrt r)\ge c$. Let $\mathfrak m$ be the mean number of observations in the gap on this side. It is at least $(1-\epsilon)\varkappa$, and $j\sqrt{\mathfrak m}$ lies between $\frac12\sqrt r$ and $2\sqrt r$. On the right take $N-\mathfrak m\in[\sqrt{\mathfrak m},2\sqrt{\mathfrak m}+1]$. This interval contains an integer. On the left take $\mathfrak m-N\in[\sqrt{\mathfrak m},2\sqrt{\mathfrak m}]$ if $\mathfrak m\ge4$, which also contains an integer, and $N=0$ if $\mathfrak m<4$. Then $w=j\mathfrak m\ge j\sqrt{\mathfrak m}\cdot\sqrt{(1-\epsilon)\varkappa}$. These probabilities are positive, and bounded below for large $\mathfrak m$ by the central limit theorem.

Put $Y(t)=w(t)-c_3\sqrt r-B|t|$. If $\mu$ is small, $B|t_\pm|\le3Br\le c_3\sqrt r$. So $c_3\sqrt r\le y_0:=Y(t_\pm)\le K_3\sqrt r$.

**Step 3: staying above the line.** Let $h_0,\tau\in(0,\frac\varsigma8]$ and let $T_*$ be the first time after $t_\pm$, counted from $t_\pm$, with $Y\notin(0,h_0)$. *Claim: for suitable $h_0,\tau$, $\mathbb P(T_*\le\tau,\ Y(T_*)\ge h_0)\ge\frac{y_0}{4h_1}$ with $h_1=h_0+j$.*

* Let $\lambda=5B$. The generator of $Y$, applied to $e^{\lambda y}$, gives $e^{\lambda y}\bigl(gj^{-2}(e^{\pm\lambda j}-1\mp\lambda j)-B\lambda\bigr)\ge0$ for small $j$, since the first term is at least $0.4\,\lambda^2$. So $\mathbb Ee^{\lambda Y(T_*\wedge\tau)}\ge e^{\lambda y_0}\ge1+\lambda y_0$. Where $Y(T_*\wedge\tau)\le0$, the exponential is at most $1$. Elsewhere $Y\le h_1$. If $\lambda h_1\le1$, then
$$\mathbb P(Y(T_*\wedge\tau)>0)\ge\frac{\lambda y_0}{e^{\lambda h_1}-1}\ge\frac{y_0}{2h_1}.$$
* Let $\psi(y)=y(h_1-y)$. Its generator is $-g-B(h_1-2y)\le-g+Bh_1\le-\frac12$ on $(0,h_1)$ if $Bh_1\le\frac14$. At time $T_*\wedge\tau$ we have $-j\le Y\le h_1$, so $\psi\ge-2jh_1$. Hence $\frac12\mathbb E(T_*\wedge\tau)\le h_1y_0+2jh_1\le K_\varkappa h_1y_0$, since $j\le\frac{y_0}{c_3\sqrt\varkappa}$. So $\mathbb P(T_*>\tau)\le\frac{2K_\varkappa h_1y_0}\tau\le\frac{y_0}{4h_1}$ if $h_1^2\le\frac\tau{8K_\varkappa}$.

Fix $\tau$, then $h_0$, then $\mu_0$ so small that $y_0\le K_3\sqrt r<h_0$. The conditions on $h_1=h_0+j$ hold for $n\ge n_0$, since $j\to0$. The claim follows. Up to the time $T_*$ condition 1 holds. At this time $|t|\le\frac\varsigma4$, and $h_0\le w-c_3\sqrt r-B|t|\le h_1$, so $w\le1$. The probability is at least $c\,y_0\ge c\sqrt r$. No estimate of an overshoot below zero is needed: it only helps.

**Step 4: the rest of the block.** Let $t^*$ and $w^*$ be the time and height at the end of step 3. Let $\mathfrak f$ be the curve that is linear from $(t^*,w^*)$ to $(\varsigma,6)$, constant up to $1-\varsigma$, linear to $-\theta$ at $1$, and constant up to $\Lambda$. If $|w-\mathfrak f|\le\min(\frac{h_0}2,\zeta)$ on $[t^*,\Lambda]$, all conditions of $A'_e$ hold on this side. On $[t^*,\varsigma]$ the slope of $\mathfrak f$ is at least $\frac5\varsigma\ge B$, so $w\ge c_3\sqrt r+Bt+h_0-\frac{h_0}2$. By the strong Markov property the path after $t^*$ is a new compensated Poisson process. As $n\to\infty$ it converges in law, by the functional central limit theorem for martingales, to a Brownian motion with a variance in $[1-\epsilon,1+\epsilon]$, uniformly in $t^*$ and in the centre, since $f(e+\rho t)-f(e)\to0$ uniformly. The curves form a compact set in the space of continuous functions, and the Brownian law gives positive mass to every tube around a curve that starts at the starting point. So the probability is bounded below for $n\ge n_0$.

**Step 5: far away.** Given the configuration in $\mathbb B$, the other $n-N$ observations are independent with the law $P$ conditioned on the complement of $\mathbb B$. Let $t>\Lambda$. The conditional mean of $w(t)-w(\Lambda)$ is $\frac{nP-N}{n(1-P)}$ times the mass of the interval, in natural units. This is at most $KM\rho\,t$, so negligible. By the bound of Lemma 0 with $r=1$ the rest has a supremum over $[\Lambda,2^{i+1}\Lambda]$ with second moment at most $K\frac M\varphi2^i\Lambda$. So $|w(t)-w(\Lambda)|>\frac\Lambda{20}+\frac{t-\Lambda}{20}$ for some $t$ in $[2^i\Lambda,2^{i+1}\Lambda]$ has probability at most $\frac{KM}{\varphi2^i\Lambda}$. The sum over $i\ge0$ and both sides is at most $\frac12$ if $\Lambda\ge K\frac M\varphi$. Otherwise $|w(t)|\le\theta+\zeta+\frac t{20}\le\frac t{10}$ for all $t\ge\Lambda$.

Multiply the bounds: $c\cdot(c\sqrt r)^2\cdot\frac12$. $\square$

### 5.4 Proof of Theorem 2

First choose $\epsilon$. This gives $h$ and $\varkappa$ in Lemma 10, then $c_3,K_3,\Lambda$, then $\mu$, then $n_0$. The set $S$ is fixed, so $\tilde S$ and the centres are fixed. More allowed knots lower the loss. So Lemmas 11, 12 and 10(iii) give
$$\mathbb E(L_S-L_*)\ge\mathbb E(L_{\tilde S}-L_{\tilde S\cup\mathcal A})\ge\frac{c_3\varphi}{10n}\sum_i\sqrt{r_i}\,\mathbb P(A_{e_i})\ge\frac{c}n\sum_ir_i^{3/2}\ge\frac cn\Bigl(\frac nG\Bigr)^{1/2}=c\,(nG)^{-1/2}.\qquad\square$$

*Where $G\le C_0n$ is used.* Only through $\varkappa$: a gap must contain a number of observations whose mean is bounded below. *Where "fixed in advance" is used.* The centres must be fixed before the sample is seen. For a set $S$ chosen from the sample the theorem is false: $S$ may contain the knots of an optimal partition.

### 5.5 The proof in Lean

The proof in Lean is shorter. It uses no centres chosen in the gaps of $S$ and no lower bound for the probability of staying positive near a centre. Measure places by $TF(x)$, the *time*. One unit of time holds $T^2$ observations on average.

* *Blocks.* Near a Lebesgue point of $f'$ with $f'\ne0$ and $f>0$, take disjoint blocks of a fixed length in time. Call a block good if the empirical process has a bump there. On the two outer parts of the block it stays near a line. In between it is higher, except close to one place, where it comes back to the line. The process also has to grow at most linearly outside the block. With probability near one, at least $c_1T$ blocks are good ([`many_good`](../lean/MenuOrder/Supply.lean)). This does not involve $S$.
* *Forced knots.* On a good block the best histogram with knots in $S$ has knots in both outer parts, and it has a knot between them, close to the place where the process comes back ([`Good.outcome`](../lean/MenuOrder/Choice.lean)).
* *Gain or a low point of $S$.* Let $h>0$. Move the middle knots to the lowest place of the block. Either this lowers the loss by $c\,h/n$, or some $y\in S$ in the block is *nearly lowest*: the process stays above its value at $y$ up to $O(h)$ on the right and $O(h+\frac1T)$ on the left, for a fixed time.
* *Nearly lowest points are rare.* For a fixed $y$ this has probability at most $C\,h\,(h+\frac1T)$ ([`near_sample`](../lean/MenuOrder/Near.lean)). Each side contributes one factor, and one jump has size $\frac1T$.
* *Sum.* Add a grid of $K T$ points to $S$. This only lowers the loss, and $S$ still has at most $K'G$ points. The mean number of nearly lowest points is at most $K''Gh(h+\frac1T)$. For $h=\delta\min\{(T/G)^{1/2},T^2/G\}$ with $\delta$ small this is at most $\frac{c_1T}4$. So on average at least $\frac{c_1T}4$ blocks give a gain, and the excess is at least $\frac{c\,hT}n=c\,\delta\min\{(nG)^{-1/2},G^{-1}\}$ ([`dens_lower`](../lean/MenuOrder/Lower.lean)).

The set must be fixed before the sample is seen only for the bound on the mean number of nearly lowest points.

## 6. Simulation

`oracle/sim/manyknots/excess.cpp`, output `excess.csv`, about 90 seconds on one core (arguments: density, $T$, levels, repetitions, seed; the runs were `0 10 12 60 1`, `1 10 12 60 2`, `0 30 10 60 3`, `1 30 10 60 4`, `0 100 8 40 5`, `1 100 8 40 6`). For $f=\frac12+x$ and $f=2x$ the exact optimum on the nested grids $G=T2^j$ is computed by dynamic programming, with bins of at most $9n^{-1/3}$. The table shows $\sqrt{nG}\,\mathbb E(L_G-L_{2G})$. Standard errors are 1.9 to 7.5 percent. By Theorems 1 and 2 the sum of the differences from $G$ on, times $\sqrt{nG}$, lies between two positive constants for $T\le G\le n$.

| $G/T$ | $1$ | $2$ | $4$ | $8$ | $16$ | $32$ | $64$ | $128$ | $256$ | $512$ | $1024$ | $2048$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\frac12+x$, $n=10^3$ | .124 | .087 | .095 | .091 | .080 | .072 | .071 | .072 | .046 | .038 | .026 | .020 |
| $\frac12+x$, $n=27\cdot10^3$ | .138 | .105 | .092 | .077 | .073 | .068 | .068 | .060 | .059 | .057 | | |
| $\frac12+x$, $n=10^6$ | .128 | .107 | .093 | .083 | .075 | .069 | .066 | .060 | | | | |
| $2x$, $n=10^3$ | .316 | .215 | .208 | .170 | .155 | .143 | .126 | .131 | .099 | .078 | .052 | .039 |
| $2x$, $n=27\cdot10^3$ | .296 | .242 | .188 | .178 | .161 | .141 | .135 | .127 | .125 | .113 | | |
| $2x$, $n=10^6$ | .317 | .236 | .195 | .170 | .149 | .141 | .126 | .120 | | | | |

* For $G\le n$ the columns hardly depend on $n$. They fall slowly with $G/T$, as in the Brownian model ([mesh-excess.md](mesh-excess.md), section 6). This agrees with the uniform order.
* For $n=10^3$ the value $G=n$ is between $G/T=64$ and $128$. After it the numbers fall like $G^{-1/2}$. The product $G\,\mathbb E(L_G-L_{2G})$ is $.082,.074,.085,.084,.089$ for $\frac12+x$ and $.148,.159,.177,.168,.177$ for $2x$, from $G/T=128$ on. So the order is $\frac1G$ there.
* If the Brownian excess $\varphi(r)-C\approx c_\varphi r^{-1/2}$ is put into the limit for critical grids, the numbers for the two densities should be close to the ratio of $\int\theta^{1/2}(f|f'|)^{2/3}$ with $\theta=(f'^2/f)^{1/3}$, which is $0.99$ to $1.89$. For $n=10^6$ and $G/T=128$ this gives $.060/.99=.061$ and $.120/1.89=.064$.
* $f=2x$ has a zero at the end point. It makes no difference for the order, in agreement with Theorem 1.

`algebra.py` checks Lemmas 2, 3 and 8 on 240 random examples with three densities, by an exact dynamic program over pairs of knots. No violation. This tests the algebra, not the probability bounds. `margins.py` recomputes the numbers in section 5.2.

## 7. What a referee should check first

1. *Section 3.6, case 4.* The exchange of $X$ and $Z$, and that everything that depends on the old path is either bounded on $\mathcal B$ or becomes a function of the fresh path. This is the centre of the proof.
2. *Lemma 2.* The tax depends on three knots, not on one bin. The claim is that removing a knot raises the taxes of its neighbours by at most $p\phi_k$ in total.
3. *Points that are not regular.* (3.1) and Lemma 6. This is where zeros of $f$ and small values of $f$ are treated.
4. *Lemma 4.* The random rounding, and the term $\delta^2s_I^2/w$ for short bins.
5. *Section 5.2 (a).* Long bins that leave the interval where $f$ is nearly linear.
6. *Lemma 12, step 3.*

## 8. Open

* Convergence of $n^{2/3}(G/T)^{1/2}\,\mathbb E(L_G-L_*)$ for $G/T\to\infty$. For the Brownian model the limit exists ([phi-law-finite.md](phi-law-finite.md)). The candidate here is $c_\varphi\int\theta^{1/2}(f|f'|)^{2/3}$ with $\theta=(f'^2/f)^{1/3}$ and $c_\varphi=\lim\sqrt r(\varphi(r)-C)$.
* The line. Theorem 2 should carry over, since only one interval is used, but this is not proved. Step (a) of section 5.2 uses that the total length is $1$. Theorem 1 uses $\int|f'|<\infty$ and a compact interval.
* A rate for $n^{2/3}\,\mathbb EL_*\to C\int(f|f'|)^{2/3}$. The theorems compare $L_G$ with $L_*$ only.
* A Lean proof of Theorem 1 with one variable $R$ for all $d$-fine sets at once. For sets fixed before the sample, with uneven gaps, the bound in mean is [in Lean](#in-lean).
