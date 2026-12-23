# The variance and the normal limit of the bin count in Lean: design

**Status.** Design, under review. **Decision:** `forced_knot` is to be stated for slopes in $[1,\Lambda]$, so that the first half of the work also serves the larger class of [variance-all.md](variance-all.md). The proof with $\Lambda$ is section 3 of that note. The ballot lemmas and `efron_stein` start now, in `oracle/lean/CountClt`. Nothing here is formalized. The paper proof below is new in several places and has not been refereed. The contract in [section 12](#12-the-lean-contract) elaborates with `sorry`.
Sources: [variance-clt.md](variance-clt.md) = [D], [variance-general.md](variance-general.md) = [V], [variance-h1.md](variance-h1.md) = [H], [sharp-count-lean.md](sharp-count-lean.md) = [S].

Marks: **[P]** proved here in full. **[L]** already in Lean, with name. **[Q]** quoted from a note or from standard theory. **[G]** guess.

## 1. The theorem

**Class.** A density $f$ on $[0,1]$ is *sloped* if $f\in C^1$, $f>0$ and $f'\ne0$ on $[0,1]$.

> **Theorem.** There is one number $v>0$ such that for every sloped density $f$ and for the least and the greatest optimal count $m$
> $$\frac{\operatorname{Var}m}n\to v,\qquad\frac{m-\mathbb Em}{\sqrt n}\Rightarrow N(0,v).$$

Here $m=$ `loCount f X` or `hiCount f X` for $n$ independent observations. Both functions are measurable and lie in $[0,n]$ [L: `H1Density.counts_measurable`, `counts_range`]. So no measurable version has to be chosen for the statement.

**Why this class.**

* *Linear $f$ only* saves little. The only extra for $C^1$ is one additive error $\eta$ in the bias, and it tends to zero uniformly. The universal $v$ is a better statement than one number for a two-parameter family.
* *Corollary 5 of [H]* (Hölder slope with zeros of $f'$) needs bad runs, fine intervals and Lemma 3 of [H]. This is a second project on top of this one.
* The local lemmas are stated for one block or one window, under the hypothesis "$f$ is affine up to $\eta$ in local units". They can be reused for general $H^1$ densities at good points. Only the global sums (sections 6, 8, 9) use that every block is good.

**Milestones.** Each is a result by itself.

| | Result | Needs |
|---|---|---|
| M1 | *A cut in every run of blocks.* Among $k$ neighbouring blocks of length $bn^{-1/3}$ none contains a knot that all optimal partitions share, with probability at most $Ce^{-c\sqrt k}$ (Poisson model) | sections 3, 4, 5 |
| M2 | $\operatorname{Var}m\le Cn$ for fixed $n$. The trivial bound from $\mathbb Em^2$ is $n^{4/3}$ | M1, section 6 |
| M3 | $\operatorname{Var}m\ge cn$ in the Poisson model | M1, section 7 |
| M4 | $c\,n\le\operatorname{Var}m\le Cn$ for fixed $n$ | M5 (or section 11) |
| M5 | The theorem | M1 to M3, sections 8, 9 |

**Recommendation.** Take M2 as the first public milestone. It is short to state, new in Lean, and needs only half of the work. The lower bound for *every* nonuniform $H^1$ density is a good extension of M3, but not a good start. It needs all of M1, and in addition a count of good windows.

## 2. The route in short

1. **Poisson sample size, but no process.** `poissonSample μ r` is a mixture of iid samples. Independence of disjoint regions is in Lean. No Poisson process on the line, no Brownian motion, no Stein's method.
2. **An exact cut.** Approximate localization has errors that do not sum to $o(\sqrt n)$ over $n^{1/3}$ blocks. So all optimal partitions must share a knot exactly. This is the forced knot of [D] and [V], with simpler constants ([section 3](#3-the-forced-knot)).
3. **The probability of the shape by a ballot lemma.** The notes use a submartingale with exit times and Donsker's theorem. This is replaced by a counting lemma on the circle and the existing lemma `linear_tube` ([section 4](#4-the-probability-of-a-cut)). The new point: conditional on the number of points, a change of the slope of the cone is only a change of one number in the ballot lemma. No change of measure is needed.
4. **Efron–Stein for blocks** on a product space gives M2 and the bound for $T=m-\sum_a\hat m_a$ ([section 6](#6-upper-bounds)).
5. **Two cheap ways to fixed $n$.** Local quantities cost a constant factor [L: `iid_transfer`]. Global defects with small fourth moment cost a factor $n^{1/4}$, which is harmless.
6. **The normal limit for fixed $n$ by Fourier inversion** in the sample size ([section 9](#9-the-normal-limit-for-fixed-n)). No conditioning on the vector of window counts and no multinomial law.
7. **The constant.** For fixed $L$ a window of $L$ units has a limit variance $v_L$. It is defined as the limit of a sequence that is Cauchy, because the count is $L^2$-close to a continuous function of finitely many cell counts. Then $v=\lim v_L/L$ exists by a second Cauchy argument, and it is universal because $v_L$ is ([section 8](#8-the-window)). Subadditivity alone is not enough, since the local scale $N_0$ changes with $n$.
8. **$v>0$ by a covariance bound** ([section 7](#7-lower-bound)). Change the density in one window by a wave. The mean count drops, the likelihood ratio has bounded second moment. This replaces Lemma F of [D] and the conditioning of section 7 of [H].

**Rejected.**

* *Fixed $n$ and a martingale over blocks.* Revealing one block changes the counts of all later blocks by $O(1)$ points each. The effect on far optimal chains is not controlled.
* *The penalized value as a proxy for the count.* $(V_\lambda-V_0)/\lambda$ has bounded influence of blocks, but its distance to $m$ has no variance bound of order $o(n)$.
* *One-point Efron–Stein.* It gives $n^{4/3}$ ([D, section 5]).
* *Conditioning on all window counts* ([H, section 6]). Correct, but it needs multinomial laws and a window limit given the count.

### Notation

$W(x)=N[0,x)-nF(x)$ for a configuration $w$, with $n$ fixed and any number of points. The cost of a bin $[l,r)$ is $n\int_l^r\bigl(f-\frac{N[l,r)}{n(r-l)}\bigr)^2$ [L: `binCost`]. It equals
$$
\frac{(W(r)-W(l))^2}{n(r-l)}+n\int_l^r(f-\bar f)^2 .\tag{2.1}
$$
$\ell(x)=\bigl(\frac{f(x)}{nf'(x)^2}\bigr)^{1/3}$, $N_0=nf\ell$, $\varepsilon=N_0^{-1/2}\asymp n^{-1/3}$. In local units at $x$ (length $\ell$, height $\sqrt{N_0}$, cost $nf(x)$) a bin of length $h$ costs $\frac{(\Delta W)^2}h+\int(\varphi-\bar\varphi)^2$ with $\varphi(t)=\pm t+e(t)$, and $\sup_{|t|\le A}|e|\le\eta_n(A)\to0$ uniformly in $x$, by uniform continuity of $f'$. The sign does not matter.

*The problem on $[a,b)$*: partitions of $[a,b)$, so $a,b$ are knots. `winCounts f n a b w` is the set of its limiting counts, $m^-_{ab},m^+_{ab}$ are its extremes. $m_{ab}$ is one of the two.

*Marked partitions.* A knot at an observation may use the left or the right count. Limiting counts are the counts of exact minimizers among marked partitions [L for $[0,1]$: `exists_markedMin`, `oracleCounts_eq`]. The version for $[a,b)$ and for configurations of any size has the same proof (Lemma 0 in the table).

*Cut.* $\tau$ is a **cut** in $[c,d]$ if $\tau\in(c,d)$ and for all $0\le a\le c$, $d\le b\le1$ the set of counts of $[a,b)$ is the sum set of those of $[a,\tau)$ and $[\tau,b)$ (`Splits`). Then $m^\pm_{ab}=m^\pm_{a\tau}+m^\pm_{\tau b}$. If every marked minimizer on every such $[a,b)$ has the knot $\tau$ with its left count, $\tau$ is a cut, since the cost is additive over bins. [P]

$C,c$ depend on $f$ only, unless indexed.

## 3. The forced knot

**Shape.** Let $L(t),U(t)$ be the left and right values of the path, measured from $(\tau,W(\tau-))$. Let $C_1=100$, $s=\frac14$. For both values $z\in\{L(t),U(t)\}$

* (o) $L(0)=0<U(0)$,
* (a) $\min(C_1|t|,1)\le z\le2$ for $0<|t|<1$,
* (b) $-s(1+\rho)-\gamma\le z\le2$ for $1\le|t|\le1+\rho$,
* (c) $|z+s|t||\le\gamma$ for $1+\rho\le|t|\le R$.

**Lemma 1 (`forced_knot`) [P].** Let $R\ge2$. There are $\rho,\gamma,\eta>0$ that depend on $R$ only: if $|\varphi(t)-t|\le\eta$ on $[-R,R]$ and the path has the shape, then every cheapest chain from a knot in $[-R,-2]$ to one in $[2,R]$ contains $T=(0,0)$.

*Proof.* Let $\beta(l,r)=\int_l^r(\varphi-\bar\varphi)^2$. For disjoint bins in $[-R,R]$ the numbers $(\sum\beta)^{1/2}$ and $(\sum h^3/12)^{1/2}$ are the distances of $\varphi$ and $t$ from the step functions on these bins. So the two sums differ by at most $C_R\eta$, whatever the number of bins. Write
$\sigma=C(\rho+\gamma)+C_R\eta$ with absolute $C$, where $C$ may grow from line to line. $\sigma$ is as small as we like. For $B=B_1\cup B_2$
$$\tfrac{(h_1+h_2)^3}{12}=\tfrac{h_1^3}{12}+\tfrac{h_2^3}{12}+\tfrac{h_1h_2(h_1+h_2)}4.\tag{3.1}$$
Suppose a cheapest chain avoids $T$. Let $-a_0$ be its last knot $\le-1-\rho$ and $b_0$ its first $\ge1+\rho$. *Inside* knots have $|t|<1$, *ring* knots $1\le|t|<1+\rho$.
The *comparator* has the knots $-a_0,-(1+\rho),T,1+\rho,b_0$, and $\pm(1+\rho)$ is dropped if it is closer than $\gamma$ to the outer knot. By (c) its noise on the right is at most $s^2b_0+C\gamma$: the step from $1+\rho$ to $b_0$, of length $D\ge\gamma$, costs at most $(sD+2\gamma)^2/D\le s^2D+C\gamma$. Its bias on the right is at most $\frac{(1+\rho)^3+(b_0-1-\rho)^3}{12}+\sigma$. The same holds on the left.

*Case 1: no inside knot.* One bin $[-a,b]$ with $a,b\ge1$ contains $0$. If $b$ is a ring knot, the path from $b$ to $b_0$ costs by Cauchy–Schwarz at least $\frac{(s(b_0-1-\rho)-2\gamma)_+^2}{b_0-b}\ge s^2(b_0-b)-\sigma$. So the comparator has at most $s^2(a+b)+\sigma$ more noise. By (3.1) its bias is lower by at least $\frac{ab(a+b)}4-\sigma\ge\frac{a+b}4-\sigma$. As $s^2=\frac1{16}$ and $a+b\ge2$, the comparator is cheaper.

*Case 2: there are inside knots.* Their heights are positive, by (a), and because a knot at $t=0$ is not $T$. Let $P$ be the highest, with height $y$. From $P$ to $b_0$ the noise is at least
$$\frac{(y+sb_0-\gamma)^2}{b_0+1}\ge s^2(b_0+1)+2s(y-s-\gamma)\ge s^2b_0+2sy-s^2-\sigma ,$$
and the bias is at least $\frac{(b_0-1-\rho)^3}{12}-\sigma$. So the chain exceeds the comparator on each side by at least $2sy-s^2-\frac1{12}-\sigma$. The chain is cheapest, so $y\le\frac{1/16+1/12}{1/2}+\sigma<\frac12$. By (a) every inside knot has $|t|\le a_*$, where $a_*$ is the largest $|t|$ of an inside knot and $C_1a_*\le y$.

*Step 1: both outer neighbours are low.* Repeat with $|t|\le a_*$. The noise on the right is at least
$$\frac{(y+sb_0-\gamma)^2}{b_0+a_*}\ge s^2b_0+2sy-2s^2a_*-\sigma .$$
For the bias, if the last inside knot is followed by a ring knot, it is at least $\frac{(1-a_*)^3+(b_0-1-\rho)^3}{12}-\sigma$. If it is followed by $b_0$, (3.1) gives at least
$$\frac{(1+\rho-a_*)^3+(b_0-1-\rho)^3}{12}+\frac{(1+\rho-a_*)(b_0-1-\rho)(b_0-a_*)}4-\sigma.$$
The loss from $a_*$ is at most $a_*$, whatever $R$ is. Since $a_*\le y/100$, each side exceeds the comparator by at least $sy+\text{extra}-\sigma$ with $\text{extra}\ge0$. The two sides sum to at most zero. So $y\le\sigma$ and $\text{extra}\le\sigma$ on each side.

* If the last inside knot is followed by $b_0$: $\text{extra}\ge\frac18(b_0-1-\rho)$. So $b_0\le1+\sigma$, and the height there is at most $-sb_0+\gamma\le-\frac s2$ and at least $-1$.
* If it is followed by a ring knot at $c$ with height $-sc+z$: suppose $z\ge\frac s2$. By (b) $z\le3$. Let $D=b_0-c>0$, possibly tiny, and $z'=z-\gamma$. The true noise from $P$ over $c$ to $b_0$ is at least $\frac{(y+sc-z)^2}{c+a_*}+\frac{(sD+z')^2}D$. The first term is at least $\frac{(sc-z')^2}c-C(y+a_*+\gamma)$. And
$$\frac{(sc-z')^2}c+\frac{(sD+z')^2}D=s^2b_0+z'^2\Bigl(\frac1c+\frac1D\Bigr)\ge s^2b_0+\frac{z'^2}{1+\rho}.$$
So this side exceeds the comparator by at least $\frac{z'^2}2-\sigma$, and the other side by at least $-\sigma$. For small $\sigma$ this contradicts $z'\ge\frac s2-\gamma$. Hence $z<\frac s2$, and the height is at most $-\frac s2$, and at least $-1$ by (b).

So the neighbours of the group of inside knots are $(b',-h')$ and $(-a',-h)$ with $1\le a',b'\le2$ and $\frac s2\le h,h'\le1$.

*Step 2: replace all inside knots by $T$.* No small error may be lost here, so the true bias $\beta$ is used. The noise from $P$ to $b'$ was at least $\frac{(y+h')^2}{b'+a_*}$ and becomes $\frac{h'^2}{b'}$. It falls by at least
$$\frac{2yh'}{b'+a_*}-\frac{h'^2a_*}{b'(b'+a_*)}\ge\frac{sy}3-a_* .$$
If the last inside knot is at $t\ge0$, then $\beta(0,b')\le\beta(t,b')+t\sup_{[0,2]}|\varphi-c|^2$ with $c$ the mean on $[t,b']$. So the bias rises by at most $5a_*$. If $t<0$ it falls. The same holds on the left. The total saving is at least $2\bigl(\frac{sy}3-6a_*\bigr)\ge2y\bigl(\frac1{12}-\frac6{100}\bigr)>0$. So the chain was not cheapest. $\square$

*Check (floating point).* 60 random shapes with exact shortest paths for each of $C_1\in\{1,5,30,100,1000\}$ and $\eta\in\{0,0.002\}$, $R=8$, $\rho=0.005$, $\gamma=0.0005$: $T$ was forced in all 600 cases.

Compared with [V, Lemma 3]: height 1 in place of $M=4$, $C_1=100$ in place of $204$, and no factor 2 in the slope. Compared with [H, Lemma 1]: the proof is written out, not quoted.

## 4. The probability of a cut

### 4.1 The ballot lemma

**Lemma 2 [P].** Let $x_1,\dots,x_k$ be independent and uniform on $[0,1)$, $\kappa>0$, and $N(u)=\#\{i:x_i<u\}$. Let $A_k(r)$ be the event that $|\#\{i:x_i\in[u,u')\}-\kappa(u'-u)|\le r$ for all $0\le u\le u'\le1$.

1. (`ballot_low`) $\Pr\bigl(A_k(3r),\ N(u)\le\kappa u\ \forall u\in[0,1]\bigr)\ge\bigl(1-\frac k\kappa\bigr)\Pr(A_k(r))$.
2. (`ballot_high`) $\Pr\bigl(A_k(3r+1),\ 1+N(u+)\ge\kappa u\ \forall u\in[0,1]\bigr)\ge\bigl(1-\frac\kappa{k+1}\bigr)\Pr(A_{k+1}(r))$.

*Proof.* Identify $[0,1)$ with the circle. An arc is a union of at most two intervals. So on $A_k(r)$ all arcs have error at most $2r$.

(1) Let $k<\kappa$. Extend $D(t)=\kappa t-N(t)$ to $\mathbb R$ by $D(t+1)=D(t)+\kappa-k$. Call $t$ good if $D(t')\ge D(t)$ for all $t'\ge t$. The function $g(t)=\inf_{t'\ge t}D(t')$ is nondecreasing with $g(t+1)=g(t)+\kappa-k$. It increases only on the good set, and there with slope at most $\kappa$. So the good set has measure at least $\frac{\kappa-k}\kappa$ in $[0,1)$, *for every configuration*. If $\theta$ is good, the configuration rotated by $-\theta$ satisfies $N(u)\le\kappa u$. The law is invariant under rotations. Average over $\theta$ on the event $A_k(r)$.

(2) Take $k+1$ points, $k+1>\kappa$. Let $h(t)=N(t+)-\kappa t$, extended by $h(t+1)=h(t)+k+1-\kappa$. Call $x_i$ good if $h(t')\ge h(x_i-)$ for all $t'\ge x_i$. Now $g(t)=\inf_{t'\ge t}h(t')$ increases by $k+1-\kappa$ over one period. Between two points $h$ falls, so $g$ is constant there. At a point $g$ jumps only if the point is good, and by at most $h(x_i)-h(x_i-)=1$. So at least $k+1-\kappa$ points are good, *for every configuration*. By symmetry $x_1$ is good on $A_{k+1}(r)$ with probability at least $\frac{k+1-\kappa}{k+1}\Pr(A_{k+1}(r))$. The other $k$ points, measured from $x_1$ on the circle, are independent and uniform. If $x_1$ is good, they satisfy $1+N(u+)\ge\kappa u$. $\square$

*Check.* Without the events $A$, $2\cdot10^5$ samples each: (1) holds with equality (0.2396 against 0.2395 for $k=20$, $\kappa=26.3$). (2) holds with room (0.554 against 0.300 for $k=20$, $\kappa=14.7$).

*Lean.* Rotate by hand with `Int.fract`, or use `AddCircle` and its Haar measure. For the count of good points a finite version is easier: sort the points and use the cyclic lemma for a periodic sequence with steps at most one.

### 4.2 The shape

Work at a block in the Poisson model. In local units at its centre the points have rate $\lambda(t)\varepsilon^{-2}$ with $\lambda=1+o(1)$ on bounded sets.

**Lemma 3 [P].** Let $R,\rho,\gamma$ be given. There are $p_1>0$, $n_0$ such that for $n\ge n_0$ and every interval $J$ of length $\frac14$ with $[-R-1,R+1]+J$ in $[0,1]$, with probability at least $p_1$ there is an observation in $J$ with the shape.

*Proof.* *At most one.* If $\tau<\tau'$ in $J$ both have the shape, (a) at $\tau$ gives $W(\tau'-)>W(\tau-)$, and (a) at $\tau'$ gives the reverse. So the probability equals the expected number.

*The expected number.* For the mixture $\sum_np_n\mu^n$ and a function $\phi(x;\text{rest})$ that is symmetric in the rest
$$\mathbb E\sum_i\phi(x_i;w\setminus x_i)=r\int\mathbb E\,\phi(x;w)\,\mu(dx),\tag{4.1}$$
because $np_n=rp_{n-1}$. For fixed $x$ the shape is the intersection of an event on the right and one on the left of $x$. They depend on disjoint regions. So it is enough that each has probability at least $c\,\varepsilon$: then the expected number is at least $\frac14\cdot\frac12\varepsilon^{-2}\cdot c^2\varepsilon^2$.

*Right side, near part $[0,t_0]$.* $t_0\le\frac1{64C_1^2}$ is small and fixed. Let $\Lambda=\varepsilon^{-2}\int_0^{t_0}\lambda$ and $u(t)=\varepsilon^{-2}\int_0^t\lambda/\Lambda$. Given that there are $k$ points in $(0,t_0]$, their images under $u$ are independent and uniform. The path from $\tau$ is $W(t)=\varepsilon(1+N(u)-\Lambda u)$. Put $\kappa=\Lambda(1+2C_1\varepsilon)$. If $1+N(u+)\ge\kappa u$ for all $u$, then
$$W(t)\ge2C_1\varepsilon^2\Lambda u\ge C_1t .$$
**So the cone condition is the ballot event with another $\kappa$.** Let $k$ satisfy $\sqrt\Lambda\le k-\kappa\le2\sqrt\Lambda$. Here $\kappa-\Lambda=2C_1\varepsilon\Lambda\le2C_1\sqrt{2t_0}\sqrt\Lambda\le\sqrt\Lambda$. So the range has length $\sqrt\Lambda$ and lies in $\Lambda+[\sqrt\Lambda,3\sqrt\Lambda]$. A Poisson variable of mean $\Lambda$ is in it with probability at least $c_1$, absolute. By Lemma 2(2) with $r=\frac1{8\varepsilon}$
$$\Pr(\text{near part, all increments}\le1)\ \ge\ \sum_{k\text{ in range}}p_\Lambda(k)\frac{\sqrt\Lambda}{2\Lambda}\Pr(A_{k+1}(r))\ \ge\ \frac1{2\sqrt\Lambda}\Bigl(c_1-C\Pr(A^c)\Bigr).$$
Up to a factor for the added point, $\Pr(A^c)$ is the probability that the Poisson path moves by more than $\frac18-C\sqrt{t_0}$ on $[0,t_0]$. By the fourth moment maximal bound it is at most $Ct_0^2$. Choose $t_0$ so that this is below $c_1/2$. As $\Lambda\le2t_0\varepsilon^{-2}$, the result is at least $c\,\varepsilon$. At the end $\frac12\sqrt{t_0}\le W(t_0)\le5\sqrt{t_0}$.

*Right side, far part.* On $[t_0,R+1]$ follow a piecewise linear path: from $W(t_0)$ to $\frac32$ on $[t_0,2t_0]$, constant to $1$, linear to $-s(1+\rho)$ on $[1,1+\rho]$, then slope $-s$. Tubes of width $\delta_1=\frac1{16}\min(\sqrt{t_0},\gamma)$ divided by the number of pieces suffice for (a) to (c), as $\sqrt{t_0}\ge8C_1t_0$. The targets depend on the value at the start of each piece. This value lies in a bounded set, so finitely many targets suffice. Each tube has probability bounded below [L: `linear_tube`, and `return_tube` for the choice of the target], and the pieces are independent.

*Left side.* Backwards in time the path falls by $\varepsilon$ at a point and rises in between. With $\kappa=\Lambda(1-2C_1\varepsilon)$ the event $N(u)\le\kappa u$ gives $W\ge C_1|t|$. Use Lemma 2(1) and the range $\sqrt\Lambda\le\kappa-k\le2\sqrt\Lambda$. The rest is the same. $\square$

### 4.3 From the shape to a cut

Blocks have between $b$ and $2b$ units, $b=2R+6$. (All local units at different places agree up to constant factors, since $f$ and $|f'|$ are bounded above and below. In Lean blocks have lengths in $[b,2b)\,n^{-1/3}$ with another constant $b$.)

**The event $S_j$.** Block $j$ has an observation $\tau_j$ with the shape in its central interval, and all increments of $W$ outward from the two ends of the block are at most $B_1+s'$ at distance $s'$, up to $0$ and $1$ (*guards*). By (a) to (c), $|W|\le B_0:=3+\frac R4$ on $[\tau_j-R,\tau_j+R]$. The remaining strip of the block between $\tau_j\pm R$ and the end of the block has bounded length. Require $|W-W(\tau_j\pm R)|\le1$ there, by one more tube. So $|W|\le B_0+1$ in the block.

**Lemma 4 [P].** For suitable $R$, depending on $f$ through $c_f=\inf|f'|/\sup|f'|$, and for $n\ge n_0$, on $S_j$ the observation $\tau_j$ is a cut in block $j$.

*Proof.* Let $[a,b)$ contain the block, and take a marked minimizer on $[a,b)$. By Lemma 1 it suffices to find a knot in $[2,R]$ and one in $[-R,-2]$, measured from $\tau_j$. Let a bin $[l,r]$ contain $[2,R]$. Test the midpoint $p$, at distances $A_1,A_2\ge\frac{R-2}2$ from the ends. The heights at $l$ and $r$ are at most $B_0+B_1+1+A_1$ and $B_0+B_1+1+A_2$. The chord at $p$ gives weight $\frac{A_2}{A_1+A_2}$ to $l$. So height minus chord is at most
$$|d|\le2(B_0+1)+B_1+2\min(A_1,A_2).$$
By (2.1) the split gains if $|d|<|\Delta|$, where $\Delta$ is the deviation of $F$ from its chord in local units, and $|\Delta|\ge\frac{c_f}2A_1A_2$ since $f$ is monotone with $|f'|\ge c_f|f'(\tau_j)|$ [compare L: `chord_slope`]. As $B_0+1=4+\frac R4\le\min(A_1,A_2)+5$ and $\max(A_1,A_2)\ge\frac{R-2}2$, this holds for $R\ge C(1+B_1)/c_f$. $\square$

*Order of constants:* $B_1$, then $R$, then $\rho,\gamma,\eta$ (Lemma 1), $t_0$, $p_1$, $n_0$. $B_1$ does not depend on $R$.

*No bound on long bins is needed.* This is where the class of sloped densities helps: Lemma 5 of [V] and Lemma 2 of [H] are not used.

## 5. Runs without a cut

**Lemma 5 (`run_prob`) [P].** Poisson model, $n\ge n_0$. Among $k$ consecutive blocks none has $S_j$ with probability at most $Ce^{-c\sqrt k}$. The same holds for "$S_j$ for $w$ and for $w'$", where $w'$ is obtained from $w$ by an independent new configuration in one block $i$ outside the row.

*Proof.* For one interval of length one, $\Pr(\sup|W|>x)\le Ce^{-cx}$ for $x\le c\,\varepsilon^{-1}$ [L in uniform time: `guard_radius`, private in `Guards.lean`, and `zone_guard`]. So a guard of a given block is violated at a distance of more than $q$ blocks with probability at most $Ce^{-cq}$, and somewhere with probability at most $\frac18$ if $B_1$ is large. Let $S_j^q$ be $S_j$ with guards only up to $q$ blocks away. The guards use other regions than the shape, so $\Pr(S_j^q)\ge p_2>0$.
Let $q=\lfloor\sqrt k\rfloor$. Take $\lfloor c\sqrt k\rfloor$ blocks of the row whose $q$-neighbourhoods are disjoint and do not contain $i$. The events $S_j^q$ are independent [L: `AlmostSure.region_indep`] and are the same for $w$ and $w'$. All fail with probability at most $(1-p_2)^{c\sqrt k}$. A violation at a distance of more than $q$ blocks, for one of the $k$ blocks and for $w$ or $w'$, has probability at most $2Cke^{-cq}$. $\square$

**Lemma 6 (envelope) [P, from L].** Poisson model. For each block $i$ and $k\ge0$ there is $Y_{i,k}$ with $\|Y_{i,k}\|_q\le C_q(k+1)n^{1/3}$ for all $q$, such that for every interval problem and every two cuts or ends $\kappa_-<\kappa_+$ in the blocks $i-k,\dots,i+k$ the counts of $[\kappa_-,\kappa_+)$ are at most $Y_{i,k}$.

*Proof.* Compare with the partition of $[\kappa_-,\kappa_+)$ at the block ends. All its bins have at least one unit of length, since cuts lie in the central part of a block. So the cost of the minimizer is at most $C\sum(1+\operatorname{osc}^2)$ over the $2k+1$ blocks, in local units. This bounds the energy of its fitted curve. For one block of energy $E$ the number of bins is at most $n^{1/3}(Q+V+CE)$ [L for fixed $n$: `window_ups`, `window_tube`, `window_constant`]. $V$ is a sum over depths $p$ of $2^{p+1}$ terms $2^{-5p/4}Q_c^3$, so by Minkowski it has all moments. The proofs in Lean start from the Poisson model (`local_envelope_moments`), so this version is a repackaging. $\square$

## 6. Upper bounds

### 6.1 The product space

**Lemma 7 (glue) [P].** Let $[0,1)$ be cut into blocks $1,\dots,K$. On $\Omega=\prod_i$ (Poisson configurations of block $i$) with the product law, the union of the configurations has the law of `poissonSample`, for all events that depend on counts only. *Proof.* Both laws give independent Poisson counts to disjoint sets. Compare the characteristic functions of finitely many counts, as in `independent_regions`. $\square$

So all Poisson statements can be read on $\Omega$. Resampling block $i$ is `Function.update`.

**Lemma 8 (`efron_stein`) [P].** $\operatorname{Var}T\le\frac12\sum_i\mathbb E\,(T-T^{(i)})^2$ for $T\in L^2$ of a finite product.
*Proof.* Let $E_i$ be integration over coordinate $i$. For two factors
$\operatorname{Var}T=\mathbb E\operatorname{Var}(T\mid\omega_2)+\operatorname{Var}(E_1T)$, and $\operatorname{Var}(E_1T)\le\mathbb E\operatorname{Var}(T\mid\omega_1)$ by Jensen. Use induction on the number of factors, where the same step gives $\mathbb E(E_1T-E_1T^{(i)})^2\le\mathbb E(T-T^{(i)})^2$. Finally $\operatorname{Var}(T\mid\text{others})=\frac12\mathbb E[(T-T^{(i)})^2\mid\text{others}]$. $\square$

### 6.2 The defect of a decomposition

**Proposition 8 (`defect_variance`) [P].** Let $z_0<\dots<z_K$ in $[0,1]$ with gaps at least $bn^{-1/3}$, and
$$T=m_{z_0z_K}-\sum_{a<K}m_{z_az_{a+1}}.$$
In the Poisson model $\operatorname{Var}T\le CKn^{2/3}$ and $\operatorname{Var}m_{z_0z_K}\le C(z_K-z_0)n+Cn^{2/3}$. $C$ depends on neither $K$ nor $z$.

*Proof.* Cut each window $[z_a,z_{a+1})$ into blocks of length in $[b,2b)n^{-1/3}$. Resample block $i$, in window $a$. Let $\tau_-$ and $\tau_+$ be the cuts from the nearest blocks on the left and right of $i$ in which $S_j$ holds for $w$ and for $w'$. If there is none on a side, take $z_0$ or $z_K$. Let $D_i$ be the larger number of blocks passed. By additivity at cuts
$$m_{z_0z_K}(w)-m_{z_0z_K}(w')=m_{\tau_-\tau_+}(w)-m_{\tau_-\tau_+}(w').$$
All windows except $a$ are unchanged. **If $\tau_-,\tau_+$ both lie in window $a$, they are cuts of the problem on this window too, and its count changes by the same amount. So $T(w)=T(w')$.** Otherwise $D_i\ge h_i$, the number of blocks between $i$ and the nearer end of window $a$. In this case the count of window $a$ changes only between $\max(\tau_-,z_a)$ and $\min(\tau_+,z_{a+1})$. By Lemma 6, $|T-T'|\le2(Y_{i,D_i}+Y'_{i,D_i})$. With Lemma 5 and the Cauchy–Schwarz inequality
$$\mathbb E(T-T')^2\le\sum_{k\ge h_i}\Pr(D_i=k)^{1/2}\,C(k+1)^2n^{2/3}\le Cn^{2/3}e^{-c\sqrt{h_i}} .$$
In one window the sum over $i$ is at most $Cn^{2/3}$. Use Lemma 8. For the second claim there are no windows, all blocks count, and there are at most $C(z_K-z_0)n^{1/3}+1$ of them. $\square$

This form avoids charging bins to blocks and a measurable choice of a minimizer.

**Remark (first moment) [P].** $\mathbb E|T|\le CKn^{1/3}$. Take the cuts nearest to each $z_a$. Then $T$ is a sum over the inner points $z_a$ of differences of counts between the two neighbouring cuts, if every window contains a cut. If windows without a cut follow each other, treat them as one run. The run lengths have summable tails by Lemma 5.

### 6.3 Fixed $n$

**Lemma 9 [P].**
(a) (local) Let $Z\ge0$ depend on the data in a region of probability at most $\frac12$. Then $\mathbb E_nZ\le C\,\mathbb E_{\rm Poi}Z$ [L: second part of `iid_transfer`].
(b) (`defect_transfer`) For any measurable $D$, $\mathbb E_nD^2\le\bigl(C\sqrt n\,\mathbb E_{\rm Poi}D^4\bigr)^{1/2}$.
*Proof of (b).* $(\mathbb E_nD^2)^2\le\mathbb E_nD^4$, and $\Pr(N=n)\,\mathbb E_nD^4\le\mathbb E_{\rm Poi}D^4$ with $\Pr(N=n)\ge c\,n^{-1/2}$ [L: `poisson_atom_bounds`]. $\square$

**Three parts.** Cut $[0,1]$ at two points $q_1<q_2$ into parts of probability at most $\frac12$. Let $m^{1},m^2,m^3$ be the counts of the three problems and $D=m-m^1-m^2-m^3$. As in the remark, $D$ is a difference of counts between the cuts next to $q_1,q_2$. So $\mathbb E_{\rm Poi}D^4\le Cn^{4/3}$ by Lemmas 5 and 6, and by (b)
$$\mathbb E_nD^2\le C\,n^{\frac14+\frac23}=Cn^{11/12}=o(n).\tag{6.1}$$

**Theorem M2 (`variance_upper`) [P].** $\operatorname{Var}_nm\le Cn$. *Proof.* By (a) and Proposition 8, $\mathbb E_n(m^i-\mathbb E_{\rm Poi}m^i)^2\le C\operatorname{Var}_{\rm Poi}m^i\le Cn$. Add the three parts and (6.1). For small $n$ use $m\le n$. $\square$

## 7. Lower bound

**Proposition 13 (`variance_lower`) [P].** In the Poisson model $\operatorname{Var}m\ge cn$ for $n\ge n_0$.

*Set-up.* Cut $[0,1]$ into $K$ windows $I_a$ of $L$ units, with a fixed large $L$, so $K\asymp n^{1/3}/L$. Let $S$ be a large number. In $I_a$ let $h_a$ be a square wave with values $\pm S\varepsilon$ whose integral $\zeta_a(x)=\varepsilon n\int_{z_a}^xfh_a$ is, in local units, a triangular wave with slopes $\pm S$ (up to $1+o(1)$) and period 2, zero at the integers. Extend it by $0$. Let
$$\rho_a=\prod_{x_i\in I_a}(1+h_a(x_i)),\qquad\xi_a=\rho_a-1 .$$
As $\int fh_a=0$, $\rho_a$ is the likelihood ratio of the Poisson sample with density $f(1+h_a)$ against that with density $f$. The $\xi_a$ are independent with mean zero, and $\mathbb E\xi_a^2=\exp\bigl(n\int fh_a^2\bigr)-1\le e^{2S^2L}$. Hence
$$\operatorname{Var}m\ \ge\ \frac{\bigl(\sum_a\operatorname{Cov}(m,\xi_a)\bigr)^2}{\sum_a\mathbb E\xi_a^2},\qquad\operatorname{Cov}(m,\xi_a)=\mathbb E_am-\mathbb Em,\tag{7.1}$$
where $\mathbb E_a$ is the mean for the density $f(1+h_a)$, with **the same target $f$ in the loss**. It remains to show, for suitable $S$ and then $L$,
$$\sum_a(\mathbb E_am-\mathbb Em)\le-c\,n^{2/3}.\tag{7.2}$$
Then $\operatorname{Var}m\ge\frac{c^2n^{4/3}}{Ke^{2S^2L}}\ge c'n$.

*Step 1, outside the window.* Let $w,w'$ agree outside $I_a$ and be independent inside, with densities $f$ and $f(1+h_a)$. Let $\tau_-,\tau_+$ be the nearest common cuts outside $I_a$. In $w'$ the path in $I_a$ is a compensated Poisson path plus $\zeta_a$, and $|\zeta_a|\le S$. So the guards of blocks at a distance of more than $C S$ units are affected only as in Lemma 5. The numbers of blocks between $I_a$ and $\tau_\pm$ have moments bounded by $C_S$, for both laws. So
$$\mathbb E_am-\mathbb Em=\mathbb E\,m_{\tau_-\tau_+}(w')-\mathbb E\,m_{\tau_-\tau_+}(w)\le\mathbb E\,m_{\tau_-\tau_+}(w')-\mathbb E\,m_{I_a}(w)+Cn^{1/3}.$$
The last step is the remark in 6.2 for the original density: $\mathbb E(m_{I_a}-m_{\tau_-\tau_+})^+\le Cn^{1/3}$ with $C$ independent of $L$ and $S$.

*Step 2, few bins for the wave.* Claim: $\varepsilon\,\mathbb E\,m_{\tau_-\tau_+}(w')\le CS^{-1/2}L+C'_S+o(1)$ as $n\to\infty$.
Let $W^0$ be the compensated path of $w'$, so $W'=W^0+\zeta_a$, and let $u$ be the piecewise linear curve through the knots of a minimizer. Compare with the partition at the integers in $I_a$ and at the block ends outside. **There $\zeta_a=0$**, so
$$\mathcal E:=\int u'^2\le C\sum(1+\operatorname{osc}^2W^0),\qquad\mathbb E\mathcal E\le C(L+C_S),$$
without a factor $S^2$ at $L$.

By [S, Lemma 2] on a cell of length $\delta$, for the path $W^0$ and the curve $v=u-\zeta_a$, the number of bins inside the cell is at most
$$\frac{\sqrt\delta}\varepsilon\Bigl(Q+V+C\int_{\rm cell}v'^2\Bigr),\qquad\int_{\rm cell}v'^2\le2\int_{\rm cell}u'^2+2S^2\delta .\tag{7.3}$$
*Outside $I_a$* use cells of length $S^{-1}$. The total is at most $\varepsilon^{-1}\bigl(S^{1/2}C_S+CS^{-1/2}\mathcal E\bigr)$ in the mean, which is covered by the claim.

*Inside $I_a$* take one half wave $H$ of length 1, on which $\zeta_a$ has slope $\pm S$, and $\mathcal E_H=\int_Hu'^2$. Let $t<t'$ be the first and the last knot in $H$ and $r=t'-t$. Knots lie on the path, so
$$Sr=|\zeta_a(t')-\zeta_a(t)|\le|W^0(t')-W^0(t)|+\sqrt{\mathcal E_Hr}+2\varepsilon .$$
Let $\delta_0=S^{-5/3}$. Let $B_H$ be the event that $|W^0(t')-W^0(t)|\ge\frac{Sr}4$ for some $t,t'\in H$ with $r\ge\delta_0$. By the maximal inequality with a high moment $q$, summed over dyadic $r\geq\delta_0$,
$$\Pr(B_H)\le C_q\sum_{2^k\le2S^{5/3}}2^k\,\frac{2^{-kq/2}}{(S2^{-k})^q}\le C_qS^{\frac53-\frac q6}\le S^{-6}\quad(q=48,\ S\text{ large}).$$

* *Off $B_H$:* $r\le\max(\delta_0,CS^{-2}\mathcal E_H)$. So the knots in $H$ meet at most $\nu=3+CS^{-1/3}\mathcal E_H$ cells of length $\delta_0$. In (7.3) $S^2\delta_0=S^{1/3}$. Use $Q+V\le S^{1/3}+(Q+V)\mathbf 1\{Q+V>S^{1/3}\}$, and sum the second term over *all* cells of $H$: its mean is at most $S^{5/3}C_pS^{-p/3}\le1$. So the number of bins in $H$ is at most
$$\frac{S^{-5/6}}\varepsilon\,C\bigl(S^{1/3}\nu+\mathcal E_H+\Theta_H\bigr)+2\nu\le\frac C\varepsilon S^{-1/2}(1+\mathcal E_H+\Theta_H)+2\nu,\qquad\mathbb E\Theta_H\le1 .$$
* *On $B_H$:* use cells of length $S^{-1}$. By (7.3) the number is at most $\frac C\varepsilon S^{-1/2}\bigl(\mathcal E_H+\mathbf 1_{B_H}(S^2+\sum(Q+V))\bigr)$. The mean of the second term is at most $CS^2\Pr(B_H)^{1/2}\le1$.

Sum over the half waves. This proves the claim.

*Step 3, the mean of the count.* $\sum_a\mathbb E\,m_{I_a}\ge c_0n^{2/3}-CKn^{1/3}$ with $c_0,C$ independent of $L$. For fixed $n$ this follows from $\mathbb E_nm\ge c_0n^{2/3}$ [L: `h1_count_order`], the remark in 6.2 for the three parts, Lemma 9(a), and (6.1). By Lemma 10 below the window means in the two models differ by $o(n^{1/3})$ each.

*Conclusion.* $\sum_a(\mathbb E_am-\mathbb Em)\le Kn^{1/3}(C+CS^{-1/2}L+C_S')-c_0n^{2/3}$, and $Kn^{1/3}\le Cn^{2/3}/L$. So the sum is at most $n^{2/3}\bigl(CS^{-1/2}+C_S''/L-c_0\bigr)$. Choose $S$, then $L$. This is (7.2). $\square$

**Lemma 10 (`window_tv`) [P].** Let $\Phi$ depend on the data in an interval of probability $p_n\to0$ with $np_n\to\infty$. Then $|\mathbb E_n\Phi-\mathbb E_{\rm Poi}\Phi|\le o(1)\,\|\Phi\|_{L^2({\rm Poi})}$, uniformly in $\Phi$ and in the interval.
*Proof.* The law of the data under $N=n$ has the density $\varrho=\Pr(N^c=n-k)/\Pr(N=n)$ at $k$ points, where $N^c$ is the count of the complement. $\varrho\le C$ [L], $\mathbb E\varrho=1$, and $\varrho\to1$ for $|k-np_n|\le B\sqrt{np_n}$ by Stirling's formula. So $\mathbb E(\varrho-1)^2\to0$. $\square$

*Fixed $n$ and other densities.* (7.1) also works directly for fixed $n$: $\rho_a$ is the likelihood ratio of $n$ independent observations with density $f(1+h_a)$, $\mathbb E\xi_a\xi_b=0$ since $\int fh_ah_b=0$, and $\mathbb E\xi_a^2=(1+\int fh_a^2)^n-1$. For a general nonuniform $H^1$ density use only windows at good points of [H, section 1], and a lower bound for $\sum_a\mathbb Em_{I_a}$ over these windows. This looks like the cheapest way to $\operatorname{Var}m\ge cn$ for every nonuniform $H^1$ density. It is **not** written out here, since (7.2) then needs cuts near good points only and Lemma 4 without the global lower bound for $|f'|$. [G: 1500 further lines.]

## 8. The window

### 8.1 The statement

**Proposition 12 (`window_limit`) [P, with inputs from L].** For each $L>0$ there are numbers $a_L,v_L$ with the following property. Let $f$ be sloped, and let $I_n=[x_n,y_n]\subset[0,1]$ have $(y_n-x_n)/\ell(x_n)\to L$. In the Poisson model, for $m=m^\pm_{I_n}$, $N_0=N_0(x_n)$ and $\nu=N(I_n)$
$$\frac{\mathbb Em}{\sqrt{N_0}}\to a_L,\qquad\frac{\operatorname{Var}m}{N_0}\to v_L,\qquad\frac{\operatorname{Cov}(m,\nu)}{N_0}\to0 .$$

The numbers do not depend on $f$, on the sequence, on the sign of $f'$, and on the choice of $m^-$ or $m^+$. Uniformity over all windows of one $f$ follows: take for each $n$ the worst window.
By Lemma 10 it is enough to prove this for fixed $n$, where the existing Lean lemmas live.

*The model.* For $\delta=L/k$ let $g_1,\dots,g_k$ be independent standard normal, and $V_\eta(g)$ the least value of $\text{cost}+\eta\Phi$ over chains of mesh points from $0$ to $L$, where $\Phi$ is the tube mass of width $a$ [L: `best`, `cst`, `tub`, section 4 of [S]]. Put $A^+_\eta=\frac{V_\eta-V_0}\eta$, $A^-_\eta=\frac{V_0-V_{-\eta}}\eta$. Then $0\le A^\pm_\eta\le L/a$, and for every chain $\pi$ of excess $z$ [L: `best_tilt_le`]
$$A^+_\eta-\frac z\eta\le\Phi(\pi)\le A^-_\eta+\frac z\eta .\tag{8.1}$$

### 8.2 Rigidity for a fixed length

**Lemma 11 (`rigid_window`) [P].** Let $L,a,\vartheta>0$. There are $\eta_0,\delta_0>0$ such that $\mathbb E[A^-_\eta-A^+_\eta]\le\vartheta$ for $0<\eta\le\eta_0$ and $\delta\le\delta_0$.

*Note.* `rigidity` in Lean is this statement for $L\ge M_0(\vartheta)$ with error $\vartheta L$. That is not enough: we need $\vartheta\to0$ for fixed $L$. The new proof is shorter, because all chains start at the same point.

*Proof.* Let $\pi,\pi'$ attain $V_{-\eta}$ and $V_\eta$, with excesses $z,z'$. By (4.3) of [S]
$$0\le\eta(A^-_\eta-A^+_\eta)=\eta(\Phi(\pi)-\Phi(\pi'))-z-z' .\tag{8.2}$$
So $z+z'\le\eta L/a$. Fix $\nu>0$. Cut $[0,L]$ into $H$ intervals $e$ of length $r\le1$.

* *Energy.* The cost of $\pi,\pi'$ is at most $E_0:=W(L)^2/L+L^3/12+1$. Off an event of probability $\nu$, $E_0\le E(\nu)$.
* *Slopes.* By `second_mean`, with the fixed ends $0,L$, $\mathbb E\mathcal D_e\le C_1t^2$ for $0<t\le1$. So $\mathcal D_e\le t\varrho$ for all $e$, off an event of probability at most $HC_1t/\varrho$. By `slope_compare` in both orders
$$\Bigl|\int_e(s_\pi-s_{\pi'})\Bigr|\le\frac{\mathcal D_e+z+z'}{2t}\le\varrho\quad\text{if }\eta L/a\le t\varrho .$$
* *Interpolations.* $I_\pi(0)=I_{\pi'}(0)=W(0)$. So on all of $[0,L]$: $|I_\pi-I_{\pi'}|\le H\varrho+2\sqrt{rE(\nu)}=:\sigma$.
* *Knots of one chain in a bin of the other.* If $k$ is a knot of $\pi'$ in a bin of $\pi$, at distances $\alpha,\beta$ from its ends, then $|W(k)-I_\pi(k)|\le\sigma$. By `inner_knot`, $(\alpha\beta)^2\le4zL+4\sigma^2=:\omega^2$. By `bump_close` the parabolic parts of the two curves differ by at most $\omega$.
* *Tube mass.* By `cell_tube`, summed over all cells, $|\Phi(\pi)-\Phi(\pi')|\le L\frac{\sigma+\omega}{a^2}$.

By (8.2) $\mathbb E[A^-_\eta-A^+_\eta]\le L\frac{\sigma+\omega}{a^2}+\frac La\bigl(\nu+HC_1t/\varrho\bigr)$. Choose $\nu$, then $r$ (so $H$), then $\varrho$, then $t$, then $\eta_0$. $\square$

No pins, no blocks, and no good windows are needed.

### 8.3 The count is close to a function of the mesh

**Lemma 12 (`window_near`) [P, with inputs from L].** Let $L,\vartheta>0$. There are $a,\eta,k$ such that for all sequences as in Proposition 12
$$\limsup_n\ \mathbb E\bigl|\varepsilon m_{I_n}-A^+_\eta(\hat g)\bigr|\le\vartheta,$$
where $\hat g_i$ are the centred counts in the $k$ equal cells of $I_n$, divided by their standard deviations.

*Proof.* Let $B$ be a partition of $I_n$ with the count $m_{I_n}$ and with an excess $\le n^{-4}$. It exists for every sample. Extend it to $[0,1]$ in any way. All bounds below hold for all such $B$ at once. Its cost in local units is at most $E_0(W)=\frac{(\Delta W)^2}L+CL^3+1$, which has bounded moments.

1. *Count and up-crossings.* Let $S$ be the number of up-crossings in $I_n$. Then $m\le S$ [L: `occupied_le_ups`, also for the bins in an interval]. $S-m$ is at most the number of contacts [L: Lemma 1 of [S]]. A contact gives a gain of at least $c_1n^{-3}$ [L: `contact_gain`], unless an observation follows within $\beta/(nh)$, or the bin height is above $4\sup f$. The slope condition of `contact_gain` holds for every piece in $I_n$ for large $n$, since $f'$ is uniformly continuous. The excess is below $c_1n^{-3}$, so no contact with a gain exists. High bins are at most $CE_0$. The others are not $\beta$-robust. So
$$S-S^{\rm weak}_\beta-CE_0\le m\le S .$$
2. *Up-crossings and tube.* For $a\le a_0(L,\vartheta)$ and $\beta\le\beta_0(L,\vartheta)$ there are $R_n\ge0$ with $\varepsilon\,\mathbb ER_n\le\vartheta$ and $|S-\varepsilon^{-1}\Phi_a(B)|+S^{\rm weak}_\beta\le R_n$, where $\Phi_a(B)$ is the tube mass in local units. This is Lemma 6 of [S] with one change. There the interval is fixed and has about $n^{1/3}w^{-8}$ cells. Here it has $Lw^{-8}$ cells of $w^8$ units. The proof bounds each cell [L: `cell_bounds`, `cell_tube`, `unit_tube`, `unit_robust`], and the sum is at most $Cw(L+\mathbb EE_0+1)\varepsilon^{-1}$ in the mean.
3. *From $B$ to a mesh chain.* Let $\lambda\ge4\delta$, $\delta=L/k$. Start at $x_n$. From a selected knot $s$ go to the first knot $\ge s+\lambda$. If the last step is shorter than $\lambda$, join it to the previous one. Round the selected knots down to the mesh. This is a mesh chain $\pi$. Let $\omega(\cdot)$ be the modulus of continuity of $W$ on $I_n$ in local units.
   * *Cost.* Joining does not increase the noise. The bias of a step of length $h$ rises by at most $C\lambda h^2$, since all inner knots lie within $\lambda$ of its start. Rounding changes the noise of a step by at most $\theta\cdot$noise$\,+\,C\omega(\delta)^2/(\theta\lambda)+C\frac\delta\lambda\cdot$noise. There are at most $L/\lambda$ steps. So
   $$\text{cost}(\pi)\le\text{cost}(B)+C_L\Bigl((\lambda+\theta+\tfrac\delta\lambda)(1+E_0)+\frac{\omega(\delta)^2}{\theta\lambda^2}\Bigr).$$
   The model cost of $\pi$ with the parabola $h^3/12$ differs from the true one by $C_L\eta_n\to0$. A mesh chain is a partition of $I_n$, so $\text{cost}(B)\le V_0+n^{-4}+C_L\eta_n$. Hence the excess $z$ of $\pi$ tends to zero in probability if $n\to\infty$, then $k\to\infty$, then $\lambda,\theta\to0$.
   * *Tube.* The curves of $B$ and $\pi$ (chord plus parabola) differ by at most $C_L(\omega(\lambda)+\omega(\delta)+\sqrt{\lambda E_0}+\lambda)$. On $[s,s+\lambda]$ both move by less than this from $W(s)$. After $s+\lambda$ both are a chord with the same parabola up to $C\lambda h$, with close values at the ends. So $|\Phi_a(B)-\Phi(\pi)|\le C_La^{-2}(\dots)$, which is small in the same order of limits. In Lean this is `step_tube` with one block. The existing `tilt_block` cannot be used as it is: its error at the two ends of the block is small only for long blocks, because there the block ends are not knots. Here they are.
4. *Tilt.* By (8.1) and Lemma 11, $\Phi(\pi)$ is within $(A^-_\eta-A^+_\eta)+z/\eta$ of $A^+_\eta$. Under the sample the vector $\hat g$ converges in law to $g$ [L: `cellVec_tendsto`, `charFun_row`, for fixed points $x_n=x$. The proof works for sequences]. $A^\pm_\eta$ are bounded and continuous in $g$. So $\limsup_n\mathbb E(A^-_\eta-A^+_\eta)(\hat g)\le\vartheta$.

*Order:* $a,\beta$, then $\eta$, then $\lambda,\theta$, then $k$ (with $\delta\le\delta_0$), then $n$. On events of small probability use that $\varepsilon m$ has bounded fourth moments (Lemma 6) and $0\le A\le L/a$. $\square$

### 8.4 Proof of Proposition 12

Let $X_n=\varepsilon m_{I_n}$. Its moments of order 4 are bounded by $C_L$, uniformly. By Hölder's inequality $\mathbb E|X_n-A|^2\le(\mathbb E|X_n-A|)^{2/3}(\mathbb E|X_n-A|^4)^{1/3}$. So for each $\vartheta$ there is one bounded continuous $A=A^+_\eta$ with $\limsup_n\|X_n-A(\hat g)\|_2\le\vartheta$. The mean and the variance of $A(\hat g)$ converge to those of $A(g)$, which are the same for all sequences and all $f$. So for any two sequences (also for different $f$, or $m^-$ and $m^+$)
$$\limsup|\mathbb EX_n-\mathbb EX'_{n'}|\le2\vartheta,\qquad\limsup|\mathrm{sd}X_n-\mathrm{sd}X'_{n'}|\le2\vartheta .$$
Let $\vartheta\to0$. The limits exist and are unique. This defines $a_L,v_L$. If $f'<0$ the model has the opposite parabola, and $g\mapsto-g$ gives the same law of $A$.

*Covariance.* $\varepsilon(\nu-\mathbb E\nu)$ is asymptotically $\sqrt\delta\sum g_i$. Add $c$ to all $g_i$: this adds a linear function to the path, changes the cost of every chain from $0$ to $L$ by the same amount, and leaves the tube mass unchanged. So $A(g)=A(g+c\mathbf 1)$. The reflection $g\mapsto g-\frac2k(\sum g_i)\mathbf 1$ is orthogonal and preserves the normal law, leaves $A$ unchanged and changes the sign of $\sum g_i$. So $\mathbb EA(g)\sum g_i=0$. $\square$

## 9. The normal limit for fixed $n$

**Windows.** Let $H(x)=\int_0^x(f'^2/f)^{1/3}$, $K=\lfloor H(1)n^{1/3}/L\rfloor$, and $z_a=H^{-1}\bigl(\frac aKH(1)\bigr)$. These are $K$ windows that fill $[0,1]$, and each has $L+o(1)$ units, uniformly. Let $\hat m_a=m_{z_az_{a+1}}$, $S=\sum_a\hat m_a$, $T=m-S$, $Y_a=\hat m_a-\mathbb E_{\rm Poi}\hat m_a$, $U_a=\nu_a-\mathbb E\nu_a$. By Proposition 12 and $\sum_aN_0(z_a)L\to n$ (Riemann sum)
$$\frac1n\sum_a\operatorname{Var}Y_a\to V_L:=\frac{v_L}L,\qquad\frac1n\sum_a\operatorname{Var}U_a=1,\qquad\frac1n\sum_a\operatorname{Cov}(Y_a,U_a)\to0,\tag{9.1}$$
and $\mathbb E|Y_a|^3+\mathbb E|U_a|^3\le C_Ln$.

**Lemma 14 (`window_clt`) [P].** For fixed $n$, $\frac1{\sqrt n}\sum_aY_a\Rightarrow N(0,V_L)$, and $\frac1n\mathbb E_n(\sum_aY_a)^2\to V_L$.

*Proof.* $N$ is an integer. So with $\Phi_n(t,u)=\mathbb E_{\rm Poi}\exp\frac{i}{\sqrt n}\bigl(t\sum Y_a+u\sum U_a\bigr)$
$$\mathbb E_n\,e^{it\sum Y_a/\sqrt n}=\frac{\mathbb E_{\rm Poi}\bigl[e^{it\sum Y_a/\sqrt n}\mathbf 1_{N=n}\bigr]}{\Pr(N=n)}=\frac{\int_{-\pi\sqrt n}^{\pi\sqrt n}\Phi_n(t,u)\,du}{\int_{-\pi\sqrt n}^{\pi\sqrt n}\Phi_n(0,u)\,du}.\tag{9.2}$$
*Pointwise.* $\Phi_n=\prod_a\phi_a$, by independence. $|\phi_a-1+\frac12\mathbb EZ_a^2|\le\frac16\mathbb E|Z_a|^3$ with $Z_a=(tY_a+uU_a)/\sqrt n$. There are $K\le C_Ln^{1/3}$ factors, $\mathbb EZ_a^2=O(n^{-1/3})$ and $\sum\mathbb E|Z_a|^3=O(n^{-1/6})$. So $\Phi_n(t,u)\to e^{-(V_Lt^2+u^2)/2}$ by (9.1).

*Domination.* Let $r=u/\sqrt n$, $|r|\le\pi$, and $\lambda_a=\mathbb E\nu_a\asymp n^{2/3}$.
If $|r|\le r_0n^{-1/3}$ then $\mathbb EZ_a^2\ge\frac12r^2\lambda_a-\frac{t^2}n\mathbb EY_a^2$ and $\mathbb E|Z_a|^3\le C_t n^{-1/2}+C|r|^3\lambda_a^{3/2}$. For small $r_0$ the last term is at most $\frac14r^2\lambda_a$. So $|\phi_a|\le1-\frac18r^2\lambda_a+C_tn^{-1/3}$ and $|\Phi_n(t,u)|\le C_te^{-u^2/8}$.
If $r_0n^{-1/3}\le|r|\le\pi$ then $|\phi_a|\le e^{-\lambda_a(1-\cos r)}+\frac{|t|}{\sqrt n}\mathbb E|Y_a|\le q_0+C_tn^{-1/6}\le q<1$. This part of the integral is at most $2\pi\sqrt n\,q^{K}\to0$.
By dominated convergence the numerator and the denominator of (9.2) converge to $\sqrt{2\pi}\,e^{-V_Lt^2/2}$ and $\sqrt{2\pi}$. The first claim follows by Lévy's theorem [Mathlib: `TendstoInDistribution.of_tendsto_charFun`].

*Second moments.* Let the parts of 6.3 end at window ends, and let $S^1,S^2,S^3$ be the sums of $Y_a$ in them. By Lemma 9(a) $\mathbb E_n(S^i)^4\le C\,\mathbb E_{\rm Poi}(S^i)^4\le C\bigl(\sum\mathbb EY_a^4+3(\sum\mathbb EY_a^2)^2\bigr)\le C_Ln^2$. So $(\sum Y_a)^2/n$ is uniformly integrable for fixed $n$, and the second moments converge. $\square$

**Proof of the theorem.** *The rest.* $T=\sum_{i\le3}T^i+D$, where $T^i$ is the defect of part $i$ and $D$ is from (6.1). By Proposition 8 and Lemma 9(a) $\mathbb E_n(T^i-\mathbb E_{\rm Poi}T^i)^2\le CKn^{2/3}\le\frac{C_f}Ln$. So there are constants $b_n$ with
$$\limsup_n\frac1n\mathbb E_n(T-b_n)^2\le\frac{C_f}L .\tag{9.3}$$
*Variance.* Let $\mathrm{sd}_n$ be the standard deviation for fixed $n$. By Lemma 14 and (9.3), for every $L$
$$\limsup_n\Bigl|\frac{\mathrm{sd}_n(m)}{\sqrt n}-\sqrt{V_L}\Bigr|\le\sqrt{C_f/L}.\tag{9.4}$$
The first term does not depend on $L$. So $V_L$ is Cauchy as $L\to\infty$. Let $v=\lim V_L$. It depends on $L\mapsto v_L$ only, so it is the same for all $f$ and for $m^\pm$. Let $L\to\infty$ in (9.4): $\operatorname{Var}_nm/n\to v$.
*Positivity.* The same argument in the Poisson model, without (9.2), gives $\operatorname{Var}_{\rm Poi}m/n\to v$. By Proposition 13 $v\ge c>0$. One density $f$ is enough here.
*Normal limit.* By Lemma 14, with the convergence of the second moments, $\frac1{\sqrt n}(S-\mathbb E_nS)\Rightarrow N(0,V_L)$. So
$$\limsup_n\Bigl|\mathbb E_ne^{it(m-\mathbb E_nm)/\sqrt n}-e^{-vt^2/2}\Bigr|\le|t|\sqrt{C_f/L}+\bigl|e^{-V_Lt^2/2}-e^{-vt^2/2}\bigr|\to0\quad(L\to\infty).\ \blacksquare$$

Only this last step needs $n\to\infty$ before $L\to\infty$. No growing windows are used.

## 10. Lemma table

Lines are guesses [G], from the sizes of comparable files (`Rigidity` with `TwoChains` and `GoodWindow` 820, `Marked` with `Closure` 670, `TwoBlocks*` 1200, `TubeProb` with `TubeSteps` 240). ∥ means: can be given to an agent now, with no other lemma of the table.

| | Statement | From | Lines | Risk | Needs | |
|---|---|---|---|---|---|---|
| 0a | Marked closure on $[a,b)$, any configuration size. `winLo_eq`, additivity at a common knot | `Marked`, `Closure` | 700 | low | | ∥ |
| 0b | `win_measurable` for the field of the interval | `Counts`, `AlmostSure/Measurable` | 350 | low | | ∥ |
| 1 | `forced_knot` | new, elementary | 900 | low to medium | | ∥ |
| 2 | `ballot_low`, `ballot_high` | new | 450 | low | | ∥ |
| 3a | Expected number (4.1) for the mixture | `Count/Mixture` | 150 | low | | ∥ |
| 3b | Probability of the shape | `TubeProb`, `ReturnTube` | 900 | **medium to high** | 2, 3a | |
| 4 | `S_j` gives a cut | `H1Counts/Force`, `chord_slope` | 450 | medium | 0a, 1 | |
| 5 | `run_prob`, also for two data sets | `Guards`, `Success`, `region_indep` | 550 | medium | 3b, 4, 7 | |
| 6 | Envelope with all moments, Poisson, any interval | `SharpCount/Envelope`, `Window` | 700 | medium | 0a | ∥ |
| 7 | Glue: product of blocks | `Count/Blocks`, `BlockChar` | 250 | low | | ∥ |
| 8 | `efron_stein` | Mathlib only | 250 | low | | ∥ |
| 8' | `defect_variance`, first moment, (6.1) | new | 700 | medium | 5, 6, 7, 8 | |
| 9 | `defect_transfer`, three parts, **M2** | `Count/Condition` | 300 | low | 8' | |
| 10 | `window_tv` | `Count/Atoms` | 250 | low | | ∥ |
| 13 | `variance_lower`, **M3** | new, with 6 | 1300 | medium | 5, 6, 8', 10 | |
| 11 | `rigid_window` | `ShiftCost`, `TwoChains`, `GoodWindow` | 350 | low | | ∥ |
| 12a | Per-window tube and weak crossings (step 2) | `SampleSum`, `SampleCell` | 500 | medium | | ∥ |
| 12b | Contacts in a window (step 1) | `ContactGain`, `Deficit*` | 400 | medium | | ∥ |
| 12c | Mesh chain with knots at both ends (step 3) | `InnerStep`, `PerturbedChain` | 900 | **medium to high** | | ∥ |
| 12d | Cell counts along sequences of windows | `BlockCounts`, `TwoBlocksPoint` | 350 | low | | ∥ |
| 12 | `window_near`, `window_limit` | | 700 | medium | 6, 10, 11, 12a to 12d | |
| 14 | `window_clt`: inversion (9.2), domination, fourth moments | `SharpRisk/Weak`, Mathlib | 700 | low to medium | (9.1) as hypothesis | ∥ |
| 15 | Assembly, **M4**, **M5**, cdf form | Mathlib | 500 | low | all | |

**Total: about 12 600 lines** [G], that is half of `SharpCount`. M1 is about 4 700 of these, M2 about 6 700, M3 about 8 200.

**Riskiest.** `window_near` as a whole (12a to 12d, 12). Every step has a Lean ancestor, but all ancestors speak about a fixed macroscopic interval or about long blocks. The part with the most new work is 12c. Second is 3b, where three limits ($\varepsilon$, $t_0$, tubes) meet.
If section 8 fails or is delayed, M1, M2 and M3 stand by themselves.

**Parallel start.** 0a, 1, 2, 8 and 11 are independent, need few files and test the new ideas. I would start with **1 and 2**: they decide if exact cuts are available. Next 0a, because its interface is used everywhere. 14 can be done at any time with (9.1) as a hypothesis.

## 11. Points for the referee, and variants

* *New here, not in the refereed notes:* the ballot lemma and its use with a changed slope (4.1, 4.2), Proposition 8 by the identity $T(w)=T(w')$, Lemma 9(b), the covariance bound (7.1) with the wave, Lemma 11, the Fourier inversion (9.2). These should be read first.
* *Lemma 6 and step 2 of 8.3* repackage Lean proofs. I read the statements and the notes, not every line of those proofs.
* *The theorem $c\,n\le\operatorname{Var}m\le Cn$ without section 8.* Use (7.1) for fixed $n$, as remarked at the end of section 7. Localization for fixed $n$ then needs Lemma 9 in step 1. [G: 500 more lines.] This gives M4 before M5.
* *Poisson version of the theorem.* It needs neither 9.2 nor 6.3. It is a cheap intermediate result, but harder to quote.
* *Larger classes.* For [H, Theorem 2], sections 4.1, 4.2, 7 (step 2), 8 and 9 do not change. New are bad runs in Proposition 8, long bins in Lemma 4, and unequal blocks in Lemma 5.
* *The class $\mathcal K$ of [variance-all.md](variance-all.md)* (finitely many inflection points; the note appeared after this design was made, and I read only its results and its set-up). It contains the sloped densities, so the theorem here is a special case. Its cuts use blocks where the slope is only known to lie in $[1,2A]$. Lemma 1 here assumes a slope close to 1. If $\mathcal K$ is the long-term goal, Lemma 1 should be stated for $\varphi'\in[1,\Lambda]$ from the start, with $C_1$ and the height of the shape depending on $\Lambda$. That note says this works for [V, Lemma 3]. I did not check it for the constants here. The case $f\in H^1$ in full is still open there.
* *Mathlib v4.37.1.* Present: the iid central limit theorem, `TendstoInDistribution` with Slutsky's lemma and Lévy's theorem, the law of total variance (`integral_condVar_add_variance_condExp`), Poisson measures. Absent (searched): Lindeberg or Lyapunov theorems for arrays, Efron–Stein, Poisson processes, dependency graphs. `IsBrownianReal` has definitions and basic lemmas only. None of the absent parts is needed.
* *Names.* `Good`, `phi`, `level`, `budget`, `share`, `Near`, `regionField`, `sampleLaw` have several meanings (section 3 of the [statement audit](../reviews/statement-audit.md)). The contract uses `AlmostSure.regionField` with its full name. `SharpCount` and `LineRisk` cannot be imported together.

## 12. The Lean contract

The code below elaborates with the only warnings that declarations use `sorry`. It imports `H1Counts`, `AlmostSure.Basic` and `Count.Condition`. `count_clt` is the final theorem. The local statements are proposals. `window_near`, `rigid_window` and `window_clt` are not yet in Lean form.

```lean
import H1Counts
import AlmostSure.Basic
import Count.Condition
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Covariance

/-! Contract for `oracle/notes/clt-lean.md`: the fluctuations of the number of bins.
All proofs are `sorry`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal Pointwise
noncomputable section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-! ## Class and final theorems -/

/-- A C¹ density on [0,1], positive and with a derivative without zeros. -/
structure Sloped (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  slope : ∀ x ∈ Icc (0:ℝ) 1, deriv f x ≠ 0
  mass : (∫ x in (0:ℝ)..1, f x) = 1

theorem Sloped.h1 {f : ℝ → ℝ} (h : Sloped f) : H1Density f :=
  h1_of_contDiff h.smooth (fun x hx => (h.pos x hx).le) h.mass

instance {f : ℝ → ℝ} [h : Fact (Sloped f)] : IsProbabilityMeasure (densLaw f) := h.out.h1.prob

/-- `count` is one of the two extreme counts. -/
def IsExtreme (count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop :=
  (count = fun f _ X => loCount f X) ∨ count = fun f _ X => hiCount f X

/-- **Milestone M2.** The variance is at most of order n. -/
theorem variance_upper {f : ℝ → ℝ} (h : Sloped f) {count} (hc : IsExtreme count) :
    ∃ C : ℝ, ∀ n : ℕ, Var[count f n; sampleLaw f n] ≤ C * n := sorry

/-- **Milestone M5.** One constant v > 0 for all these densities and for both counts. -/
theorem count_clt : ∃ v : ℝ≥0, 0 < v ∧ ∀ (f : ℝ → ℝ) [Fact (Sloped f)], ∀ count,
    IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n] / n) atTop (𝓝 v) ∧
      TendstoInDistribution
        (fun (n : ℕ) (X : Fin n → ℝ) => (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √n)
        atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 v) := sorry

/-- **Milestone M4**, a corollary of `count_clt`: the variance has exact order n. -/
theorem variance_order {f : ℝ → ℝ} (h : Sloped f) {count} (hc : IsExtreme count) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n := sorry

/-- The limit in elementary form. -/
theorem count_clt_cdf : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, Sloped f → ∀ count, IsExtreme count → ∀ x : ℝ,
    Tendsto (fun n : ℕ => (sampleLaw f n).real
      {X | count f n X ≤ (∫ Y, count f n Y ∂sampleLaw f n) + x * √n}) atTop
      (𝓝 ((gaussianReal 0 v).real (Iic x))) := sorry

/-! ## The problem on an interval, for a configuration of any size -/

/-- n times the loss on [a,b). The configuration w may have a size other than n. -/
def winCost (f : ℝ → ℝ) (n : ℕ) (w : Batch) (P : Bins) : ℝ := ∑ e ∈ P, binCost f n w e

/-- Limiting counts of the problem on [a,b). Both ends are knots. -/
def winCounts (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : Set ℕ :=
  {m | ∀ ε : ℝ, 0 < ε → ∃ P, PartOn a b P ∧
    (∀ Q, PartOn a b Q → winCost f n w P ≤ winCost f n w Q + ε) ∧ (occ w P).card = m}

def winLo (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := (sInf (winCounts f n a b w) : ℕ)
def winHi (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := (sSup (winCounts f n a b w) : ℕ)

theorem winLo_eq {f : ℝ → ℝ} (h : H1Density f) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    winLo f n 0 1 (draw n X) = loCount f X ∧ winHi f n 0 1 (draw n X) = hiCount f X := sorry

theorem win_measurable {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) {a b : ℝ} (hab : a < b) :
    Measurable[AlmostSure.regionField a b] (winLo f n a b) ∧
      Measurable[AlmostSure.regionField a b] (winHi f n a b) := sorry

/-- τ cuts every problem on an interval that contains [c,d]. -/
def Splits (f : ℝ → ℝ) (n : ℕ) (w : Batch) (c d τ : ℝ) : Prop :=
  τ ∈ Ioo c d ∧ ∀ a b, 0 ≤ a → a ≤ c → d ≤ b → b ≤ 1 →
    winCounts f n a b w = winCounts f n a τ w + winCounts f n τ b w

/-! ## The forced knot (real chains, no probability) -/

/-- Squared deviation of φ from its mean. -/
def bias (φ : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ x in l..r, (φ x - (∫ y in l..r, φ y) / (r - l)) ^ 2

/-- Knots t 0 < … < t k with heights y i. -/
def chainCost (φ : ℝ → ℝ) (k : ℕ) (t y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, ((y (i+1) - y i)^2 / (t (i+1) - t i) + bias φ (t i) (t (i+1)))

/-- L and U are the left and right values of the path. -/
structure IsChain (L U : ℝ → ℝ) (k : ℕ) (t y : ℕ → ℝ) : Prop where
  mono : ∀ i < k, t i < t (i+1)
  mem : ∀ i ≤ k, y i = L (t i) ∨ y i = U (t i)

/-- The shape at 0, with slope 1/4 and height 1. -/
structure Shape (L U : ℝ → ℝ) (C₁ R ρ γ : ℝ) : Prop where
  zero : L 0 = 0
  jump : 0 < U 0
  near : ∀ t, 0 < |t| → |t| < 1 → ∀ z ∈ ({L t, U t} : Set ℝ), min (C₁ * |t|) 1 ≤ z ∧ z ≤ 2
  ring : ∀ t, 1 ≤ |t| → |t| ≤ 1 + ρ → ∀ z ∈ ({L t, U t} : Set ℝ), -(1+ρ)/4 - γ ≤ z ∧ z ≤ 2
  far : ∀ t, 1 + ρ ≤ |t| → |t| ≤ R → ∀ z ∈ ({L t, U t} : Set ℝ), |z + |t|/4| ≤ γ

/-- **Lemma 1.** A cheapest chain across the shape uses the point (0,0). -/
theorem forced_knot {R : ℝ} (hR : 2 ≤ R) : ∃ ρ γ η : ℝ, 0 < ρ ∧ 0 < γ ∧ 0 < η ∧
    ∀ (L U φ : ℝ → ℝ), Shape L U 100 R ρ γ → Continuous φ → (∀ t, |t| ≤ R → |φ t - t| ≤ η) →
    ∀ (k : ℕ) (t y : ℕ → ℝ), IsChain L U k t y → -R ≤ t 0 → t 0 ≤ -2 → 2 ≤ t k → t k ≤ R →
      (∀ k' t' y', IsChain L U k' t' y' → t' 0 = t 0 → y' 0 = y 0 → t' k' = t k → y' k' = y k →
        chainCost φ k t y ≤ chainCost φ k' t' y') →
      ∃ i ≤ k, t i = 0 ∧ y i = 0 := sorry

/-! ## The ballot lemmas -/

/-- k uniform points on [0,1). -/
abbrev points (k : ℕ) : Measure (Fin k → ℝ) := Measure.pi fun _ => volume.restrict (Ico (0:ℝ) 1)

/-- All arcs [u,v) have a count error of at most r, for the rate κ. -/
def Calm (k : ℕ) (κ r : ℝ) (x : Fin k → ℝ) : Prop :=
  ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → |(Nat.card {i // x i ∈ Ico u v} : ℝ) - κ*(v-u)| ≤ r

/-- **Lemma 2, left side.** -/
theorem ballot_low (k : ℕ) {κ r : ℝ} (hκ : 0 < κ) :
    (1 - k/κ) * (points k).real {x | Calm k κ r x} ≤ (points k).real
      {x | Calm k κ (3*r) x ∧ ∀ u ∈ Icc (0:ℝ) 1, (Nat.card {i // x i < u} : ℝ) ≤ κ*u} := sorry

/-- **Lemma 2, right side.** One further point is at 0. -/
theorem ballot_high (k : ℕ) {κ r : ℝ} (hκ : 0 < κ) :
    (1 - κ/(k+1)) * (points (k+1)).real {x | Calm (k+1) κ r x} ≤ (points k).real
      {x | Calm k κ (3*r+1) x ∧ ∀ u ∈ Icc (0:ℝ) 1, κ*u ≤ 1 + (Nat.card {i // x i ≤ u} : ℝ)} :=
  sorry

/-! ## Localization, Poisson model -/

/-- Local unit of length and number of observations in it. -/
def unit (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := (f x / (n * deriv f x ^ 2)) ^ (1/3 : ℝ)
def mass (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := n * f x * unit f n x

/-- **Lemma 5.** Runs of k blocks of length b n^{-1/3} without a cut. -/
theorem run_prob {f : ℝ → ℝ} (h : Sloped f) : ∃ b C c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (u : ℝ) (k : ℕ), 0 ≤ u → u + k*(b*(n:ℝ)^(-(1/3):ℝ)) ≤ 1 →
      ∃ E : Set Batch, MeasurableSet E ∧
        (poissonSample (densLaw f) n).real Eᶜ ≤ C * Real.exp (-(c*√k)) ∧
        ∀ w ∈ E, ∃ j < k, ∃ τ, Splits f n w (u + j*(b*(n:ℝ)^(-(1/3):ℝ)))
          (u + (j+1)*(b*(n:ℝ)^(-(1/3):ℝ))) τ := sorry

/-! ## Efron and Stein for blocks, and the way to a fixed sample size -/

/-- **Lemma 7.** -/
theorem efron_stein {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {T : (∀ i, Ω i) → ℝ} (hT : MemLp T 2 (Measure.pi μ)) :
    Var[T; Measure.pi μ] ≤ ∑ i, (1/2) * ∫ p, (T p.1 - T (Function.update p.1 i (p.2 i)))^2
      ∂((Measure.pi μ).prod (Measure.pi μ)) := sorry

/-- **Lemma 9(b).** A global defect with a good fourth moment. -/
theorem defect_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ∀ D : Batch → ℝ, Measurable D → Integrable (fun w => D w ^ 4) (poissonSample μ n) →
      (∫ X, D (draw n X) ^ 2 ∂iidLaw μ n)^2 ≤
        C * √n * ∫ w, D w ^ 4 ∂poissonSample μ n := sorry

/-! ## The window -/

/-- **Proposition 12.** Limits for windows of L units, with constants that depend on L only. -/
theorem window_limit : ∃ a v : ℝ → ℝ, ∀ L : ℝ, 0 < L → ∀ f, Sloped f → ∀ x y : ℕ → ℝ,
    (∀ n, 0 ≤ x n ∧ x n < y n ∧ y n ≤ 1) →
    Tendsto (fun n => (y n - x n) / unit f n (x n)) atTop (𝓝 L) →
    ∀ win, (win = winLo ∨ win = winHi) →
      let P (n : ℕ) := poissonSample (densLaw f) n
      let M (n : ℕ) := mass f n (x n)
      Tendsto (fun n => (∫ w, win f n (x n) (y n) w ∂P n) / √(M n)) atTop (𝓝 (a L)) ∧
      Tendsto (fun n => Var[win f n (x n) (y n); P n] / M n) atTop (𝓝 (v L)) ∧
      Tendsto (fun n => cov[win f n (x n) (y n), fun w => (cnt w (x n) (y n) : ℝ); P n] / M n)
        atTop (𝓝 0) := sorry

/-! ## Bounds for the variance of the difference -/

/-- **Proposition 8.** The count minus the sum over K windows has variance at most C K n^{2/3},
whatever the lengths of the windows are, if these are at least b n^{-1/3}. -/
theorem defect_variance {f : ℝ → ℝ} (h : Sloped f) : ∃ b C : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (z : ℕ → ℝ), 0 ≤ z 0 → z K ≤ 1 →
      (∀ a < K, b*(n:ℝ)^(-(1/3):ℝ) ≤ z (a+1) - z a) → ∀ win, (win = winLo ∨ win = winHi) →
      Var[fun w => win f n (z 0) (z K) w - ∑ a ∈ Finset.range K, win f n (z a) (z (a+1)) w;
        poissonSample (densLaw f) n] ≤ C * K * (n:ℝ)^(2/3:ℝ) := sorry

/-- **Proposition 13.** The constant is positive: a lower bound in the Poisson model. -/
theorem variance_lower {f : ℝ → ℝ} (h : Sloped f) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ win, (win = winLo ∨ win = winHi) →
      c * n ≤ Var[win f n 0 1; poissonSample (densLaw f) n] := sorry

end OracleCount.CLT
```
