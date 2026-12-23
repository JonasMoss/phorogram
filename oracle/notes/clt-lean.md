# The variance and the normal limit of the bin count in Lean: design

**Status.** Second version, after the [referee report](../reviews/clt-lean-referee.md). The main target has changed to `count_normal`, by the cheaper route of section 7 of that report. I was its second reader: the route holds, and one step gets shorter (section 8). The class of densities is wider than before, at little cost. All repairs R1 to R9 are included. The limit of $\operatorname{Var}m/n$ and its universal value are now a later part (section 10). Formalized so far: the forced knot, the ballot lemmas, `efron_stein`, the glue lemma, `expected_points`, `defect_transfer`, `window_tv`. The [contract](#12-the-lean-contract) elaborates with `sorry`.
Sources: [variance-clt.md](variance-clt.md) = [D], [variance-general.md](variance-general.md) = [V], [variance-h1.md](variance-h1.md) = [H], [variance-all.md](variance-all.md) = [A], [sharp-count-lean.md](sharp-count-lean.md) = [S], [referee report](../reviews/clt-lean-referee.md) = [Ref].

Marks: **[P]** proved here in full. **[L]** already in Lean, with name. **[Q]** quoted from a note or from standard theory. **[G]** guess.

## 1. The theorem

**Class.** A density $f$ on $[0,1]$ is *sloped* if $f>0$ on $[0,1]$ and there is $\Lambda$ such that $f$ or $-f$ satisfies
$$\frac{y-x}\Lambda\le f(y)-f(x)\le\Lambda(y-x)\qquad(0\le x\le y\le1).$$
No derivative is needed. The $C^1$ densities with $f>0$ and $f'\ne0$ on $[0,1]$ are in the class, by compactness.

> **Theorem (`count_normal`).** Let $f$ be sloped, and let $m$ be the least or the greatest optimal count for $n$ independent observations. There are $c,C>0$ with $cn\le\operatorname{Var}m\le Cn$ for large $n$, and
> $$\frac{m-\mathbb Em}{\operatorname{sd}(m)}\Rightarrow N(0,1).$$

Here $m=$ `loCount f X` or `hiCount f X`. Both functions are measurable and lie in $[0,n]$ [L: `H1Density.counts_measurable`, `counts_range`].

**Later part (`count_clt`).** For $f\in C^1$ also $\operatorname{Var}m/n\to v$, with one number $v>0$ for all these $f$ and for both counts.

**Why this class.** The first version took $f\in C^1$ with $f'\ne0$, because $f$ had to look linear in every window. The new target has no window limit. So this is not needed any more. What the proof uses is

* the forced knot, which is proved for slopes in $[1,\Lambda]$ and for both signs,
* $|F-\text{chord}|\ge\frac1{2\Lambda}(t-l)(r-t)$ on every bin (Lemma 4),
* a bias of at most $\frac{\Lambda^2}{12}nh^3$ for a bin of length $h$, and $0<\inf f\le\sup f<\infty$,
* a rate of the points that is constant up to $O(n^{-1/3})$ in a block. This holds since $f$ is Lipschitz.

One can write the class also as: $f$ absolutely continuous, $f\ge a>0$, $\frac1\Lambda\le|f'|\le\Lambda$ almost everywhere, **and $f'$ of one sign**. Without one sign the statement is another one. If $f'$ jumps between $\pm1$ on small sets, $f$ is nearly constant in a window, the optimal bins there are long, and the forced knot is not available. Finitely many turning points are possible, but need the bad runs of [A]. This is not in the target.

**Milestones.**

| | Result | Needs |
|---|---|---|
| M1 | *A cut in every run of blocks*, for one and for two data sets (Poisson model) | sections 3, 4, 5 |
| M2 | $\operatorname{Var}m\le Cn$ for fixed $n$. The trivial bound from $\mathbb Em^2$ is $n^{4/3}$ | M1, section 6 |
| M3 | $\operatorname{Var}(m-\beta N)\ge cn$ for all real $\beta$, in the Poisson model | M1, section 7 |
| **M4** | **`count_normal`** | M1 to M3, section 8 |
| M5 | The limit of $\operatorname{Var}m/n$ and the universal $v$ | M4, section 10 |

M2 is the first public milestone. It is short to state and new in Lean.

## 2. The route in short

1. **Poisson sample size, but no process.** `poissonSample μ r` is a mixture of iid samples. Independence of disjoint regions is in Lean. No Poisson process on the line, no Brownian motion, no Stein's method.
2. **An exact cut.** Approximate localization has errors that do not sum to $o(\sqrt n)$ over $n^{1/3}$ blocks. So all optimal partitions must share a knot exactly. This is the forced knot ([section 3](#3-the-forced-knot)).
3. **The probability of the shape by a ballot lemma** and tubes ([section 4](#4-the-probability-of-a-cut)). Given the number of points, a change of the slope of the cone is only a change of one number in the ballot lemma. No change of measure is needed.
4. **Efron–Stein for blocks** gives M2 and the bound for $T=m-\sum_a\hat m_a$ ([section 6](#6-upper-bounds)).
5. **Cheap ways to fixed $n$.** Local quantities cost a constant factor [L: `iid_transfer`], or a small error [L: `window_tv`]. Global defects with small fourth moment cost a factor $n^{1/4}$, which is harmless [L: `defect_transfer`].
6. **A lower bound by covariances** ([section 7](#7-lower-bound)). Change the density in one window by a wave. The mean count drops, the mean sample size does not change, and the likelihood ratio has bounded second moment. This also bounds the variance of $m-\beta N$ below for every $\beta$.
7. **The normal limit for fixed $n$ by Fourier inversion** in the sample size ([section 8](#8-the-normal-limit-for-fixed-n)). The variance for fixed $n$ is the Poisson variance minus the part explained by $N$. By 6 this difference is at least $cn$. No limit of the variance in a window is needed.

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

*Global units.* Length $n^{-1/3}$, height $n^{1/3}$. Then cost and count are of order one per unit up to the factors $1$ and $n^{1/3}$. All constants depend on $f$ only through $\Lambda$, $\inf f$, $\sup f$.

*Local units* at a point $x$, for the forced knot only:
$$\ell(x)=\Bigl(\frac{\Lambda^2f(x)}n\Bigr)^{1/3},\qquad N_0=nf(x)\ell(x),\qquad\varepsilon=N_0^{-1/2}\asymp n^{-1/3}.\tag{2.2}$$
With length $\ell$, height $\sqrt{N_0}$ and cost $f(x)$, a bin of length $h$ costs $\frac{(\Delta W)^2}h+\int(\varphi-\bar\varphi)^2$, where $\varphi(t)=\frac{\Lambda}{\ell}f(x+\ell t)$ has slopes in $[1,\Lambda^2]$, or $-\varphi$ has. This is exact. There is no error term. (The unit of cost is $f(x)$, not $nf(x)$, since `binCost` is $n$ times the loss: $n\Lambda^{-2}\ell^3=f=N_0/(n\ell)$.)

*The problem on $[a,b)$*: partitions of $[a,b)$, so $a,b$ are knots. `winCounts f n a b w` is the set of its limiting counts, $m^-_{ab},m^+_{ab}$ are its extremes. $m_{ab}$ is one of the two. For $a<b$ this set is not empty and lies in $\{0,\dots,|w|\}$, so `sInf` and `sSup` take no junk value.

*Marked partitions.* A knot at an observation may use the left or the right count. Limiting counts are the counts of exact minimizers among marked partitions (Lemma 0 in the table).

*Cut.* $\tau$ is a **cut** in $[c,d]$ if $\tau\in(c,d)$ and for all $0\le a\le c$, $d\le b\le1$ the set of counts of $[a,b)$ is the sum set of those of $[a,\tau)$ and $[\tau,b)$ (`Splits`). Then $m^\pm_{ab}=m^\pm_{a\tau}+m^\pm_{\tau b}$, since $\min(A+B)=\min A+\min B$ and the same for $\max$. If every marked minimizer on every such $[a,b)$ has the knot $\tau$ with its left count, $\tau$ is a cut, since the cost is additive over bins. [P]

$C,c$ depend on $f$ only, unless indexed.

## 3. The forced knot

**Shape.** Let $L(t),U(t)$ be the left and right values of the path, measured from $(\tau,W(\tau-))$. Let $\Lambda'\ge1$ bound the slopes of $\varphi$ (here $\Lambda'=\Lambda^2$), and
$$C_1=61\Lambda'^2,\qquad M=5\Lambda'^2,\qquad s=\tfrac14 .$$
For both values $z\in\{L(t),U(t)\}$

* (o) $L(0)=0<U(0)$,
* (a) $\min(C_1|t|,M)\le z$ for $0<|t|<1$,
* (b) $-s(1+\rho)-\gamma\le z$ for $1\le|t|\le1+\rho$,
* (c) $|z+s|t||\le\gamma$ for $1+\rho\le|t|\le R$.

**Lemma 1 [L: `forced_knot`, `forced_knot_anti`].** Let $\rho\ge0$, $\gamma>0$, $\rho+\gamma\le\frac1{11000\Lambda'^2}$, and let $\varphi$ or $-\varphi$ have slopes in $[1,\Lambda']$ on $[-R,R]$. If the path has the shape, then every cheapest chain from a knot in $[-R,-2]$ to one in $[2,R]$ contains $T=(0,0)$.

The proof is Lemma F of [A], section 3. No constant depends on $R$. The shape has no upper bound for the path. Lemma 4 needs one, so it is part of the event $S_j$ below.

## 4. The probability of a cut

### 4.1 The ballot lemma

**Lemma 2 [L].** Let $x_1,\dots,x_k$ be independent and uniform on $[0,1)$, $\kappa>0$, and $N(u)=\#\{i:x_i<u\}$. Let $A_k(r)$ be the event that $|\#\{i:x_i\in[u,u')\}-\kappa(u'-u)|\le r$ for all $0\le u\le u'\le1$.

1. (`ballot_low`) $\Pr\bigl(A_k(3r),\ N(u)\le\kappa u\ \forall u\in[0,1]\bigr)\ge\bigl(1-\frac k\kappa\bigr)\Pr(A_k(r))$.
2. (`ballot_high`) $\Pr\bigl(A_k(3r+1),\ 1+N(u+)\ge\kappa u\ \forall u\in[0,1]\bigr)\ge\bigl(1-\frac\kappa{k+1}\bigr)\Pr(A_{k+1}(r))$.

*Proof.* Identify $[0,1)$ with the circle. An arc is a union of at most two intervals. So on $A_k(r)$ all arcs have error at most $2r$.

(1) Let $k<\kappa$. Extend $D(t)=\kappa t-N(t)$ to $\mathbb R$ by $D(t+1)=D(t)+\kappa-k$. Call $t$ good if $D(t')\ge D(t)$ for all $t'\ge t$. The function $g(t)=\inf_{t'\ge t}D(t')$ is nondecreasing with $g(t+1)=g(t)+\kappa-k$. It increases only on the good set, and there with slope at most $\kappa$. So the good set has measure at least $\frac{\kappa-k}\kappa$ in $[0,1)$, *for every configuration*. If $\theta$ is good, the configuration rotated by $-\theta$ satisfies $N(u)\le\kappa u$. The law is invariant under rotations. Average over $\theta$ on the event $A_k(r)$.

(2) Take $k+1$ points, $k+1>\kappa$. Let $h(t)=N(t+)-\kappa t$, extended by $h(t+1)=h(t)+k+1-\kappa$. Call $x_i$ good if $h(t')\ge h(x_i-)$ for all $t'\ge x_i$. Now $g(t)=\inf_{t'\ge t}h(t')$ increases by $k+1-\kappa$ over one period. Between two points $h$ falls, so $g$ is constant there. At a point $g$ jumps only if the point is good, and by at most $h(x_i)-h(x_i-)=1$. So at least $k+1-\kappa$ points are good, *for every configuration*. By symmetry $x_1$ is good on $A_{k+1}(r)$ with probability at least $\frac{k+1-\kappa}{k+1}\Pr(A_{k+1}(r))$. The other $k$ points, measured from $x_1$ on the circle, are independent and uniform. If $x_1$ is good, they satisfy $1+N(u+)\ge\kappa u$. $\square$

*Check.* Without the events $A$, $2\cdot10^5$ samples each: (1) holds with equality (0.2396 against 0.2395 for $k=20$, $\kappa=26.3$). (2) holds with room (0.554 against 0.300 for $k=20$, $\kappa=14.7$).

### 4.2 The shape

Work at one block in the Poisson model, in local units at its left end. The points have the rate $\lambda(t)\varepsilon^{-2}$, and $\lambda=1+O(n^{-1/3})$ on the block. $C_1,M$ are those of section 3, and $\rho=\gamma=\frac1{22000\Lambda'^2}$.

**The event at a point.** For a position $x$ and a configuration $w$ let $\mathcal E(x;w)$ be the event that $w$ with one more point at $x$ has the shape at $x$, and that

* (d) $W\le M+2$ for $|t|\le1+\rho$,
* (e) $|W-W(x+ R)|\le1$ from $x+R$ to the right end of the block, and the same on the left with $x-R$.

*(e) belongs to the event, for a reason* (R2 of [Ref]): the position $\tau$ is chosen by the data, so a tube on the rest of the block cannot be added afterwards.

**Lemma 3 (`shape_prob`) [P].** Let $R$ be given. There are $p_1>0$, $n_0$ such that for $n\ge n_0$ and every interval $J$ of length $\frac14$ in a block, at distance at least $R+1$ from its ends, there is with probability at least $p_1$ an observation $x\in J$ with $\mathcal E(x;w\setminus x)$.

*Proof.* *At most one.* If $\tau<\tau'$ in $J$ both have the shape, (a) at $\tau$ gives $W(\tau'-)>W(\tau-)$, and (a) at $\tau'$ gives the reverse. So the probability equals the expected number, which is
$$n\int_J\Pr(\mathcal E(x;w))\,F(dx)\qquad\text{[L: \texttt{prob\_unique\_point}]}.\tag{4.1}$$
For fixed $x$ the event is an intersection of one on the right and one on the left of $x$. They depend on disjoint regions. So it is enough that each has probability at least $c\,\varepsilon$: then the expected number is at least $\frac14\cdot\frac12\varepsilon^{-2}\cdot c^2\varepsilon^2$.

*Right side, near part $[0,t_0]$.* Let $t_0\le\frac1{64C_1^2}$ be fixed. Let $q=\varepsilon^{-2}\int_0^{t_0}\lambda$ and $u(t)=\varepsilon^{-2}\int_0^t\lambda/q$. Given that there are $k$ points in $(0,t_0]$, their images under $u$ are independent and uniform (*the bridge*, below). The path from $\tau$ is $W(t)=\varepsilon(1+N(u)-qu)$. Put $\kappa=q(1+2C_1\varepsilon)$. If $1+N(u+)\ge\kappa u$ for all $u$, then
$$W(t)\ge2C_1\varepsilon^2qu\ge C_1t .$$
**So the cone condition is the ballot event with another $\kappa$.** The bound passes to the left values of the path, since $\kappa u$ is continuous. Let $k$ satisfy $\sqrt q\le k-\kappa\le2\sqrt q$. Here $\kappa-q=2C_1\varepsilon q\le2C_1\sqrt{2t_0}\sqrt q\le\sqrt q$. So the range has length $\sqrt q$ and lies in $q+[\sqrt q,3\sqrt q]$. A Poisson variable of mean $q$ is in it with probability at least $c_1$, absolute. By Lemma 2(2) with $r=\frac1{8\varepsilon}$
$$\Pr(\text{near part, all increments}\le1)\ \ge\ \sum_{k\text{ in range}}p_q(k)\frac{\sqrt q}{2q}\Pr(A_{k+1}(r))\ \ge\ \frac1{2\sqrt q}\Bigl(c_1-C\Pr(A^c)\Bigr).$$
Up to a factor for the added point, $\Pr(A^c)$ is the probability that the Poisson path moves by more than $\frac18-C\sqrt{t_0}$ on $[0,t_0]$. By the fourth moment maximal bound it is at most $Ct_0^2$. Choose $t_0$ so that this is below $c_1/2$. As $q\le2t_0\varepsilon^{-2}$, the result is at least $c\,\varepsilon$. At the end $\frac12\sqrt{t_0}\le W(t_0)\le5\sqrt{t_0}$.

*Right side, far part.* On $[t_0,R]$ follow a piecewise linear path: from $W(t_0)$ to $M+\frac12$ on $[t_0,2t_0]$, constant to $1$, linear to $-s(1+\rho)$ on $[1,1+\rho]$, then slope $-s$ to $R$. Then a constant path to the end of the block, with a tube of width 1. On $[t_0,R]$ use tubes of width $\delta_1=\frac1{16}\min(\sqrt{t_0},\gamma)$ divided by the number of pieces. This gives (a) to (e), as $\sqrt{t_0}\ge8C_1t_0$. The first increment $M+\frac12-W(t_0)$ depends on the near part. This is the case of Lemma 3a. All other increments are fixed, and their tubes have probability bounded below [L: `linear_tube`].

*Left side.* Backwards in time the path falls by $\varepsilon$ at a point and rises in between. With $\kappa=q(1-2C_1\varepsilon)$ the event $N(u)\le\kappa u$ gives $W\ge C_1|t|$. Use Lemma 2(1) and the range $\sqrt q\le\kappa-k\le2\sqrt q$. The rest is the same. $\square$

**Lemma 3a (`zone_follow`, in place of `return_tube`) [P].** Let $d,\delta,M'>0$. There are $q_0>0$ and $n_0$ such that for $n\ge n_0$ the following holds. Let $Z$ be a zone of $d$ units, let $E$ be an event of the data in a region disjoint from $Z$, and let $Y$ be a function of these data with $|Y|\le M'$ on $E$. Then there is an event $F\subset E$ with $\Pr(F)\ge q_0\Pr(E)$, on which the path in $Z$ stays within $\delta$ of the line with increment $Y$.
*Proof.* Take a finite $\frac\delta2$-net $\mathcal C$ of $[-M',M']$. Some $y\in\mathcal C$ is the nearest net point to $Y$ on an event $E_y\subset E$ with $\Pr(E_y)\ge\Pr(E)/|\mathcal C|$. Take $F=E_y\cap\{$tube of width $\frac\delta2$ around the line with increment $y\}$. The two events are independent. $\square$

The existing `return_tube` does not fit (R4 of [Ref]): its constant depends on a lower bound of $\Pr(E)$ in an unknown way, and here $\Pr(E)\asymp\varepsilon\to0$. The proof is the same.

**The bridge (`points_law`) [P].** Let $[x,y)$ have mass $\mu$ and let $u=\frac{F(\cdot)-F(x)}\mu$. For an event about the counts in $[x,y)$
$$\Pr\nolimits_{\rm Poi}(\,\cdot\,)=\sum_kp_{n\mu}(k)\Pr\bigl(\text{the event for the configuration }u^{-1}(x_1),\dots,u^{-1}(x_k)\bigr),\qquad x_i\text{ uniform on }[0,1).$$
*Proof.* On both sides the counts of disjoint sets are independent Poisson variables with the same means. This is the comparison in `glue_law`. The right side is `poissonSample` of the uniform law, which is a mixture by definition. $\square$

**The event is measurable [P].** All conditions are closed conditions with continuous bounds. The right value of the path at $t$ is a limit of left values at rational $t'\downarrow t$, and the left value is a limit of left values at rational $t'\uparrow t$. So it is enough to ask them for the left values at rational $t$ in open ranges. For each rational $t$ the map $(x,w)\mapsto\#(w\cap[x,x+\ell t))$ is measurable. So $\{(x,w):\mathcal E(x;w)\}$ is measurable, as (4.1) needs. For the sample, "some observation in $J$ has $\mathcal E$" is then a Borel event [L: `measurable_points_sum`], and it depends on the counts in the block only. That it belongs to the field of these counts follows from a general lemma.

**Lemma 3b (`field_of_counts`) [P].** Let $\Phi$ be a Borel function of the configuration that has the same value for any two configurations with the same counts in $[a,b)$. Then $\Phi$ is measurable for the field of the counts in $[a,b)$.
*Proof.* Let $\sigma(w)$ be the sorted list of the points of $w$ in $[a,b)$. The $j$-th entry is at most $t$ if and only if $[a,t]\cap[a,b)$ has at least $j$ points. So $\sigma$ is measurable for the field. And $\Phi=\Phi\circ\sigma$. $\square$

### 4.3 From the shape to a cut

Blocks have lengths in $[b,2b)$ global units. $b$ is so large that every block has at least $4R+8$ local units.

**The events.** $G_j$: block $j$ has an observation $\tau_j$ in an interval $J$ of length $\frac14$ at the middle of the block, with the event $\mathcal E$. $G_j$ and $\tau_j$ use the data of block $j$ only. *Guard*: all increments of $W$ outward from the two ends of the block are at most $B_1+s'$ at distance $s'$, up to $0$ and $1$, in global units (`Guard`). The guard uses the data outside the block only. On $G_j$, by (a) to (e), $|W|\le B_0+1$ in the whole block, measured from $W(\tau_j-)$ in local units, with $B_0:=M+2+\frac R4$.

**Lemma 4 (`block_cut`) [P].** Let $B_1$ be given. For suitable $R$, depending on $B_1$ and $f$, and for $n\ge n_0$, on $G_j\cap{}$Guard the observation $\tau_j$ is a cut in block $j$.

*Proof.* Let $[a,b)$ contain the block, and take a marked minimizer on $[a,b)$. By Lemma 1 it suffices to find a knot in $[2,R]$ and one in $[-R,-2]$, measured from $\tau_j$ in local units. Let a bin $[l,r]$ contain $[2,R]$. Test the midpoint $p$ of $[2,R]$, at distances $A_1,A_2\ge\frac{R-2}2$ from the ends of the bin. In local units the guard is $|{\rm increment}|\le C(B_1+s')$. So the heights at $l$ and $r$ are at most $B_0+1+C(B_1+A_1)$ and $B_0+1+C(B_1+A_2)$. The chord at $p$ gives weight $\frac{A_2}{A_1+A_2}$ to $l$. So height minus chord is at most
$$|d|\le2(B_0+1)+CB_1+2C\min(A_1,A_2).$$
By (2.1) the split changes the noise by $+\frac{h\,d^2}{A_1A_2}$ and the bias by $-\frac{h\Delta^2}{A_1A_2}$, $h=A_1+A_2$, where $\Delta$ is the deviation of $F$ from its chord. So it gains if $|d|<|\Delta|$. The mean of $\varphi$ on $[p,r]$ exceeds the one on $[l,p]$ by at least $\frac{A_1+A_2}2$. Hence $|\Delta|\ge\frac12A_1A_2$. As $B_0+1=M+3+\frac R4\le\min(A_1,A_2)+M+4$ and $\max(A_1,A_2)\ge\frac{R-2}2$, there is a gain for $R\ge C(M+B_1+1)$. $\square$

*Order of constants:* $M,C_1$ (from $\Lambda$), $B_1$, then $R$ and $b$, then $t_0$, $p_1$, $n_0$. $B_1$, $M$, $\rho$, $\gamma$ do not depend on $R$. No circle.

*No bound on long bins is needed.* This is where the class helps: Lemma 5 of [V] and Lemma 2 of [H] are not used. The bound for $|\Delta|$ holds on every bin, long or short. It is not `chord_slope`, which asks for a nearly constant slope on the whole bin. It is new and short.

## 5. Runs without a cut

**Lemma 5 (`run_prob`) [P].** Poisson model, $n\ge n_0$, and a row of $k$ consecutive blocks. Let $w'$ be another configuration with the same data in the row. Outside the row its data have a law whose mean path $n(F'-F)$ differs from zero by at most $D$ in units of $n^{1/3}$, and $F'\le2F$ as measures. Then
$$\Pr\bigl(\text{for no }j<k:\ G_j\text{ and both guards, for }w\text{ and for }w'\bigr)\le C_De^{-c_D\sqrt k}.$$

If block $j$ is good in this sense, $\tau_j$ is one cut for $w$ **and** for $w'$, because $\tau_j$ depends on block $j$ only. With $w'=w$ this is the statement for one configuration. With $w'$ equal to $w$ up to new data in one block, or in a whole window with the density $f(1+h_a)$, it is what sections 6 and 7 use. No relation between $w$ and $w'$ outside the row is needed.

*Proof.* For one unit of length, $\Pr(\sup|W|>x)\le Ce^{-cx}$ for $x\le c\,n^{1/3}$ [the proof is in `guard_radius`, which is private, and has to be stated again with the tail. `zone_guard` has no tail]. So for one configuration the guard of a given block is violated at a distance of more than $q$ blocks with probability at most $Ce^{-cq}$, also under the second law if $q\ge C(1+D)$. It is violated somewhere with probability at most $\frac18$ if $B_1$ is large.
Let $q=\lfloor\sqrt k\rfloor$. For $k\le C_D$ there is nothing to prove. Take $\lfloor c\sqrt k\rfloor$ blocks of the row whose $q$-neighbourhoods are disjoint and lie in the row. Let $G_j^q$ be $G_j$ with the guards up to $q$ blocks away only. Guards and $G_j$ use disjoint regions, so $\Pr(G_j^q)\ge\frac34p_1$. The events $G_j^q$ are independent [L: `field_iIndep`], and they are the same for $w$ and $w'$. All fail with probability at most $(1-\frac34p_1)^{c\sqrt k}$. A violation at a distance of more than $q$ blocks, for one of the $k$ blocks and for $w$ or $w'$, has probability at most $2Cke^{-cq}$. $\square$

**The window lemma (`poisson_window`) [L for one cell, P].** Poisson model with any continuous distribution function $\tilde F$ and mean size $r$. Let $S$ be an interval with $\tilde F$ mass $\beta$, $r\beta\ge1$. There is $K=K(w)\ge0$ with $\|K\|_p\le C_p$ for all $p$, with absolute $C_p$, such that for **every** curve $v$ and every $E\ge0$ with $\int_Sv'^2\le E$, where $v'$ is the derivative in the time $\tilde F$ scaled to $[0,1]$ on $S$ and heights are in units of $\sqrt{r\beta}$,
$$\#\{\text{up-crossings of }v\text{ in }S\}\le\sqrt{r\beta}\,(K+CE).\tag{5.1}$$
*Proof.* For $E\le1$ this is the tube envelope [L: `local_envelope_moments`, `Starts.charge`]. In general use the dyadic tree [L: `tree_bound`]. It gives $Q+V+CE$, with $Q$ the envelope of $S$ and $V$ a sum over the depths $j$ of $2^j$ terms $C2^{-5j/4}K_{jk}^3$. By Minkowski $\|V\|_p\le C\sum_j2^{-j/4}\sup_k\|K_{jk}\|_{3p}^3<\infty$. $\square$

This is one lemma for Lemma 6 and for the wave of section 7 (R6 of [Ref]). `window_ups` does not fit either of them: it is for fixed $n$, for a continuous density, and only for the fitted curve.

**Lemma 6 (envelope) [P].** Poisson model. For each block $i$ and $k\ge0$ there is $Y_{i,k}$ with $\|Y_{i,k}\|_p\le C_p(k+1)n^{1/3}$ for all $p$, such that for every interval problem and every two cuts or window ends $\kappa_-<\kappa_+$ in the blocks $i-k,\dots,i+k$ the counts of $[\kappa_-,\kappa_+)$ are at most $Y_{i,k}$.

*Proof.* Compare with the partition of $[\kappa_-,\kappa_+)$ at the block ends. All its bins have at least $\frac b4$ units of length, since cuts lie in the middle half of a block. So the cost of the minimizer is at most $C\sum(1+\operatorname{osc}^2)$ over the $2k+1$ blocks. This bounds the energy of its fitted curve, bias included. Every occupied bin has an up-crossing, so (5.1) for each block gives the claim. Two window ends in one block do not occur, since windows consist of blocks. $\square$

## 6. Upper bounds

### 6.1 The product space

**Lemma 7 [L: `glue_law`, `glue_map`].** Let $[0,1)$ be cut into blocks $1,\dots,K$. On $\Omega=\prod_i$ (Poisson configurations) with the product law, the union of the restrictions to the blocks has the law of `poissonSample`, for all events that depend on counts only. Resampling block $i$ is `Function.update`.

**Lemma 8 [L: `efron_stein`, `efron_stein_blocks`].** $\operatorname{Var}T\le\frac12\sum_i\mathbb E\,(T-T^{(i)})^2$ for $T\in L^2$ of a finite product.

### 6.2 The defect of a decomposition

**Proposition 8 (`defect_variance`) [P].** Let $z_0<\dots<z_K$ in $[0,1]$ with gaps at least $bn^{-1/3}$ ($b$ from Lemma 4), and
$$T=m_{z_0z_K}-\sum_{a<K}m_{z_az_{a+1}}.$$
In the Poisson model $\operatorname{Var}T\le CKn^{2/3}$ and $\operatorname{Var}m_{z_0z_K}\le C(z_K-z_0)n+Cn^{2/3}$. $C$ depends on neither $K$ nor $z$.

*Proof.* Cut each window $[z_a,z_{a+1})$ into blocks of length in $[b,2b)n^{-1/3}$. Resample block $i$, in window $a$. Let $\tau_-$ and $\tau_+$ be the cuts from the nearest blocks on the left and right of $i$ in which $G_j$ and both guards hold, for $w$ and for $w'$ (Lemma 5 with $w'$ the resampled configuration, on the rows on each side of $i$). If there is none on a side, take $z_0$ or $z_K$. Let $D_i$ be the larger number of blocks passed. By additivity at cuts
$$m_{z_0z_K}(w)-m_{z_0z_K}(w')=m_{\tau_-\tau_+}(w)-m_{\tau_-\tau_+}(w').$$
All windows except $a$ are unchanged. **If $\tau_-,\tau_+$ both lie in window $a$, they are cuts of the problem on this window too, and its count changes by the same amount. So $T(w)=T(w')$.** Otherwise $D_i\ge h_i$, the number of blocks between $i$ and the nearer end of window $a$. In this case the count of window $a$ changes only between $\max(\tau_-,z_a)$ and $\min(\tau_+,z_{a+1})$. By Lemma 6, $|T-T'|\le2(Y_{i,D_i}+Y'_{i,D_i})$. With Lemma 5 and the Cauchy–Schwarz inequality (with $\|Y_{i,k}\|_4$)
$$\mathbb E(T-T')^2\le\sum_{k\ge h_i}\Pr(D_i=k)^{1/2}\,C(k+1)^2n^{2/3}\le Cn^{2/3}e^{-c\sqrt{h_i}} .$$
In one window the sum over $i$ is at most $Cn^{2/3}$. Use Lemma 8. For the second claim there are no windows, all blocks count, and there are at most $C(z_K-z_0)n^{1/3}+1$ of them. $\square$

This form avoids charging bins to blocks and a measurable choice of a minimizer.

**Remark (first moment) [P].** $\mathbb E|T|\le CKn^{1/3}$, and $\mathbb ET^4\le C_Kn^{4/3}$. Take the cuts nearest to each $z_a$. Then $T$ is a sum over the inner points $z_a$ of differences of counts between the two neighbouring cuts, if every window contains a cut. If windows without a cut follow each other, treat them as one run. The run lengths have summable tails by Lemma 5.

### 6.3 Fixed $n$

**Lemma 9.**
(a) (local) Let $Z\ge0$ depend on the data in a region of probability at most $\frac12$. Then $\mathbb E_nZ\le C\,\mathbb E_{\rm Poi}Z$ [L: second part of `iid_transfer`].
(b) $\mathbb E_nD^2\le\bigl(C\sqrt n\,\mathbb E_{\rm Poi}D^4\bigr)^{1/2}$ for any measurable $D$ [L: `defect_transfer`].

**Lemma 10 [L: `window_tv`].** Let $\Phi$ depend on the data in a set $S$ of probability $\mu(S)\le\frac12$, $n\ge4$. Then
$$|\mathbb E_n\Phi-\mathbb E_{\rm Poi}\Phi|\le\sqrt{2\bigl(\mu(S)+\tfrac1n\bigr)\,\mathbb E_{\rm Poi}\Phi^2},$$
and the same with $\operatorname{Var}_{\rm Poi}\Phi$ in place of $\mathbb E_{\rm Poi}\Phi^2$.

**Two halves.** Cut $[0,1]$ at the median $q$ of $f$. A part of probability exactly $\frac12$ is allowed in Lemma 9(a). Let $m^1,m^2$ be the counts of the two problems and $D=m-m^1-m^2$. As in the remark, $D$ is a difference of counts between the cuts next to $q$. So $\mathbb E_{\rm Poi}D^4\le Cn^{4/3}$ by Lemmas 5 and 6 (this uses $\|Y_{i,k}\|_8$), and by (b)
$$\mathbb E_nD^2\le C\,n^{\frac14+\frac23}=Cn^{11/12}=o(n).\tag{6.1}$$

**Theorem M2 (`variance_upper`) [P].** $\operatorname{Var}_nm\le Cn$. *Proof.* By (a) and Proposition 8, $\mathbb E_n(m^i-\mathbb E_{\rm Poi}m^i)^2\le C\operatorname{Var}_{\rm Poi}m^i\le Cn$. Add the two halves and (6.1). For small $n$ use $m\le n$. $\square$

## 7. Lower bound

**Proposition 13 (`variance_lower`) [P].** In the Poisson model $\operatorname{Var}(m-\beta N)\ge cn$ for $n\ge n_0$ and **all real $\beta$**, with one $c>0$.

*Windows by mass.* Let $L$ be a large integer, $K=\lfloor n^{1/3}/L\rfloor$, and cut $[0,1]$ into $K$ windows $I_a$ of probability $\frac1K$. Cut each window into $L$ cells of probability $\frac1{KL}$. In this section one unit is one cell. So time is $KL\,F(x)$, a cell has $N_0=\frac n{KL}\in[n^{2/3},2n^{2/3}]$ expected observations, heights are in units of $\sqrt{N_0}$, and $\varepsilon=N_0^{-1/2}$. The length of a cell is between two multiples of $n^{-1/3}$. (Equal length in local units is not needed, and all identities below are exact.)

*The wave.* Let $S\ge1$ be large and $S\varepsilon<1$. In $I_a$ let $h_a=+S\varepsilon$ on the first quarter of each pair of cells, $-S\varepsilon$ on the second and third, $+S\varepsilon$ on the last, by $F$ mass ($L$ even). Then $\zeta_a(x)=\varepsilon n\int_{z_a}^xfh_a$ is a triangular wave in the time of this section, with slopes $\pm S$, period 2, and zeros at all cell ends. The slope changes at the middle of each cell. The *half waves* are the intervals between two such points, with a quarter wave at each end of $I_a$. Extend $h_a,\zeta_a$ by $0$. Let
$$\rho_a=\prod_{x_i\in I_a}(1+h_a(x_i)),\qquad\xi_a=\rho_a-1 .$$
As $\int fh_a=0$, $\rho_a$ is the likelihood ratio of the Poisson sample with density $f(1+h_a)$ against that with density $f$. The $\xi_a$ are independent with mean zero, and $\mathbb E\xi_a^2=\exp\bigl(n\int fh_a^2\bigr)-1=e^{S^2L}-1$. Let $\mathbb E_a$ be the mean for the density $f(1+h_a)$, with **the same target $f$ in the loss**. The mean size does not change, so $\operatorname{Cov}(N,\xi_a)=\mathbb E_aN-\mathbb EN=n\int fh_a=0$. By the Cauchy–Schwarz inequality with $\sum_a\xi_a$, for every $\beta$
$$\operatorname{Var}(m-\beta N)\ \ge\ \frac{\bigl(\sum_a\operatorname{Cov}(m,\xi_a)\bigr)^2}{\sum_a\mathbb E\xi_a^2},\qquad\operatorname{Cov}(m,\xi_a)=\mathbb E_am-\mathbb Em.\tag{7.1}$$
It remains to show, for suitable $S$ and then $L$,
$$\sum_a(\mathbb E_am-\mathbb Em)\le-c\,n^{2/3}.\tag{7.2}$$
Then $\operatorname{Var}(m-\beta N)\ge\frac{c^2n^{4/3}}{Ke^{S^2L}}\ge c'n$.

*Step 1, outside the window.* Let $w,w'$ agree outside $I_a$ and be independent inside, with densities $f$ and $f(1+h_a)$. Let $\tau_-,\tau_+$ be the nearest common cuts outside $I_a$. In $w'$ the path in $I_a$ is a compensated Poisson path plus $\zeta_a$, and $|\zeta_a|\le S$. So Lemma 5 applies with $D=CS$, on the row of blocks on each side of $I_a$. The numbers of blocks between $I_a$ and $\tau_\pm$ have moments bounded by $C_S$, for both laws. So
$$\mathbb E_am-\mathbb Em=\mathbb E\,m_{\tau_-\tau_+}(w')-\mathbb E\,m_{\tau_-\tau_+}(w)\le\mathbb E\,m_{\tau_-\tau_+}(w')-\mathbb E\,m_{I_a}(w)+Cn^{1/3}.$$
The last step: let $D$ be the defect of $[\tau_-,\tau_+)$ at $z_a,z_{a+1}$. Counts are not negative, so $m_{I_a}\le m_{\tau_-\tau_+}-D$. $D$ is a difference of counts between the cuts of $w$ alone next to $z_a$ and $z_{a+1}$. These lie in $[\tau_-,\tau_+]$, since common cuts are cuts of $w$. So $\mathbb E|D|\le Cn^{1/3}$ with $C$ independent of $L$ and $S$.

*Step 2, few bins for the wave.* Claim: $\varepsilon\,\mathbb E\,m_{\tau_-\tau_+}(w')\le CS^{-1/2}L+C'_S+o(1)$ as $n\to\infty$.
Let $W^0$ be the compensated path of $w'$, so $W'=W^0+\zeta_a$. Let $u$ be the fitted curve of a minimizer, and $\int u'^2$ its energy, bias included, at most $C$ times the cost. Compare with the partition at the cell ends in $I_a$ and at the block ends outside. **There $\zeta_a=0$**, so
$$\mathcal E:=\int u'^2\le C\sum(1+\operatorname{osc}^2W^0),\qquad\mathbb E\mathcal E\le C(L+C_S),$$
without a factor $S^2$ at $L$.

By (5.1) for the law $F'$ with density $f(1+h_a)$ and the curve $v=u-\zeta_a$ (more exactly $u-(F'\!-F)$ in these units), the number of bins inside a piece of length $\delta$ is at most
$$\frac{\sqrt\delta}\varepsilon\Bigl(K_{\rm piece}+C\int_{\rm piece}v'^2\Bigr),\qquad\int_{\rm piece}v'^2\le2\int_{\rm piece}u'^2+2S^2\delta .\tag{7.3}$$
Here $\int v'^2$ is in units of time and height of this section, and the scaling of (5.1) to a piece of length $\delta$ gives exactly this. (5.1) holds for every curve $v$ and every law. This is why it is stated so.
*Outside $I_a$* use pieces of length $S^{-1}$. The total is at most $\varepsilon^{-1}\bigl(S^{1/2}C_S+CS^{-1/2}\mathcal E\bigr)$ in the mean, which is covered by the claim.

*Inside $I_a$* take one half wave $H$ of length 1, on which $\zeta_a$ has slope $\pm S$, and $\mathcal E_H=\int_Hu'^2$. Let $t<t'$ be the first and the last knot in $H$ and $r=t'-t$. Knots lie on the path, so
$$Sr=|\zeta_a(t')-\zeta_a(t)|\le|W^0(t')-W^0(t)|+\sqrt{\mathcal E_Hr}+2\varepsilon .$$
Let $\delta_0=S^{-5/3}$. Let $B_H$ be the event that $|W^0(t')-W^0(t)|\ge\frac{Sr}4$ for some $t,t'\in H$ with $r\ge\delta_0$. By the maximal inequality with a high moment $q$, summed over dyadic $r\ge\delta_0$,
$$\Pr(B_H)\le C_q\sum_{2^k\le2S^{5/3}}2^k\,\frac{2^{-kq/2}}{(S2^{-k})^q}\le C_qS^{\frac53-\frac q6}\le S^{-6}\quad(q=48,\ S\text{ large}).$$

* *Off $B_H$:* $r\le\max(\delta_0,CS^{-2}\mathcal E_H)$. So the knots in $H$ meet at most $\nu=3+CS^{-1/3}\mathcal E_H$ pieces of length $\delta_0$. In (7.3) $S^2\delta_0=S^{1/3}$. Use $K\le S^{1/3}+K\mathbf 1\{K>S^{1/3}\}$, and sum the second term over *all* pieces of $H$: its mean is at most $S^{5/3}C_pS^{-(p-1)/3}\le1$ for $p\ge7$ and large $S$. So the number of bins in $H$ is at most
$$\frac{S^{-5/6}}\varepsilon\,C\bigl(S^{1/3}\nu+\mathcal E_H+\Theta_H\bigr)+2\nu\le\frac C\varepsilon S^{-1/2}(1+\mathcal E_H+\Theta_H)+2\nu,\qquad\mathbb E\Theta_H\le1 .$$
* *On $B_H$:* use pieces of length $S^{-1}$. By (7.3) the number is at most $\frac C\varepsilon S^{-1/2}\bigl(\mathcal E_H+\mathbf 1_{B_H}(S^2+\sum K)\bigr)$. The mean of the second term is at most $CS^2\Pr(B_H)^{1/2}\le1$.

Sum over the half waves. This proves the claim.

*Step 3, the mean of the count.* $\sum_a\mathbb E\,m_{I_a}\ge c_0n^{2/3}-CKn^{1/3}$ for $n\ge n_L$, with $c_0,C$ independent of $L$. Take $K$ even, so that the median is a window end. For fixed $n$ the bound follows from $\mathbb E_nm\ge c_0n^{2/3}$ [L: `h1_count_order`; a sloped density is $H^1$ and not uniform], the remark in 6.2 for the two halves, Lemma 9(a), and (6.1). By Lemma 10 the window means in the two models differ by at most $C_Ln^{1/3}K^{-1/2}=o(n^{1/3})$ each.

*Conclusion.* $\sum_a(\mathbb E_am-\mathbb Em)\le Kn^{1/3}(C+CS^{-1/2}L+C_S')-c_0n^{2/3}$, and $Kn^{1/3}\le n^{2/3}/L$. So the sum is at most $n^{2/3}\bigl(CS^{-1/2}+C_S''/L-c_0\bigr)$. Choose $S$, then $L$. This is (7.2). $\square$

## 8. The normal limit for fixed $n$

**Windows.** Let $L\ge1$ be an integer, $K=2\lfloor n^{1/3}/(2L)\rfloor$, and $z_0<\dots<z_K$ the points that cut $[0,1]$ into $K$ windows of probability $\frac1K$. The median is one of them. $L$ is so large that the windows are longer than $bn^{-1/3}$. Let
$$\hat m_a=m_{z_az_{a+1}},\quad Y_a=\hat m_a-\mathbb E_{\rm Poi}\hat m_a,\quad U_a=\nu_a-\tfrac nK,\quad\nu_a=N[z_a,z_{a+1}),\quad S=\sum_aY_a,\quad T=m-\sum_a\hat m_a .$$
Then $\sum_aU_a=N-n$ and $\sum_a\operatorname{Var}U_a=n$ exactly. By Lemma 6 $\mathbb EY_a^4\le C_Ln^{4/3}$. Let
$$V=\tfrac1n\sum_a\operatorname{Var}Y_a,\qquad\varrho=\tfrac1n\sum_a\operatorname{Cov}(Y_a,U_a),\qquad w=V-\varrho^2 .$$
These numbers depend on $n$ and $L$. **No limit of them is needed.**

**Step 1, bounds.** $nV=\operatorname{Var}_{\rm Poi}(m-T)\le Cn$ by Proposition 8, and $\varrho^2\le V$. By independence and $\sum\operatorname{Var}U_a=n$
$$nw=\operatorname{Var}_{\rm Poi}\Bigl(\sum_a(Y_a-\varrho U_a)\Bigr)=\operatorname{Var}_{\rm Poi}(m-\varrho N-T).$$
By Proposition 13 with $\beta=\varrho$, and Proposition 8 with $K\le n^{1/3}/L$,
$$\sqrt w\ge\sqrt c-\sqrt{C_f/L}.\tag{8.1}$$

**Lemma 14 (`window_clt`) [P].** For fixed $L$, as $n\to\infty$,
$$\mathbb E_ne^{itS/\sqrt n}-e^{-wt^2/2}\to0\ \text{ for every }t,\qquad\frac{\mathbb E_nS}{\sqrt n}\to0,\qquad\frac{\mathbb E_nS^2}n-w\to0 .$$

*Proof.* $N$ is an integer. So with $\Phi_n(t,u)=\mathbb E_{\rm Poi}\exp\frac{i}{\sqrt n}\bigl(t\sum Y_a+u\sum U_a\bigr)$
$$\mathbb E_n\,e^{itS/\sqrt n}=\frac{\mathbb E_{\rm Poi}\bigl[e^{itS/\sqrt n}\mathbf 1_{N=n}\bigr]}{\Pr(N=n)}=\frac{\int_{-\pi\sqrt n}^{\pi\sqrt n}\Phi_n(t,u)\,du}{\int_{-\pi\sqrt n}^{\pi\sqrt n}\Phi_n(0,u)\,du}.\tag{8.2}$$
*Pointwise.* Let $g_n(t,u)=\exp\bigl(-\frac12(Vt^2+2\varrho tu+u^2)\bigr)$. With $Z_a=(tY_a+uU_a)/\sqrt n$ this is $\prod_ae^{-\mathbb EZ_a^2/2}$ exactly. $\Phi_n=\prod_a\phi_a$ with $|\phi_a-1+\frac12\mathbb EZ_a^2|\le\frac16\mathbb E|Z_a|^3$. All factors have modulus at most one, so
$$|\Phi_n-g_n|\le\sum_a\Bigl(\tfrac16\mathbb E|Z_a|^3+\tfrac18(\mathbb EZ_a^2)^2\Bigr)=O(n^{-1/6}),$$
since $\mathbb EZ_a^2=O(n^{-1/3})$, $\mathbb E|Z_a|^3=O(n^{-1/2})$, and there are at most $n^{1/3}$ factors.

*Domination.* $|g_n|\le e^{-(u+\varrho t)^2/2}\le C_te^{-u^2/8}$, since $\varrho$ is bounded. For $\Phi_n$ let $r=u/\sqrt n$, $|r|\le\pi$, and $\lambda=\frac nK=\mathbb E\nu_a\asymp n^{2/3}$.
If $|r|\le r_0n^{-1/3}$ then $\mathbb EZ_a^2\ge\frac12r^2\lambda-\frac{t^2}n\mathbb EY_a^2$ (from $(x+y)^2\ge\frac12y^2-x^2$, so no covariance enters) and $\mathbb E|Z_a|^3\le C_t n^{-1/2}+C|r|^3\lambda^{3/2}$. For small $r_0$ the last term is at most $\frac14r^2\lambda$, and $\frac12\mathbb EZ_a^2\le1$. So $|\phi_a|\le1-\frac18r^2\lambda+C_tn^{-1/3}$ and $|\Phi_n(t,u)|\le C_te^{-u^2/8}$.
If $r_0n^{-1/3}\le|r|\le\pi$ then $|\phi_a|\le e^{-\lambda(1-\cos r)}+\frac{|t|}{\sqrt n}\mathbb E|Y_a|\le q_0+C_tn^{-1/6}\le q<1$. This part of the integral is at most $2\pi\sqrt n\,q^{K}\to0$.

By dominated convergence $\int_{|u|\le\pi\sqrt n}|\Phi_n-g_n|\,du\to0$. Completing the square, $\int_{\mathbb R}g_n(t,u)\,du=\sqrt{2\pi}\,e^{-wt^2/2}$. So numerator and denominator of (8.2) are $\sqrt{2\pi}e^{-wt^2/2}+o(1)$ and $\sqrt{2\pi}+o(1)$. This is the first claim.

*Moments.* On each half, by Lemma 9(a), $\mathbb E_n(S^i)^4\le C\,\mathbb E_{\rm Poi}(S^i)^4\le C\bigl(\sum\mathbb EY_a^4+3(\sum\mathbb EY_a^2)^2\bigr)\le C_Ln^2$. So $X=S/\sqrt n$ has $\mathbb E_n|X|^3\le C_L$, and
$$\Bigl|\mathbb E_ne^{itX}-1-it\,\mathbb E_nX+\tfrac{t^2}2\mathbb E_nX^2\Bigr|\le C_L|t|^3 .$$
Compare with the first claim and $e^{-wt^2/2}=1-\frac{wt^2}2+O(t^4)$. The real part gives $\limsup_n|\mathbb E_nX^2-w|\le C_L|t|$, and the imaginary part $\limsup_n|\mathbb E_nX|\le C_Lt^2$, for every $t\in(0,1]$. Let $t\to0$. $\square$

*Remarks.* `window_tv` alone gives only $\mathbb E_nS=O(\sqrt n)$. The step with small $t$ replaces uniform integrability and subsequences.

**Proof of `count_normal`.** *The rest.* $T=T^1+T^2+D$, where $T^i$ is the defect of half $i$ and $D$ is from (6.1). By Proposition 8 and Lemma 9(a) $\mathbb E_n(T^i-\mathbb E_{\rm Poi}T^i)^2\le CKn^{2/3}\le\frac{C_f}Ln$. So
$$\limsup_n\frac1n\operatorname{Var}_nT\le\frac{C_f}L .\tag{8.3}$$
*Variance.* Let $\sigma_n^2=\frac1n\operatorname{Var}_nm$. $\sigma_n\le C$ by M2. $m-S-T$ is a constant. So by Lemma 14 and (8.3)
$$\limsup_n|\sigma_n-\sqrt w|\le\sqrt{C_f/L}.\tag{8.4}$$
With (8.1): $\liminf_n\sigma_n\ge\sqrt c-2\sqrt{C_f/L}$ for every $L$. $\sigma_n$ does not depend on $L$. Hence $\liminf\sigma_n\ge\sqrt c$. **This is the first part of M4.**
*Normal limit.* Let $X_n=(m-\mathbb E_nm)/\sqrt n$. For every $t$ and $L$
$$\limsup_n\bigl|\mathbb E_ne^{itX_n}-e^{-\sigma_n^2t^2/2}\bigr|\le|t|\sqrt{C_f/L}+\tfrac{t^2}2\limsup_n|\sigma_n^2-w|\le C(|t|+t^2)L^{-1/2}.$$
The left side does not depend on $L$, so it is zero. The convergence is uniform for $|t|\le A$, because both functions have a Lipschitz constant in $t$ that does not depend on $n$. Put $t=s/\sigma_n$, which is bounded:
$$\mathbb E_n\exp\Bigl(is\frac{m-\mathbb E_nm}{\operatorname{sd}_n(m)}\Bigr)\to e^{-s^2/2}.$$
Lévy's theorem [Mathlib: `TendstoInDistribution.of_tendsto_charFun`] gives the claim. $\blacksquare$

**Second reading of section 7 of [Ref].** The claim there is correct. In particular: $V-\varrho^2$ is the right variance, by the complete square in $u$. The domination does not use the covariance. (9.3) of the old version does not use the window limit, and (9.4) holds with $w$ in place of $V_L$. The limit is at least $c$ by (8.1). The report takes subsequences along which $V$ and $\varrho$ converge for all $L$, and then the limit of $w_L$ for $L\to\infty$. This is also correct. The proof above needs neither of them: it compares with the moving normal law of variance $w_{n,L}$, and then with that of variance $\sigma_n^2$.

## 9. Lemma table for the target

Lines are guesses [G] unless the lemma is done. The first lemmas cost 1397 lines against a guess of 1350, and the forced knot 1048 against 900. So the guesses for elementary lemmas are about right. ∥ means: needs no other open lemma of the table.

| | Statement | From | Lines | Risk | Needs | |
|---|---|---|---:|---|---|---|
| 1 | `forced_knot`, both signs | [A] | **done, 1048** | | | |
| 2 | `ballot_low`, `ballot_high` | new | **done, 564** | | | |
| 3a | `expected_points`, `prob_unique_point` (4.1) | `Count/Mixture` | **done, 132** | | | |
| 7 | Fields and glue | `Count/Blocks` | **done, 229** | | | |
| 8 | `efron_stein` | Mathlib | **done, 163** | | | |
| 9, 10 | `defect_transfer`, `window_tv` | `Count/Atoms` | **done, 309** | | | |
| 0a | Marked closure on $[a,b)$, any configuration size, `winLo_eq`, additivity at a common knot | `Marked`, `Closure` | **done, 1015** (guess 700) | | | |
| 0b | `win_measurable` for the field of the interval | `AlmostSure/Measurable` | **done, 172** (guess 350) | | | |
| 6a | `poisson_window` (5.1): every curve, all moments | `Envelope`, `Window` | 500 | low to medium | | ∥ |
| 0c | The class: `Sloped.h1`, continuous extension, `sloped_of_contDiff`, example | `H1Counts/Public` | 150 | low | | ∥ |
| 3b | Lemma 3b `field_of_counts` | new | written, 108, not checked | low | | ∥ |
| 3c | The bridge `points_law` | `glue_law` | 200 | low | | ∥ |
| 3d | `zone_follow` | `ReturnTube` | 200 | low | | ∥ |
| 3e | Near part: cone from the ballot lemma, both sides | new | 400 | medium | 3c | |
| 3f | The event $\mathcal E$ is measurable, far part, strip, assembly of Lemma 3 | `TubeProb` | 600 | medium | 3b, 3d, 3e | |
| 4a | Split at the midpoint of a long bin, $\lvert\Delta\rvert\ge\frac12A_1A_2$ | `fitLoss_split` | 150 | low | | ∥ |
| 4b | From `winCost` to `chainCost` (2.2), `block_cut` | `H1Counts/Force` | 450 | medium | 0a, 1, 3f, 4a | |
| 5a | Guard tail, for a law with drift | `Guards` | 200 | low | | ∥ |
| 5b | `run_prob` | `field_iIndep` | 400 | medium | 5a (with `Cutter` as hypothesis) | ∥ after 5a |
| 6b | Envelope, Lemma 6 | `Charge` | 600 | medium | 0a, 6a | |
| 8' | `defect_variance`, moments of $D$ | new | 700 | medium | 5b, 6b | |
| M2 | `variance_upper` | | 150 | low | 8' | |
| 13a | Covariance bound (7.1) for general waves | new | 250 | low | | ∥ |
| 13b | Few bins for the wave, step 2 | new | 900 | **medium to high** | 6a | |
| 13c | Steps 1 and 3, `variance_lower` | | 550 | medium | 5b, 6b, 8', 13a, 13b | |
| 14a | Inversion (8.2) for the mixture | `SharpRisk/Weak` | 200 | low | | ∥ |
| 14b | `window_clt` | Mathlib | 500 | low to medium | 14a | ∥ after 14a |
| 15 | `count_normal`, cdf form | Mathlib | 400 | low | M2, 13c, 14b | |

**Open: about 7500 lines** [G], with 6a. The new guesses are not from a referee.

**Order.** Critical path: 3e, 3f, 4b, then 8', then 13c, then 15. The lemma 5b can be written now with `Cutter` as a hypothesis, and 14 with abstract $Y_a$. So four lines of work can run side by side:

1. 3c, 3e, 3d, 3b, 3f (the shape),
2. 4a, then 4b (needs only the statement of 3f),
3. 5a, 5b, then 6b, 8', M2,
4. 13a, 13b on the one hand, 14a, 14b on the other.

**Riskiest.** 13b, because it has six powers of $S$ and two events per half wave. Next 3f, where three limits ($\varepsilon$, $t_0$, tubes) meet. Neither has an open mathematical question.

**Not needed any more for the target:** the old lines 11, 12a to 12d and 12 (about 3200 lines), and the 500 lines for a localization at fixed $n$.

## 10. Later part: the limit of the variance

This part is not needed for `count_normal`. It gives $\operatorname{Var}m/n\to v$ with a universal $v>0$. Here $f\in C^1$ with $f>0$, $f'\ne0$, and the local units are those with the true slope: $\ell(x)=\bigl(\frac{f(x)}{nf'(x)^2}\bigr)^{1/3}$, $N_0=nf\ell$, $\varepsilon=N_0^{-1/2}$. In these units $\varphi(t)=\pm t+e(t)$ with $\sup_{|t|\le A}|e|\le\eta_n(A)\to0$, uniformly in $x$, since $f'$ is uniformly continuous. [S] = the lemmas of sharp-count-lean.md.

### 10.1 The statement

**Proposition 12 (`window_limit`) [P, with inputs from L].** For each $L>0$ there are numbers $a_L,v_L$ with the following property. Let $f$ be sloped, and let $I_n=[x_n,y_n]\subset[0,1]$ have $(y_n-x_n)/\ell(x_n)\to L$. In the Poisson model, for $m=m^\pm_{I_n}$, $N_0=N_0(x_n)$ and $\nu=N(I_n)$
$$\frac{\mathbb Em}{\sqrt{N_0}}\to a_L,\qquad\frac{\operatorname{Var}m}{N_0}\to v_L,\qquad\frac{\operatorname{Cov}(m,\nu)}{N_0}\to0 .$$

The numbers do not depend on $f$, on the sequence, on the sign of $f'$, and on the choice of $m^-$ or $m^+$. Uniformity over all windows of one $f$ follows: take for each $n$ the worst window.
By Lemma 10 it is enough to prove this for fixed $n$, where the existing Lean lemmas live.

*The model.* For $\delta=L/k$ let $g_1,\dots,g_k$ be independent standard normal, and $V_\eta(g)$ the least value of $\text{cost}+\eta\Phi$ over chains of mesh points from $0$ to $L$, where $\Phi$ is the tube mass of width $a$ [L: `best`, `cst`, `tub`, section 4 of [S]]. Put $A^+_\eta=\frac{V_\eta-V_0}\eta$, $A^-_\eta=\frac{V_0-V_{-\eta}}\eta$. Then $0\le A^\pm_\eta\le L/a$, and for every chain $\pi$ of excess $z$ [L: `best_tilt_le`]
$$A^+_\eta-\frac z\eta\le\Phi(\pi)\le A^-_\eta+\frac z\eta .\tag{10.1}$$

### 10.2 Rigidity for a fixed length

**Lemma 11 (`rigid_window`) [P].** Let $L,a,\vartheta>0$. There are $\eta_0,\delta_0>0$ such that $\mathbb E[A^-_\eta-A^+_\eta]\le\vartheta$ for $0<\eta\le\eta_0$ and $\delta\le\delta_0$.

*Note.* `rigidity` in Lean is this statement for $L\ge M_0(\vartheta)$ with error $\vartheta L$. That is not enough: we need $\vartheta\to0$ for fixed $L$. The new proof is shorter, because all chains start at the same point.

*Proof.* Let $\pi,\pi'$ attain $V_{-\eta}$ and $V_\eta$, with excesses $z,z'$. By (4.3) of [S]
$$0\le\eta(A^-_\eta-A^+_\eta)=\eta(\Phi(\pi)-\Phi(\pi'))-z-z' .\tag{10.2}$$
So $z+z'\le\eta L/a$. Fix $\nu>0$. Cut $[0,L]$ into $H$ intervals $e$ of length $r\le1$.

* *Energy.* The cost of $\pi,\pi'$ is at most $E_0:=W(L)^2/L+L^3/12+1$. Off an event of probability $\nu$, $E_0\le E(\nu)$.
* *Slopes.* By `second_mean`, with the fixed ends $0,L$, $\mathbb E\mathcal D_e\le C_1t^2$ for $0<t\le1$. So $\mathcal D_e\le t\varrho$ for all $e$, off an event of probability at most $HC_1t/\varrho$. By `slope_compare` in both orders
$$\Bigl|\int_e(s_\pi-s_{\pi'})\Bigr|\le\frac{\mathcal D_e+z+z'}{2t}\le\varrho\quad\text{if }\eta L/a\le t\varrho .$$
* *Interpolations.* $I_\pi(0)=I_{\pi'}(0)=W(0)$. So on all of $[0,L]$: $|I_\pi-I_{\pi'}|\le H\varrho+2\sqrt{rE(\nu)}=:\sigma$.
* *Knots of one chain in a bin of the other.* If $k$ is a knot of $\pi'$ in a bin of $\pi$, at distances $\alpha,\beta$ from its ends, then $|W(k)-I_\pi(k)|\le\sigma$. By `inner_knot`, $(\alpha\beta)^2\le4zL+4\sigma^2=:\omega^2$. By `bump_close` the parabolic parts of the two curves differ by at most $\omega$.
* *Tube mass.* By `Mesh.cell_tube` (in `GoodWindow.lean`, with its constant $L$), summed over all cells, $|\Phi(\pi)-\Phi(\pi')|\le L\frac{\sigma+\omega}{a^2}$.

By (10.2) $\mathbb E[A^-_\eta-A^+_\eta]\le L\frac{\sigma+\omega}{a^2}+\frac La\bigl(\nu+HC_1t/\varrho\bigr)$. Choose $\nu$, then $r$ (so $H$), then $\varrho$, then $t$, then $\eta_0$. $\square$

No pins, no blocks, and no good windows are needed.

### 10.3 The count is close to a function of the mesh

**Lemma 12 (`window_near`) [P, with inputs from L].** For all $L,\vartheta>0$ there is $a$, then $\eta$, then $k$, such that **for all $f$ and all sequences** as in Proposition 12
$$\limsup_n\ \mathbb E\bigl|\varepsilon m_{I_n}-A^+_\eta(\hat g)\bigr|\le\vartheta,$$
where $\hat g_i$ are the centred counts in the $k$ equal cells of $I_n$, divided by their standard deviations.

*Proof.* Let $B$ be a partition of $I_n$ with the count $m_{I_n}$ and with an excess $\le n^{-4}$. It exists for every sample. Extend it to $[0,1]$ in any way. All bounds below hold for all such $B$ at once. Its cost in local units is at most $E_0(W)=\frac{(\Delta W)^2}L+CL^3+1$, which has bounded moments.

1. *Count and up-crossings.* Let $S$ be the number of up-crossings in $I_n$. Then $m\le S$ [L: `occupied_le_ups` for partitions of $[0,1]$. A version for the bins in $I_n$ is needed]. $S-m$ is at most the number of contacts [L: Lemma 1 of [S]]. A contact gives a gain of at least $c_1n^{-2}$ in the cost (that is $c_1n^{-3}$ in the loss) [L: `contact_gain`], unless an observation follows within $\beta/(nh)$, or the bin height is above $4\sup f$. The slope condition of `contact_gain` holds for every piece in $I_n$ for large $n$, since $f'$ is uniformly continuous. The excess $n^{-4}$ is below $c_1n^{-2}$, so no contact with a gain exists. *High bins:* a bin with height above $4\sup f$ and $N$ observations has $n\int f\le\frac N4$, so it costs at least $\frac{(3N/4)^2}{nh}\ge\frac94N\sup f$. It has fewer than $N$ contacts. So all high bins together have at most $CE_0$ contacts. The other contacts are not $\beta$-robust. So
$$S-S^{\rm weak}_\beta-CE_0\le m\le S .$$
2. *Up-crossings and tube.* For $a\le a_0(L,\vartheta)$ and $\beta\le\beta_0(L,\vartheta)$ there are $R_n\ge0$ with $\varepsilon\,\mathbb ER_n\le\vartheta$ and $|S-\varepsilon^{-1}\Phi_a(B)|+S^{\rm weak}_\beta\le R_n$, where $\Phi_a(B)$ is the tube mass in local units. This is Lemma 6 of [S] with one change. There the interval is fixed and has about $n^{1/3}w^{-8}$ cells. Here it has $Lw^{-8}$ cells of $w^8$ units. Take cells of equal $F$ mass, with $N_0w^8$ expected observations each. Then only $(N_0w^8)^{-1/2}$ and $a/w^4$ enter, and $a_0,\beta_0$ do not depend on $f$. The proof bounds each cell [L: `cell_bounds`, `cell_tube` in `SampleCell.lean`, `unit_tube`, `unit_robust`], and the sum is at most $Cw(L+\mathbb EE_0+1)\varepsilon^{-1}$ in the mean.
3. *From $B$ to a mesh chain.* Let $\lambda\ge4\delta$, $\delta=L/k$. Start at $x_n$. From a selected knot $s$ go to the first knot $\ge s+\lambda$. If the last step is shorter than $\lambda$, join it to the previous one. Round the selected knots down to the mesh. This is a mesh chain $\pi$. Let $\omega(\cdot)$ be the modulus of continuity of $W$ on $I_n$ in local units.
   * *Cost.* Joining does not increase the noise. All inner knots of a step lie within $\lambda$ of its start or, for the last step after joining, of its end. So one bin of $B$ has length at least $h-2\lambda$ there, and the bias rises by at most $\frac{h^3-(h-2\lambda)_+^3}{12}\le\lambda h^2$. Rounding changes the noise of a step by at most $\theta\cdot$noise$\,+\,C\omega(\delta)^2/(\theta\lambda)+C\frac\delta\lambda\cdot$noise. There are at most $L/\lambda$ steps. So
   $$\text{cost}(\pi)\le\text{cost}(B)+C_L\Bigl((\lambda+\theta+\tfrac\delta\lambda)(1+E_0)+\frac{\omega(\delta)^2}{\theta\lambda^2}\Bigr).$$
   The model cost of $\pi$ with the parabola $h^3/12$ differs from the true one by $C_L\eta_n\to0$. A mesh chain is a partition of $I_n$, so $\text{cost}(B)\le V_0+n^{-4}+C_L\eta_n$. Hence the excess $z$ of $\pi$ tends to zero in probability if $n\to\infty$, then $k\to\infty$, then $\lambda,\theta\to0$.
   * *Tube.* The curves of $B$ and $\pi$ (chord plus parabola) differ by at most $C_L(\omega(\lambda)+\omega(\delta)+\sqrt{\lambda E_0}+\lambda)$. Within $\lambda$ of the ends of a step both move by less than this from the value at that end. Between them both are a chord with the same parabola up to $C\lambda h$, with close values at the ends. So $|\Phi_a(B)-\Phi(\pi)|\le C_La^{-2}(\dots)$, which is small in the same order of limits. In Lean this is `step_tube` with one block, with no knot in $(s+\rho,e-\rho)$ in place of $(s+\rho,e)$. The existing `tilt_block` cannot be used as it is: its error at the two ends of the block is small only for long blocks, because there the block ends are not knots. Here they are.
4. *Tilt.* By (10.1) and Lemma 11, $\Phi(\pi)$ is within $(A^-_\eta-A^+_\eta)+z/\eta$ of $A^+_\eta$. Under the sample the vector $\hat g$ converges in law to $g$ [from `charFun_row`, which allows moving windows. `cellVec_tendsto` itself is for a fixed point $x$ and does not fit]. $A^\pm_\eta$ are bounded and continuous in $g$. So $\limsup_n\mathbb E(A^-_\eta-A^+_\eta)(\hat g)\le\vartheta$.

*Order:* $a,\beta$, then $\eta$, then $\lambda,\theta$, then $k$ (with $\delta\le\delta_0$), then $n$. On events of small probability use that $\varepsilon m$ has bounded fourth moments (Lemma 6) and $0\le A\le L/a$. $\square$

### 10.4 Proof of Proposition 12

Let $X_n=\varepsilon m_{I_n}\ge0$. Its moments of order 4 are bounded by $C_L$, uniformly. For $A=A^+_\eta$ there is no such bound that is uniform in $\vartheta$: the bound $L/a$ grows as $a(\vartheta)\to0$. So convergence in $L^1$ does not give convergence in $L^2$ by Hölder's inequality, and the first version of this note was wrong here (R1 of [Ref]). *Repair.* Let $A_M=\min(A,M)$ with $M\ge1$. Since $x\mapsto\min(x,M)$ is a contraction on $[0,\infty)$ with values in $[0,M]$,
$$\mathbb E|X_n-A_M|^2\le2\,\mathbb EX_n^2\mathbf 1\{X_n>M\}+2M\,\mathbb E|X_n-A|\le\frac{2\,\mathbb EX_n^4}{M^2}+2M\,\mathbb E|X_n-A| .$$
With $M=\vartheta^{-1/3}$ the limsup is at most $2(C_L+1)\vartheta^{2/3}$ for $\vartheta\le1$. $A_M$ is bounded and continuous, and it is one function for all $f$ and all sequences. Write $A$ for $A_M$ and $\vartheta'$ for the new error in $L^2$. The mean and the variance of $A(\hat g)$ converge to those of $A(g)$, which are the same for all sequences and all $f$. So for any two sequences (also for different $f$, or $m^-$ and $m^+$)
$$\limsup|\mathbb EX_n-\mathbb EX'_{n'}|\le2\vartheta',\qquad\limsup|\mathrm{sd}X_n-\mathrm{sd}X'_{n'}|\le2\vartheta' .$$
Let $\vartheta\to0$. The limits exist and are unique. This defines $a_L,v_L$. If $f'<0$ the model has the opposite parabola, and $g\mapsto-g$ gives the same law of $A$. The truncation keeps this, and the invariance used next.

*Covariance.* $\varepsilon(\nu-\mathbb E\nu)$ is asymptotically $\sqrt\delta\sum g_i$. Add $c$ to all $g_i$: this adds a linear function to the path, changes the cost of every chain from $0$ to $L$ by the same amount, and leaves the tube mass unchanged. So $A(g)=A(g+c\mathbf 1)$. The reflection $g\mapsto g-\frac2k(\sum g_i)\mathbf 1$ is orthogonal and preserves the normal law, leaves $A$ unchanged and changes the sign of $\sum g_i$. So $\mathbb EA(g)\sum g_i=0$. $\square$

### 10.5 The limit

Let $H(x)=\int_0^x(f'^2/f)^{1/3}$, and cut $[0,1]$ into $K\sim H(1)n^{1/3}/L$ windows of equal $H$ length. Each has $L+o(1)$ units, uniformly. Their probabilities are not equal, but lie between $\frac cK$ and $\frac CK$. This is enough for section 8. By Proposition 12 and $\sum_aN_0(z_a)L\to n$ (Riemann sum)
$$V\to\frac{v_L}L,\qquad\varrho\to0,\qquad\text{so }w\to\frac{v_L}L .$$
By (8.4) $\limsup_n|\sigma_n-\sqrt{v_L/L}|\le\sqrt{C_f/L}$ for every $L$. So $\sqrt{v_L/L}$ is Cauchy, and $\operatorname{Var}_nm/n\to v:=\lim v_L/L$. The numbers $v_L$ do not depend on $f$, on the sign of $f'$, or on the choice of $m^\pm$, so $v$ does not either. By M4 $v>0$. $\square$

## 11. Changes, and remarks

**Changes after the referee report.**

| | Repair | Where |
|---|---|---|
| R1 | Truncation of $A$ in the step from $L^1$ to $L^2$ | 10.4 |
| R2 | The tube on the rest of the block is part of the event at a point | 4.2 |
| R3 | One set of constants for the forced knot, upper bound (d) of the path | 3, 4.2, 4.3 |
| R4 | `zone_follow` in place of `return_tube` | Lemma 3a |
| R5 | `run_prob` with blocks of unequal length, events and cuts for each block, one cut for two data sets, second law | 5, 12 |
| R6 | One Poisson window lemma for every curve, all moments | (5.1) |
| R7, R8, R9 | Last step of the mesh chain, contacts in high bins, quantifiers | 10.3 |
| | Unit of cost, two halves, waves by mass, $p\ge7$, moments of order 8, step 1 of section 7 | (2.2), 6.3, 7 |

**Remarks.**

* *Poisson version of the theorem.* It needs neither (8.2) nor 6.3. It is a cheap intermediate result, but harder to quote.
* *The lower bound for every nonuniform $H^1$ density.* (7.1) works for one good window at a time. One needs cuts near good points only, and Lemma 4 without a global lower bound for the slope. This is a good extension after M4. [G: 1500 further lines.]
* *Finitely many turning points or inflection points* ([A], class $\mathcal K$). The new parts are bad runs in Proposition 8, long bins in Lemma 4, and unequal blocks in Lemma 5. The rest does not change.
* *Mathlib v4.37.1.* Present: `TendstoInDistribution` with Lévy's theorem, characteristic functions, Poisson measures. Absent (searched): Lindeberg or Lyapunov theorems for arrays, Poisson processes, dependency graphs. None of the absent parts is needed.
* *Names.* `Good`, `phi`, `level`, `budget`, `share`, `Near`, `Steep`, `regionField`, `sampleLaw` have several meanings (section 3 of the [statement audit](../reviews/statement-audit.md)). `AlmostSure.regionField a b` is `countField (Ico a b)` by definition. The contract uses `countField`. `SharpCount` and `LineRisk` cannot be imported together.

## 12. The Lean contract

The code below elaborated with the only warnings that declarations use `sorry`. It imports the lemmas that are done (`CountClt`), so their statements are not repeated. After that check the hypothesis `hm` of `window_clt` was relaxed to comparable masses, without a new check. `winCost` to `Splits.add` are now proved in `CountClt/Interval`, `Splits`, `IntervalMeas`, with `0 < n` as an extra hypothesis for `win_measurable`, and with `Continuous f` and no condition on the sample for `winLo_eq`. `count_normal` is the main target.

```lean
import CountClt
import H1Counts
import AlmostSure.Basic
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Moments.Covariance

/-! Contract for `oracle/notes/clt-lean.md`: the fluctuations of the number of bins.
All proofs are `sorry`. The lemmas that are already proved are in `CountClt`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal Pointwise
noncomputable section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-! ## Class and final theorems -/

/-- f increases on [0,1] with slopes between 1/Λ and Λ. -/
def SlopeIn (Λ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → (y - x)/Λ ≤ f y - f x ∧ f y - f x ≤ Λ*(y - x)

/-- A positive density on [0,1], increasing or decreasing with slopes between two positive
bounds. No derivative is needed. -/
structure Sloped (f : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  slope : ∃ Λ : ℝ, 0 < Λ ∧ (SlopeIn Λ f ∨ SlopeIn Λ fun x => -f x)
  mass : (∫ x in (0:ℝ)..1, f x) = 1

/-- The C¹ densities with f > 0 and f' ≠ 0 on [0,1] are in the class. -/
theorem sloped_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (h1 : ∀ x ∈ Icc (0:ℝ) 1, deriv f x ≠ 0) (hm : (∫ x in (0:ℝ)..1, f x) = 1) : Sloped f := sorry

/-- The class is not empty. -/
example : Sloped fun x => 1/2 + x := sorry

theorem Sloped.h1 {f : ℝ → ℝ} (h : Sloped f) : H1Density f := sorry

instance {f : ℝ → ℝ} [h : Fact (Sloped f)] : IsProbabilityMeasure (densLaw f) := h.out.h1.prob

/-- `count` is one of the two extreme counts. -/
def IsExtreme (count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop :=
  (count = fun f _ X => loCount f X) ∨ count = fun f _ X => hiCount f X

/-- **Milestone M2.** The variance is at most of order n. -/
theorem variance_upper {f : ℝ → ℝ} (h : Sloped f) {count} (hc : IsExtreme count) :
    ∃ C : ℝ, ∀ n : ℕ, Var[count f n; sampleLaw f n] ≤ C * n := sorry

/-- **Main target (M4).** The variance has the exact order n, and the standardized count is normal
in the limit. -/
theorem count_normal {f : ℝ → ℝ} [Fact (Sloped f)] {count} (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := sorry

/-- The limit in elementary form. -/
theorem count_normal_cdf {f : ℝ → ℝ} (h : Sloped f) {count} (hc : IsExtreme count) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := sorry

/-- **Later part (M5).** One constant v > 0 for all C¹ densities of the class and both counts. -/
theorem count_clt : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, Sloped f → ContDiff ℝ 1 f → ∀ count, IsExtreme count →
    Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n] / n) atTop (𝓝 v) := sorry

/-! ## The problem on an interval, for a configuration of any size -/

/-- n times the loss on [a,b). The configuration w may have a size other than n. -/
def winCost (f : ℝ → ℝ) (n : ℕ) (w : Batch) (P : Bins) : ℝ := ∑ e ∈ P, binCost f n w e

/-- Limiting counts of the problem on [a,b). Both ends are knots. -/
def winCounts (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : Set ℕ :=
  {m | ∀ ε : ℝ, 0 < ε → ∃ P, PartOn a b P ∧
    (∀ Q, PartOn a b Q → winCost f n w P ≤ winCost f n w Q + ε) ∧ (occ w P).card = m}

def winLo (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := (sInf (winCounts f n a b w) : ℕ)
def winHi (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (w : Batch) : ℝ := (sSup (winCounts f n a b w) : ℕ)

/-- One of the two extreme counts of an interval. -/
def IsWin (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) : Prop := win = winLo ∨ win = winHi

theorem winLo_eq {f : ℝ → ℝ} (h : H1Density f) {n : ℕ} (hn : 0 < n) {X : Fin n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    winLo f n 0 1 (draw n X) = loCount f X ∧ winHi f n 0 1 (draw n X) = hiCount f X := sorry

theorem win_measurable {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) {a b : ℝ} (hab : a < b) :
    Measurable[countField (Ico a b)] (winLo f n a b) ∧
      Measurable[countField (Ico a b)] (winHi f n a b) := sorry

/-- τ cuts every problem on an interval that contains [c,d]. -/
def Splits (f : ℝ → ℝ) (n : ℕ) (w : Batch) (c d τ : ℝ) : Prop :=
  τ ∈ Ioo c d ∧ ∀ a b, 0 ≤ a → a ≤ c → d ≤ b → b ≤ 1 →
    winCounts f n a b w = winCounts f n a τ w + winCounts f n τ b w

/-- Both extreme counts are additive at a cut. -/
theorem Splits.add {f : ℝ → ℝ} (hf : Continuous f) {n : ℕ} (hn : 0 < n) {w : Batch}
    {a b c d τ : ℝ} (h : Splits f n w c d τ) (ha : 0 ≤ a) (hac : a ≤ c) (hdb : d ≤ b)
    (hb : b ≤ 1) {win} (hw : IsWin win) : win f n a b w = win f n a τ w + win f n τ b w := sorry

/-! ## Localization, Poisson model -/

/-- Compensated number of observations in [x,y), in units of n^(1/3). -/
def noise (f : ℝ → ℝ) (n : ℕ) (w : Batch) (x y : ℝ) : ℝ :=
  ((cnt w x y : ℝ) - n * ∫ t in x..y, f t) / (n:ℝ)^(1/3:ℝ)

/-- Outside [c,d] the path stays in a cone. -/
def Guard (f : ℝ → ℝ) (n : ℕ) (B c d : ℝ) (w : Batch) : Prop :=
  (∀ s, 0 ≤ s → s ≤ c → |noise f n w s c| ≤ B + (n:ℝ)^(1/3:ℝ)*(c - s)) ∧
  ∀ s, d ≤ s → s ≤ 1 → |noise f n w d s| ≤ B + (n:ℝ)^(1/3:ℝ)*(s - d)

/-- Lengths between b and 2b, in units of n^(-1/3). -/
def IsBlock (n : ℕ) (b c d : ℝ) : Prop :=
  0 ≤ c ∧ d ≤ 1 ∧ b ≤ (n:ℝ)^(1/3:ℝ)*(d - c) ∧ (n:ℝ)^(1/3:ℝ)*(d - c) ≤ 2*b

/-- **Lemma 4.** An event G and a position τ for each block. Both use the data in the block only.
With the guard, τ is a cut. It lies in the middle half of the block. -/
structure Cutter (f : ℝ → ℝ) (b B p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch)
    (τ : ℕ → ℝ → ℝ → Batch → ℝ) (n : ℕ) : Prop where
  event : ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d)
  likely : ∀ c d, IsBlock n b c d → p ≤ (poissonSample (densLaw f) n).real (G n c d)
  own : ∀ c d, IsBlock n b c d → ∀ w w' : Batch,
    (∀ S, MeasurableSet S → S ⊆ Ico c d → countIn S w' = countIn S w) → τ n c d w' = τ n c d w
  middle : ∀ c d, IsBlock n b c d → ∀ w ∈ G n c d,
    (3*c + d)/4 ≤ τ n c d w ∧ τ n c d w ≤ (c + 3*d)/4
  cut : ∀ c d, IsBlock n b c d → ∀ w ∈ G n c d, Guard f n B c d w → Splits f n w c d (τ n c d w)

theorem block_cut {f : ℝ → ℝ} (h : Sloped f) (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B) :
    ∃ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch) (τ : ℕ → ℝ → ℝ → Batch → ℝ), 0 < b ∧ 0 < p ∧
      ∀ᶠ n : ℕ in atTop, Cutter f b B p G τ n := sorry

/-- W has the counts of the Poisson sample with law μ and mean size n. -/
def HasCounts {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (W : Ω → Batch) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) : Prop :=
  Measurable[_, countField (Ico 0 1)] W ∧
    ∀ E, MeasurableSet[countField (Ico 0 1)] E → Q (W ⁻¹' E) = poissonSample μ n E

/-- **Lemma 5.** A row of k blocks. W has density f. W' has the same data in the row, and outside
the row a law ν whose mean path differs by at most D. With high probability one block of the row
has the same cut for W and for W'. -/
theorem run_prob {f : ℝ → ℝ} [Fact (Sloped f)] (hf : Continuous f) : ∃ B₀ : ℝ, 0 ≤ B₀ ∧
    ∀ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch) (τ : ℕ → ℝ → ℝ → Batch → ℝ), 0 < b → 0 < p →
    ∀ D : ℝ, ∃ C c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Cutter f b B₀ p G τ n →
      ∀ (k : ℕ) (y : ℕ → ℝ), (∀ j < k, IsBlock n b (y j) (y (j+1))) →
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν ≤ 2 • densLaw f →
        (∀ x ∈ Icc (0:ℝ) 1, |ν.real (Ico 0 x) - (densLaw f).real (Ico 0 x)| * (n:ℝ)^(2/3:ℝ) ≤ D) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (W W' : Ω → Batch), HasCounts Q W (densLaw f) n → HasCounts Q W' ν n →
        (∀ ω S, MeasurableSet S → S ⊆ Ico (y 0) (y k) → countIn S (W' ω) = countIn S (W ω)) →
        Q.real {ω | ∀ j < k, ¬ (W ω ∈ G n (y j) (y (j+1)) ∧ Guard f n B₀ (y j) (y (j+1)) (W ω) ∧
          Guard f n B₀ (y j) (y (j+1)) (W' ω))} ≤ C * Real.exp (-(c*√k)) := sorry

/-! ## Bounds for the variance -/

/-- **Proposition 8.** The count minus the sum over K windows has variance at most C K n^{2/3},
whatever the lengths of the windows are, if these are at least b n^{-1/3}. -/
theorem defect_variance {f : ℝ → ℝ} (h : Sloped f) : ∃ b C : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (z : ℕ → ℝ), 0 ≤ z 0 → z K ≤ 1 →
      (∀ a < K, b*(n:ℝ)^(-(1/3):ℝ) ≤ z (a+1) - z a) → ∀ win, IsWin win →
      Var[fun w => win f n (z 0) (z K) w - ∑ a ∈ Finset.range K, win f n (z a) (z (a+1)) w;
        poissonSample (densLaw f) n] ≤ C * K * (n:ℝ)^(2/3:ℝ) := sorry

/-- **Proposition 13.** The lower bound in the Poisson model. The part that is linear in the sample
size cannot explain the variance. -/
theorem variance_lower {f : ℝ → ℝ} (h : Sloped f) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ win, IsWin win → ∀ β : ℝ,
      c * n ≤ Var[fun w => win f n 0 1 w - β * w.1; poissonSample (densLaw f) n] := sorry

/-! ## The normal limit for fixed n, with the localization as a hypothesis -/

/-- **Lemma 14.** K independent regions fill the line. Y a uses the data in region a. The sum of the
Y a under n independent observations is close to a normal law. Its variance is V - ϱ², where V is
the Poisson variance and ϱ the covariance with the sample size. -/
theorem window_clt (μ : Measure ℝ) [IsProbabilityMeasure μ] {M c : ℝ} (hc : 0 < c)
    {K : ℕ → ℕ} (hK : ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(1/3:ℝ) ≤ K n ∧ (K n : ℝ) ≤ (n:ℝ)^(1/3:ℝ)/c)
    {A : ∀ n, Fin (K n) → Set ℝ} (hA : ∀ (n : ℕ) a, MeasurableSet (A n a))
    (hd : ∀ n, Pairwise fun a a' => Disjoint (A n a) (A n a')) (hu : ∀ n, ⋃ a, A n a = univ)
    (hm : ∀ (n : ℕ) a, c / K n ≤ μ.real (A n a) ∧ μ.real (A n a) ≤ 1 / (c * K n))
    {Y : ∀ n, Fin (K n) → Batch → ℝ}
    (hY : ∀ (n : ℕ) a, Measurable[countField (A n a)] (Y n a))
    (h0 : ∀ (n : ℕ) a, ∫ w, Y n a w ∂poissonSample μ n = 0)
    (h4 : ∀ (n : ℕ) a, Integrable (fun w => Y n a w ^ 4) (poissonSample μ n) ∧
      ∫ w, Y n a w ^ 4 ∂poissonSample μ n ≤ M * (n:ℝ)^(4/3:ℝ)) :
    let S (n : ℕ) (w : Batch) := ∑ a, Y n a w
    let σ (n : ℕ) := (Var[S n; poissonSample μ n] -
      cov[S n, fun w => (w.1 : ℝ); poissonSample μ n]^2 / n) / n
    (∀ t : ℝ, Tendsto (fun n : ℕ => charFun ((iidLaw μ n).map fun X => S n (draw n X) / √n) t -
      Complex.exp (-(σ n * t^2/2 : ℝ))) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => (∫ X, S n (draw n X) ∂iidLaw μ n) / √n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (∫ X, S n (draw n X)^2 ∂iidLaw μ n) / n - σ n) atTop (𝓝 0) := sorry

end OracleCount.CLT
```
