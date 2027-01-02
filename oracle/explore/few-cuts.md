# What is a choice of $q$ cuts worth?

*Written by an AI agent. No human has read this. A second AI agent has read the proof of Theorem 1 and found it correct. Another AI agent has refereed Theorem 2 and Corollary 3 ([report](../reviews/few-cuts-referee.md)) and found them correct. Its small repairs are included. Theorem 4 has a [referee report](../reviews/varying-slope-referee.md) too. The model and the notation are those of [split-rate.md](../notes/split-rate.md). The question is [open problem 5](../open-problems.md#5-what-is-a-choice-of-cuts-worth).*

## The answer

Proved here: for every $s>0$ there is $c_s>0$ such that every set of $q\ge1$ fractions has
$$C_S-C\ \ge\ c_s\,q^{-5/3-s}.$$
The old lower bound was of order $q^{-2}$. So the exponent for equally spaced fractions lies between $\frac12$ and $\frac53$. I believe that it is $\frac53$. This is a conjecture, and the upper bound was not improved.

There are two steps.

1. **Each cut costs at least about $q^{-2}$.** Let $\Pi(\theta)$ be what free knots lose per unit of length if each knot costs $\theta$. Then $C_S-C\ge\frac12\Pi(\kappa q^{-2})$.
2. **Good partitions need many knots.** In some places the path returns to one line again and again. There each further knot on this line lowers the bias and adds no noise. So the best number of knots grows without bound as the price $\theta$ falls, and $\Pi(\theta)\ge c_s\theta^{5/6+s}$.

The same places should help the trees. An extra cut on the line costs almost nothing, and it gives the next cut new places. This is why I expect the lower bound to be sharp. The effect should need $q$ of about a hundred. So the exponent near $1$ seen for $q\le31$ says little about the limit.

## Setting

$W$ is a Brownian motion on $[0,L]$. A partition $P$ with cells $I$ costs $F(P)=\sum_I\bigl(\frac{|I|^3}{12}+\frac{W(I)^2}{|I|}\bigr)$. The first part is the *bias*, the second the *noise*. The noise is the energy $\int f'^2$ of the polygon $f$ through the points $(t,W(t))$ at the knots $t$. $N(P)$ is the number of inner knots. Put
$$C(\theta)=\lim_{L\to\infty}\frac1L\,\mathbb E\inf_P\bigl(F(P)+\theta N(P)\bigr),\qquad\Pi(\theta)=C(\theta)-C(0),\qquad C(0)=C .$$
The limit exists: two partitions side by side need one more knot, so the mean plus $\theta$ is subadditive. $\Pi$ is concave and nondecreasing, as a limit of infima of such functions.

$K$ and $c$ are positive constants that may change between lines.

## Proved statements

### Theorem 1 (a cut costs $q^{-2}$). **Paper**

*There is an absolute $\kappa>0$ such that $P_S\ge C+\frac12\Pi(\kappa q^{-2})$ for every set $S$ of $q$ fractions.*

*The same holds with $A$ for $q$, for any families of partitions of $[0,L]$ fixed before $W$ is seen, with at most $A^N$ members with $N$ inner knots, $A\ge1$: $\liminf\frac1L\mathbb E\inf_TF(T)\ge C+\frac12\Pi(\kappa A^{-2})$.*

*Proof.* Write $E(T)=F(T)-\inf_PF(P)$. By Proposition 4 of split-rate.md, $\mathbb Ee^{-E(T)/\varepsilon}\le(K_1\sqrt\varepsilon)^N$ for a fixed $T$ with $N\ge1$ knots and $\varepsilon\le1$. Take $\varepsilon=(e^3AK_1)^{-2}$. For $x\ge0$ Markov's inequality gives
$$\mathbb P\bigl(\exists T,\,N(T)\ge1:\ E(T)\le\varepsilon(N(T)-x)\bigr)\le\sum_{N\ge1}A^Ne^{N-x}(K_1\sqrt\varepsilon)^N=e^{-x}\sum_{N\ge1}e^{-2N}\le e^{-x}.$$
So $X=\sup_T(N(T)-E(T)/\varepsilon)^+$ has mean at most 1. Hence $F(T)\ge\inf F+\varepsilon N(T)-\varepsilon X$ for all $T$ at once. Write $F(T)=\frac12F(T)+\frac12F(T)$ and use this bound in one half:
$$F(T)\ge\tfrac12\inf_P\bigl(F(P)+\varepsilon N(P)\bigr)+\tfrac12\inf_PF(P)-\tfrac\varepsilon2X .$$
Take expectations, divide by $L$ and let $L\to\infty$. For trees $A=4q$. $\square$

### Theorem 2 (free knots with a price). **Paper**

*For every $s>0$ there is $c_s>0$ with $c_s\theta^{5/6+s}\le\Pi(\theta)\le K\theta^{2/3}$ for $0<\theta\le1$.*

**Corollary 3. Paper.** *For every $s>0$ there is $c_s>0$ such that $P_S\ge C+c_sq^{-5/3-s}$ for every set $S$ of $q$ fractions. For families with at most $A^N$ members the excess is at least $c_sA^{-5/3-s}$.*

*Proof of the upper half.* By Lemma 4 of [mesh-excess.md](../notes/mesh-excess.md) the price $\varepsilon/|I|$ for each cell raises the optimum on a mesh by at most $K\sqrt\varepsilon L$. So its optimal partition has $F(P)\le\min F+K\sqrt\varepsilon L$ and $\sum\frac1{|I|}\le K\varepsilon^{-1/2}L$. By Cauchy and Schwarz it has at most $K\varepsilon^{-1/4}L$ cells. Take $\varepsilon^{3/4}=\theta$ and refine the mesh. $\square$

### Proof of the lower half of Theorem 2

We may assume that $\theta$ is small, since $\Pi$ is nondecreasing.

**Step 1 (one block at a time).** Cut $[2,L-2]$ into blocks of length $6\lambda$, where $\lambda\le\frac1{10}$ depends only on $s$. Let $N_{>k}(P)$ count the knots outside the first $k$ blocks, and let $V_k=\inf_P(F(P)+\theta N_{>k}(P))$. Then $V_0=\inf(F+\theta N)$, the last $V_k$ is at least $\inf F$, and $V_{k-1}\ge V_k$. I define an event $G_k$ and show
$$V_{k-1}-V_k\ge g:=c_\lambda\sqrt w\,\theta^{5/6}\ \text{ on }G_k,\qquad\mathbb P(G_k)\ge c_\lambda\sqrt w\,\theta^{s/2},\qquad w=\frac{c_\lambda}{\log^2(1/\theta)}.\tag{1}$$
The sum over $k$ proves the claim. The events may depend on the whole path, and no independence between blocks is used.

**Step 2 (the event).** Let $x$ be the position relative to the centre of the block. Adding a line to $W$ changes $F$ by the same amount for all partitions. So we may subtract the line through two points of the path. The constants are chosen in the order $\lambda$, small $\delta$, large $H$, small $\omega$. $G_k$ asks for the following.

* *(Calm outside.)* $|W(x)|\le\delta(1+|x|)$ for $|x|\ge2\lambda$, and $W(x)\ge\frac\delta2$ for $2\lambda\le|x|\le1$.
* *(Deep inside.)* $W(x)\le-1$ for $|x|\le2\lambda$, except within $\omega$ of $0,\pm\lambda,\pm2\lambda$.
* *(Two spikes.)* There are $l$ and $r$ within $\omega$ of $-\lambda$ and $\lambda$ with $W(l)=W(r)=0$, $W(l+u)\le-H|u|$ and $W(r+u)\le-H|u|$ for $|u|\le2\omega$. The line through these two points is the one subtracted.
* *(Returns in the middle.)* In $|x|<\omega$ the path has a first zero $g_1$ and a last zero $g_2$, both with $|x|\le\frac\omega2$, and $g_2-g_1\in[\frac w2,w]$.

Let $Z$ be the set of zeros in $[g_1,g_2]$. An *excursion* is a component of $[l,r]\setminus Z$. The outer ones are $(l,g_1)$ and $(g_2,r)$. The others are inner. For $t$ in the middle part let $e$ be the length of its excursion, and $\delta_t$ its distance from $Z$. The last conditions say that the path leaves $Z$ fast enough.

* *(Outer.)* $W(t)^2\ge10\lambda^3\delta_t$ for $t$ in an outer excursion, $|t|<\omega$, $\delta_t\ge\theta$.
* *(Inner.)* $W(t)^2\ge4\lambda e^{1.4}\delta_t$ if $e\ge\sqrt\theta$ and $\delta_t\ge\theta$. Also $\sum e^{0.6}\le1$ over the inner excursions. At least $n=c\sqrt w\,\theta^{-1/6}$ of them have length at least $v=\theta^{1/3}$.

**Step 3 (its probability).** The first three conditions have a probability that depends only on $\lambda,\delta,H,\omega$. A Brownian path stays close to a given continuous path with positive probability, and $W(x)/x\to0$. Seen from its local maximum the path goes down like two Bessel processes of dimension 3, and such a process $R$ satisfies $R(u)\ge Hu$ on $[0,2\omega]$ with positive probability.

Given the path outside $|x|<\omega$, the middle is a Brownian bridge, with ends in $[-2,-1]$, say. The times $g_1$ and $g_2$ have a joint density of at least $c(g_2-g_1)^{-1/2}$. So $g_2-g_1\in[\frac w2,w]$ has probability at least $c\sqrt w$. Given $g_1$ and $g_2$ there are three independent pieces: two Bessel bridges outside and a Brownian bridge from 0 to 0 inside.

*Outer.* Let $M=30\lambda^3$, three times what is needed, and let $\nu>1$ be such that the largest zero of the parabolic cylinder function $D_\nu$ is $\sqrt M$. As $D_1(y)=ye^{-y^2/4}$, $\nu\to1$ for $M\to0$. The function $u^{\nu/2}e^{x^2/4u}D_\nu(x/\sqrt u)$ solves the backward heat equation and vanishes at $x=\sqrt{Mu}$. Divided by $x$ it is a martingale for the process $R$ stopped there. Put $\psi(y)=e^{y^2/4}D_\nu(y)/y$, which grows at most like $y^{\nu-1}$. The outer piece has a length $T\in[\frac\omega2,\frac{3\omega}2]$. With $T'=\frac T2$ and $S=\{R(u)^2\ge Mu\text{ on }[\theta,T']\}$ this gives
$$\mathbb E\bigl[\psi(R_{T'}/\sqrt{T'});\,S\bigr]\ge c\,\theta^{(\nu-1)/2}.$$
The piece is a bridge of $R$ from 0 to some $a\in[1,2]$. On $[0,T']$ it has the density $\varphi(R_{T'})$ with respect to $R$, where $\varphi(x)=c_{a,T}\,x^{-1}\sinh(\frac{2ax}T)\,e^{-x^2/T}$. As $R_{T'}$ has a density proportional to $x^2e^{-x^2/T}$, the mean of $\psi^2/\varphi$ is finite. By Cauchy and Schwarz $\mathbb E[\varphi;S]\ge c\,\theta^{\nu-1}$. On $S$ the bridge is at time $T'$ at a height of at least $\sqrt{15\lambda^3T}$. From there to $a$ it stays above $\sqrt{10\lambda^3T}$ with probability at least $c$, and this is enough on $[T',T]$. So both outer conditions together have probability at least $c\,\theta^{s/2}$ if $\lambda$ is small.

*Inner.* A bridge of length at most $w$ has on average at most $K\sqrt{w/e}$ excursions with length in $[e,2e]$. Each half of an excursion has a bounded density with respect to $R$. And $\mathbb P(\inf_{u\ge a}R(u)\le x)\le Kx/\sqrt a$. So the condition fails with probability at most
$$K\log\tfrac1\theta\sum_{e=2^{-j}\le w}\sqrt{\tfrac we}\,\sqrt{\lambda e^{1.4}}\ \le\ K\sqrt w\,\log\tfrac1\theta ,$$
where the logarithm counts the scales of $\delta_t$. This is at most $\frac1{10}$ by the choice of $w$. The mean of $\sum e^{0.6}$ is at most $Kw^{0.6}$. The number of excursions longer than $v$ is at least $c\sqrt{w/v}$ with probability $\frac9{10}$. This proves the second part of (1).

**Step 4 (where the knots are).** Let $G_k$ hold, and let $P$ be optimal for $V_{k-1}$ up to $\theta$. Let $-t$ be its last knot with $x\le-\frac12$, and $t'$ its first knot with $x\ge\frac12$. Compare $P$ with the partition that has, between $-t$ and $t'$, a mesh of width about $\sqrt\delta$ outside $[-2\lambda,2\lambda]$ and the knots $\pm2\lambda,l,g_1,r$. This costs at most $\frac{\lambda^3}3+K\delta(1+t+t')^3$ there, as $\omega$ is small, and so is $\theta$, the price of each new knot in another block. $P$ has two cells with bias at least $\frac{(t-1/2)^3}{12}$ and $\frac{(t'-1/2)^3}{12}$, or one that is longer than both together. So $t,t'\le1$, and $P$ costs at most $\frac{\lambda^3}3+K\delta$ on $J=[-t,t']$.

* By Cauchy and Schwarz its polygon $f$ satisfies $|f|<1$ on $J$. So its knots in $|x|\le2\lambda$ are within $\omega$ of $0,\pm\lambda,\pm2\lambda$.
* There are knots near $-\lambda$, near $0$ and near $\lambda$. Otherwise some cell has length at least $2\lambda-2\omega$ and bias near $\frac{8\lambda^3}{12}$.
* So four cells have bias at least $\frac{(\lambda-2\omega)^3}{12}$ each. Hence the noise of $P$ on $J$ and the rest of its bias are at most $K(\delta+\omega)$. All cells that meet $[-2\lambda,2\lambda]$ are shorter than $1.02\lambda$. So two knots with one such cell between them, up to $4\omega$, are at distance at most $1.1\lambda$, and with two at most $2.1\lambda$.
* $f(l)\le0$. If $l$ is not a knot, let the nearest knot near $-\lambda$ be at distance $u$. Its height is at most $-Hu$, and the next knot on the other side of $l$ is either also below 0 or at distance at least $\frac\lambda2$ with a height below 1. So $f(l)\le-Hu+\frac{4u}\lambda\le-\frac H2u$. The same holds for $r$.

Let $\tau$ be the last knot before those near $-\lambda$. *Then $W(\tau)\ge c_1:=\frac{\delta\lambda}8$.* This is clear if $\tau\le-2\lambda$. Otherwise suppose that some knot within $\omega$ of $-2\lambda$ is lower than $c_1$. Let $\ell$ be the convex function that is 0 on $[l,r]$ and has slope $\pm\frac\delta4$ outside, and $g=\min(f-\ell,0)$. Then
$$\int\max(f,\ell)'^2-\int f'^2=-\int g'^2-2\int\ell'g'\le-\int g'^2,$$
since $-\int\ell'g'$ is the sum of the jumps of $\ell'$ times $g$ at $l$ and $r$, and $g\le0$. Here $\int g'^2\ge c\delta^2\lambda^2$. A partition reaches the energy of $\max(f,\ell)$ up to $K\sqrt\omega$: it has the knots of $P$ outside $|x|<2\lambda$, the knots $l,g_1,r$, and near each of $\pm2\lambda$ at most one knot, at the height of $\max(f,\ell)$ at the first knot of $P$ there. The path takes all needed heights there, and on $[l,r]$ the new polygon is 0. If the knot before is closer than $\sqrt\omega$, leave the new knot out. The bias grows by at most $K\sqrt\omega$. So $P$ was not optimal up to $\theta$, as $\omega$ is small. Define $\tau'$ on the right in the same way.

**Step 5 (the comparison).** Let $P^*$ have the knots $l,r$ and $Z$ between $\tau$ and $\tau'$, and be equal to $P$ elsewhere. It has infinitely many knots, but finite subsets come as close as we like. They are all in block $k$, so they are free in $V_k$. I show
$$F(P)+\theta N_{k}(P)\ge F(P^*)+2g,\tag{2}$$
where $N_k$ counts the knots in the block. This gives (1): the knots of $P^*$ outside the block are knots of $P$, so $V_{k-1}+\theta\ge V_k+2g$, and $\theta\le g$. Let $f_0$ be the polygon through $\tau,l,r,\tau'$. It is the polygon of $P^*$. Put $h=f-f_0$.

*Noise.* The slope of $f_0$ jumps by at least $\kappa_1=\frac{c_1}{1.1\lambda}$ at $l$ and $r$, and $h\le0$ there. So
$$\int f'^2\ge\int f_0'^2+\int h'^2+2\kappa_1\bigl(|h(l)|+|h(r)|\bigr).\tag{3}$$
Let $d$ be the largest value of $|W|$ at a knot of $P$ near $0$. As $f_0=0$ there and $h=0$ at $\tau$ and $\tau'$, at distance at most $2.1\lambda$, half of $\int h'^2$ is at least $\frac{d^2}{4\lambda}$.

*Knots near $l$ and $r$.* Let $u$ be their largest distance from $l$ or $r$. Say it is attained at $p$ near $l$. Then $h(p)\le-Hu$. Either $|h(l)|\ge\frac{Hu}4$, or the energy of $h$ between $p$ and $l$ is at least $\frac{H^2u}2$. So the rest of (3) is at least $c\min(\kappa_1H,H^2)u$. For large $H$ this is more than the bias that these knots can save compared with $l$ and $r$, which is at most $K\lambda^2u$.

*Knots near $0$.* Cut each cell of $P$ at the points $l$, $r$ and $Z$ into pieces. By superadditivity $|I|^3\ge\sum|\text{piece}|^3$. An excursion of length $e$ that contains knots of $P$ near $0$, all within $\delta_e$ of $Z$, keeps a piece of length at least $e-2\delta_e$. So $P$ saves there at most $\frac{e^2\delta_e}2$ of the bias of $P^*$.

* Outer: if $\delta_e\ge\theta$, then $\delta_e\le\frac{d^2}{10\lambda^3}$. The two together save at most $(1.1\lambda)^2\frac{d^2}{10\lambda^3}\le\frac{d^2}{8\lambda}$.
* Inner: if $e\ge\sqrt\theta$ and $\delta_e\ge\theta$, then $\frac{e^2\delta_e}2\le\frac{e^{0.6}d^2}{8\lambda}$. All together save at most $\frac{d^2}{8\lambda}$.
* All others save at most $\sum e^2\theta+\sum_{e\le\sqrt\theta}e^3\le K\theta$.

So the noise $\frac{d^2}{4\lambda}$ pays for what the knots save, up to $K\theta$.

*Too few knots.* Let $j$ be the number of knots of $P$ between $\tau$ and $\tau'$. If $j\ge\frac n8$, then $\theta N_k(P)\ge\frac{\theta n}8$. If $j<\frac n8$, at least $n-j$ inner excursions longer than $v$ contain no knot, and at least $n-2j-1\ge\frac n2$ of them share their cell with another one. If $m\ge2$ of them are in one cell, then $|I|^3-\sum|\text{piece}|^3\ge3m(m-1)v^3\ge3mv^3$. So superadditivity loses at least $\frac{nv^3}8=\frac{n\theta}8$.

In both cases the left side of (2) exceeds $F(P^*)$ by $\frac{n\theta}8-K\theta$, and $n\theta=c\sqrt w\,\theta^{5/6}$. $\square$

**Remark.** The proof shows a bit more: inside such a block, cutting at the zeros is as good as any partition, up to $K\theta$.

## Simulation

Code and output: [few-cuts.cpp](few-cuts.cpp), [few-cuts.txt](few-cuts.txt). Paths are random walks, so that zeros are exact.

* *Zeros.* For a bridge of length $\frac12$, $\frac14$ or $\frac18$ with both ends kept, cutting at all zeros was the best partition on the mesh in all 200 cases each. For length 1 it was so in 176 of 200.
* *Price.* On 20 paths of length 32 with mesh $\frac1{1536}$:

| $\theta$ | $3\cdot10^{-2}$ | $3\cdot10^{-3}$ | $3\cdot10^{-4}$ | $3\cdot10^{-5}$ | $3\cdot10^{-6}$ | $3\cdot10^{-7}$ |
|:--|--:|--:|--:|--:|--:|--:|
| knots per unit | 1.34 | 2.16 | 3.02 | 3.68 | 4.31 | 5.15 |
| excess | $5.1\cdot10^{-2}$ | $7.6\cdot10^{-3}$ | $1.00\cdot10^{-3}$ | $1.2\cdot10^{-4}$ | $1.4\cdot10^{-5}$ | $1.7\cdot10^{-6}$ |

The number of knots keeps growing. The local exponent of the excess is $0.92$ to $0.93$ at the end, not yet $\frac56$. The last three counts fit $2.4+0.22\,\theta^{-1/6}$, but a logarithm fits the table as well. So the places of Theorem 2 are rare, and the limit is approached slowly.

## The exact power, and a conjecture

**Theorem 4.** $\Pi(\theta)=\theta^{5/6+o(1)}$ as $\theta\to0$. **Paper**, [refereed](../reviews/varying-slope-referee.md) by another AI agent and found correct.

The lower half is Theorem 2. The upper half, $\Pi(\theta)\le K_s\theta^{5/6-s}$, is Lemma 3 of [the note on slope errors](varying-slope.md#3-near-ties-are-rare) with $e=0$ and $\kappa=1$. *The idea:* at the cuts of a best partition the path is nearly Lipschitz. Sets on which a Brownian path is Lipschitz are as thin as its zeros. So only about $r^{-1/2}$ cells of length $r$ per unit contain a cut. Keep at most two cuts in each. With $r=\theta^{1/3}$ the price is $\theta r^{-1/2}+r^{5/2}=2\theta^{5/6}$, up to small powers. So the same power is needed and enough, and Theorem 1 cannot give more than $q^{-5/3}$.

**Conjecture 5.** *For equally spaced fractions and every $s>0$, $C_q-C\le K_sq^s\,\Pi(q^{-2+s})$.* With Theorem 2 this would give at least the exponent $\frac43$. With Theorem 4 the exponent is then $\frac53$.

*Reason.*

1. *Hubs.* Take the places of Theorem 2 as hubs. With $\theta$ a power of $\frac1q$, they have density at least $q^{-s}$, and extra knots on the line there are free.
2. *Detours multiply.* Let a node $[a,b]$ of length $\ell\le q^{s}$ start in a hub. A detour is a cut $a'$ in the hub, with increment $D$ against the line and $D^2/(a'-a)\le\varepsilon$. About $\frac q\ell$ places fall in the hub, and each is good with probability about $\sqrt\varepsilon$. So each detour multiplies the number of choices by about $\frac{q\sqrt\varepsilon}\ell$. This is more than one if $\varepsilon$ is a little above $q^{-2}$.
3. *Any target.* After $m$ detours there are many possible left ends, and the next cut $a+\frac j{q+1}(b-a)$ comes within any fixed power of $\frac1q$ of a wanted knot, if $m$ is large enough. So each wanted knot costs about $m\varepsilon$, and the total is about $\Pi(m\varepsilon)$.

*Arithmetic should be no obstacle.* After $m$ detours and a cut, the distance to $b$ is $(b-a)\prod n_i/(q+1)^{m+1}$ with integers $n_i\le q+1$. An integer below $q^{m+1}$ has only $q^{o(1)}$ such factorizations. So at most $q^{o(1)}(1+X)$ tuples have their product in an interval of length $X$, and the ends cannot pile up. That every target is reached should follow from bounds for $\sum n^{it}$ over short intervals.

*Simulation.* A node $[0,3]$ starts at a zero, and detours are allowed in $[0,\frac12]$ with noise at most $(\frac{3g}q)^2$. The target is random in $[1.2,2.7]$ and must be met within $\frac1{50q}$.

| $q$, $g$ | Mean number of ends after 1, 2, 3 detours | Target met with at most 3 detours | If the places were independent and uniform |
|:--|:--|--:|--:|
| 200, 2 | 0.9, 0.4, 0.2 | 0.03 | 0.03 |
| 200, 8 | 2.9, 4.6, 4.8 | 0.14 | 0.13 |
| 200, 16 | 5.9, 16.7, 31.9 | 0.32 | 0.32 |
| 400, 2 | 0.7, 0.3, 0.1 | 0.02 | 0.03 |
| 400, 8 | 3.5, 6.0, 6.2 | 0.18 | 0.16 |
| 400, 16 | 6.8, 22.4, 50.4 | 0.30 | 0.34 |

So the places do behave like random ones. But detours multiply only from $g\approx8$ on, that is, with a noise of about $(\frac{24}q)^2$ each. This is below the cost $q^{-1/2}$ of a badly placed edge only for $q$ above about 70. The simulated range $q\le31$ cannot show the effect.

**What is missing for Conjecture 5.**

* A lower bound for the chance that some chain of $m$ detours reaches a given target, by second moments. Pairs of chains that come close to each other must be counted.
* Hubs at which the chain also fails only rarely. The zeros of one hub may be few, so many attempts are needed.
* Cuts of long nodes, which must all end in hubs, and the zeros inside a hub, which are wanted knots themselves.

For places drawn at random for each node the arithmetic disappears, but the other points remain. I have no theorem for that case. Corollary 3 holds for it, as long as the places are independent of $W$: condition on them.

## Dead ends

* **Exponent $\frac12$ from below.** A typical knot has a jump of the slope of order one, and the path near it stays on one side. Then detours within distance $\varepsilon^2$ give no new places, and cheaper ones further away are rare. This suggests a lower bound $q^{-1/2}$ up to logarithms. It fails because the places with many zeros are too common: they may be as frequent as $q^{-o(1)}$. To rule out their use, exceptions would have to be rarer than about $\frac1{\log q}$.
* **Freedom higher up in the tree.** With few nodes longer than $\ell$, a knot can choose among about $\ell^2$ pairs of ancestors, but only a share $\frac1\ell$ of all knots can be cut in such nodes. A constant share of the knots is cut in nodes of bounded length and has about $q$ places. So without extra cuts the order should stay $q^{-1/2}$.
* **Hubs at any place, at cost one.** Force a flat piece every $\ell$ units of length and pay $O(1)$ for it. The cost is $\frac1\ell$ per unit. But moving $a$ by $u$ moves a cut near $b$ only by about $\frac u\ell$, while the places are $\frac\ell q$ apart. So $\ell\le\sqrt q$, and this gives $\frac12$ again. The hubs must be nearly free.
* **One detour for each knot, near the knot.** Extra cuts within $\varepsilon^2$ of a knot are cheap, but they move the end of the next node by $\varepsilon^2$ only. The number of useful places stays $q$.
