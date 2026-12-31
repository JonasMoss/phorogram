# A little freedom helps greedy splitting and hurts CART

*Part of [Why CART fails and greedy splitting works](cart.md), which has the results in short.*

*By an AI agent. The orders in $\varepsilon$ are in Lean, the limits (1) and (2) are on paper. Another agent refereed the paper proof, found the theorem correct and one step of the proof incomplete, and the repairs that it gave are made below. That report was not kept. A third agent read the proof again before writing the Lean proof and found no error. No human has checked it. It uses no other draft.*

[Why trees fail](why-cart-fails.md) needs cuts near the ends of the bins. Here such cuts are forbidden: a bin may be cut only near its middle. The trees still differ, and in the same direction.

**In words.** Start from the tree that always cuts in the middle. It ignores the data and $f$. Now let every cut move a little, by at most a share $\varepsilon$ of the bin. The signal does not change to first order, since the middle is where it is largest. The noise does change, by order $\sqrt\varepsilon$, because Brownian motion is rough. So the freedom is only a freedom to choose the noise.

* Greedy splitting with known $f$ moves *every* cut to where the noise is smaller. It gains order $\sqrt\varepsilon$.
* The data tree moves the cut to where signal and noise together look largest. If the noise works against the signal, this makes the noise smaller. If it works with the signal, it makes it larger. A pruning that knows everything keeps cuts by the *size* of their noise, and that size does not tell which of the two cases one is in. So as long as the noise is smaller than the signal, helpful and harmful moves cancel. If the noise is larger than the signal, the move is harmful in both cases. So the net effect is a loss, also of order $\sqrt\varepsilon$.

So *the first bit of choice is worth something only if one knows $f$ when choosing the cut.* Knowing $f$ afterwards, for the pruning, does not make up for it.

## The theorem

**Model** as in [grow-and-prune.md](grow-and-prune.md): $S(x)=\frac{x^2}2+W(x)$ on $[0,l]$, a bin of length $r$ costs $\frac{r^3}{12}+\frac{(\Delta W)^2}r$. A cut changes the cost by $Z^2-a$, and at the middle $a=\frac{r^3}{16}$. The data see $(\sqrt a-Z)^2$. The noise $W(l)^2/l$ of the root is the same for all rules.

**Allowed cuts.** All fractions $p$ with $|p-\frac12|\le\varepsilon$.

* $D_\varepsilon(l)$: mean cost if each bin is cut at the largest $(\sqrt a-Z)^2$ and the tree is then pruned in the *best* way, with $f$ and $W$ known.
* $G_\varepsilon(l)$: mean cost if each bin is cut at the largest $a-Z^2$, and is final if that is not positive.

For $\varepsilon=0$ both cut at the middle.

**Theorem.** For every $l>0$ there are $d(l)>0$ and $g(l)>0$ with
$$\lim_{\varepsilon\to0}\frac{D_\varepsilon(l)-D_0(l)}{\sqrt\varepsilon}=d(l),\qquad \lim_{\varepsilon\to0}\frac{G_\varepsilon(l)-G_0(l)}{\sqrt\varepsilon}=-g(l).$$

They are explicit. Let $\kappa=\frac{2}{\sqrt\pi}$, the mean of the larger of two independent $|N(0,1)|$, and let $Z_v$ be independent $N(0,1)$ at the nodes $v$ of the middle tree, with $a_v=r_v^3/16$. Then
$$d(l)=4\kappa\,E\sum_{v\in T_*}|Z_v|\,1\{|Z_v|>\sqrt{a_v}\},\tag{1}$$
where $T_*$ is the set of cuts in the best pruning of the middle tree. With $T_0$ the cuts of the greedy middle tree (those with $Z^2<a$ at the cut and at all cuts above), $\phi$ the normal density and $u(r)$ the mean gain of the greedy middle tree below a bin of length $r$,
$$g(l)=4\kappa\,E\sum_{v\in T_0}|Z_v|\;+\;8\kappa\sum_v\Pr(v\text{ reached})\,\phi(\sqrt{a_v})\,u(r_v/2).\tag{2}$$

*Example.* Per length at $l=32$, $D_0=0.691$ with slope $+0.03$, and $G_0=0.692$ with slope $-2.04$. So the harm is small and the help is large, but the sign is not in doubt.

**What this does not say.** It is for windows that are small, and how small may depend on $l$. The same trees started from very long bins need the statement uniformly in $l$, which I expect but have not proved. For windows that are not small, such as the middle half, there are only simulations. Nothing is said about samples.

**What Lean proves** (**Lean**, [`window_cuts`](../lean/WindowCuts/Main.lean)). For every $l>0$ there are $c>0$, $C$ and $\varepsilon_0>0$ with
$$c\sqrt\varepsilon\le D_\varepsilon(l)-D_0(l)\le C\sqrt\varepsilon,\qquad c\sqrt\varepsilon\le G_0(l)-G_\varepsilon(l)\le C\sqrt\varepsilon\qquad(0<\varepsilon\le\varepsilon_0).$$
Here $D_\varepsilon$ is [`cartCost`](../lean/WindowCuts/Tail.lean) and $G_\varepsilon$ is [`greedyCost`](../lean/WindowCuts/Tail.lean), both with the noise of the root, and ties go to the leftmost cut. The means exist ([`costs_integrable`](../lean/WindowCuts/Main.lean)). An example is $l=1$ ([`unit_interval`](../lean/WindowCuts/Main.lean)).
Lean does not show that the limits exist, and it has no part of (1) and (2).

*Its proof is shorter than the one below.* Replace the nodes one at a time by nodes of the middle tree with fresh noise. For one node, fix the path outside the tent of (7). The noise at the cut $p$ is then $\kappa_p(m\xi+\alpha_p)$, where $\xi$ is a fresh standard normal variable, $\kappa_p-1$ and $m-1$ are small and $\alpha_p$ has mean square of order $\varepsilon l/r$.
A shift of $\xi$ by $\alpha$ changes the mean of an *even* bounded function only by order $\alpha^2$ ([`even_shift`](../lean/WindowCuts/Even.lean)). So one node changes the mean cost in the wrong direction by at most order $\varepsilon$, and all nodes down to a depth $K$ together by at most order $2^K\varepsilon$. At the root the change in the right direction is at least of order $E|\alpha_{1/2+\varepsilon}-\alpha_{1/2}|$, which is of order $\sqrt\varepsilon$.
Take $2^K$ to be a small multiple of $\varepsilon^{-1/2}$. What lies deeper costs at most order $4^{-K}$, which is of order $\varepsilon$.

## Numbers

[Code](../sim/window/window.cpp). Cost per length without the noise of the root, on $[0,32]$, differences on the same paths, standard errors of the differences at most $0.006$. The window is replaced by 65 points. For large windows this understates the differences: with 257 points and $\varepsilon=\frac14$ they are $+0.165$ and $-0.405$.

| $\varepsilon$ | data tree, best pruning | greedy, $f$ known |
|:--|--:|--:|
| 0 (middle) | 0.690 | 0.691 |
| $1/256$ | $+0.002$ | $-0.106$ |
| $1/64$ | $+0.008$ | $-0.190$ |
| $1/16$ | $+0.046$ | $-0.304$ |
| $1/8$ | $+0.075$ | $-0.356$ |
| $1/4$ (65 points in the middle half) | $+0.135$ | $-0.391$ |

A test of (1) and (2) on $[0,4]$ with 88,000 paths: difference per length divided by $\sqrt\varepsilon$.

| $\varepsilon$ | data tree | greedy |
|:--|--:|--:|
| $1/64$ | 0.164 (0.004) | $-1.059$ (0.003) |
| $1/256$ | 0.103 (0.004) | $-1.106$ (0.003) |
| $1/1024$ | 0.066 (0.003) | $-1.111$ (0.003) |
| limit from (1), (2), with the grid of the simulation | 0.029 | $-1.14$ |

For the data tree the values are close to a line in $\sqrt\varepsilon$, and the last two extrapolate to $0.029$. The grid lowers $\kappa$ by about 9%, and without it the limits are $0.032$ and $-1.25$. Beyond very small windows most of the harm is of the next order, about $+1.1\,\varepsilon$ here with 65 points, which the theorem does not cover.

## Proof

Fix $l$. All constants may depend on it. Name the nodes $v$ by left and right turns, $|v|$ is the depth. $r_v=2^{-|v|}l$ is the length and $t_v$ the middle of $v$ in the middle tree. All trees live on the same $W$. Superscripts $\varepsilon$ denote the tree with windows, and $0$ the middle tree. $Z^0_v$ are independent $N(0,1)$, as the Haar functions are orthogonal.

### Step 1. How the noise moves

**Displacements.** By induction the ends and the cut of node $v$ in the $\varepsilon$ tree differ from those in the middle tree by at most $Cl\varepsilon$ in absolute terms, as long as $\varepsilon|v|\le1$. (An error in the ends is averaged at the middle, and each new cut adds at most $2\varepsilon r_v$.) So with $k=|v|$
$$|Z^\varepsilon_v-Z^0_v|\le\Delta_v:=C\sqrt{\varepsilon2^k}\,Y_v,\tag{3}$$
where $Y_v\ge1$ is, up to a constant, one plus the oscillation of $W$ on windows of size $Cl\varepsilon$ around the two ends and the middle of $v$, divided by $\sqrt{l\varepsilon}$, plus a term $\sqrt{\varepsilon2^k}\,|W(v)|/\sqrt{r_v}$ from the change of lengths, which is smaller. Its moments are bounded, and this holds for $\varepsilon2^k\le c$. To be exact, the change of the length also changes the normalization, which adds $C\varepsilon2^k|Z_v^0|$ to $\Delta_v$. Below $|Z^0_v|\le C(2^{-3k/2}+\Delta_v)$, so this term is smaller than the others and we leave it out.

**The limit at fixed depth.** Let $s_v=\pm1$ be the direction in which the rule wants to move $Z$: for the data tree $s_v=\mathrm{sign}(Z^0_v-\sqrt{a_v})$, for greedy splitting $s_v=-\mathrm{sign}(Z^0_v)$. In the window $\sqrt a$ changes by $O(\varepsilon)$ and $Z$ by order $\sqrt\varepsilon$. So up to $o(\sqrt\varepsilon)$ the rule moves to the largest $s_vZ$. Zoom in at $t_v$: the processes $B_v(y)=\varepsilon^{-1/2}(W(t_v+\varepsilon y)-W(t_v))$, for $v$ up to a fixed depth, tend in law to two-sided Brownian motions that are independent of each other and of all $Z^0$. In the limit the window of $v$ is $[c_v-r_v,c_v+r_v]$ in the variable $y$, where its centre $c_v$ is the mean of the displacements of the two ends, and so depends only on nodes above $v$. The noise at the chosen cut satisfies
$$\frac{Z^\varepsilon_v-Z^0_v}{\sqrt\varepsilon}\ \Rightarrow\ \zeta_v=\frac2{\sqrt{r_v}}\Bigl(s_v\max_{|y-c_v|\le r_v}s_vB_v(y)-\tfrac12(\delta_v^-+\delta_v^+)\Bigr),\tag{4}$$
where $\delta_v^\pm$ are the values of $B$ at the cuts that made the two ends of $v$ (zero at the ends of the root).

**Its mean.** Write the maximum as $s_vB_v(c_v)+\max_{|y|\le r_v}s_v(B_v(c_v+y)-B_v(c_v))$. Given $c_v$ and all $Z^0$, the first term has mean zero, and the second is the maximum of a two-sided Brownian motion, with mean $\kappa\sqrt{r_v}$. So
$$E[\zeta_v\mid Z^0]=2\kappa s_v-\frac1{\sqrt{r_v}}E[\delta_v^-+\delta_v^+\mid Z^0],\tag{5}$$
and in the same way $E[\delta_u\mid Z^0]=\kappa\sqrt{r_u}\,s_u$ for a node $u$. *It depends on $Z^0_u$ alone,* and the nodes $u$ that made the ends of $v$ are above $v$.

### Step 2. The data tree

Let $K_\varepsilon$ be the cost of the best pruning and $T_\varepsilon$ its set of cuts. The cost of a pruning $T$ is $c^\varepsilon(T)=\sum_{\text{final}}\frac{r^3}{12}+\sum_{v\in T}(Z^\varepsilon_v)^2$, without the noise of the root.

**Cut off the depth.** Let $k_1=\lfloor\frac13\log_2\frac1\varepsilon\rfloor$. Forbidding cuts at depth $k_1$ and below costs at most $C4^{-k_1}\le C\varepsilon^{2/3}=o(\sqrt\varepsilon)$, the bias that is left there. So let $T_\varepsilon$ be the best pruning with cuts in depth less than $k_1$. There $\varepsilon2^k\le\varepsilon^{2/3}$.

**Lower bound.** Since $T_\varepsilon$ is also a pruning of the middle tree,
$$K_\varepsilon-K_0\ge c^\varepsilon(T_\varepsilon)-c^0(T_\varepsilon)-C\varepsilon^{2/3}\ge\sum_{v\in T_\varepsilon}\bigl((Z^\varepsilon_v)^2-(Z^0_v)^2\bigr)-C\varepsilon^{2/3} .\tag{6}$$
The bias of the final bins changes by at most $C\varepsilon$: the ends move by $C\varepsilon$, and $\sum\varepsilon r_v^2\le C\varepsilon$ over a partition.

**Deep nodes.** If $v\in T_\varepsilon$ then $(Z_v^\varepsilon)^2\le Cr_v^3$, or else it would be better to stop at $v$. So $|Z^0_v|\le C2^{-3k/2}+\Delta_v$. Here $\Delta_v$ is a function of the oscillations near three points and of $W(v)$. Given these, $Z^0_v$ still has a bounded density. Let $\tilde\eta$ be the normalized Haar function of $v$, set to zero within $Cl\varepsilon$ of the ends and the middle of $v$, $\rho=\|\tilde\eta\|=1-O(\varepsilon2^k)$, $\xi=\rho^{-1}\int\tilde\eta\,dW$ and $h=\rho^{-1}\int\tilde\eta$. Then
$$W=\xi h+W',\qquad \xi\sim N(0,1)\text{ independent of }W'.\tag{7}$$
The *tent* $h$ is zero at both ends of $v$ and constant near the ends and the middle. So the oscillations and $W(v)$ are functions of $W'$, and $Z_v^0=m\xi+A$ with $m$ near one and $A$ a function of $W'$. So
$$E\bigl[|(Z^\varepsilon_v)^2-(Z^0_v)^2|;v\in T_\varepsilon\bigr]\le E\bigl[\Delta_v(C2^{-3k/2}+\Delta_v)\,;\,|Z_v^0|\le C2^{-3k/2}+\Delta_v\bigr]\le C\sqrt{\varepsilon2^k}\bigl(2^{-3k/2}+\sqrt{\varepsilon2^k}\bigr)^2 .$$
Summed over the $2^k$ nodes of depth $k$ this is at most
$$C\sqrt\varepsilon\,\bigl(2^{-3k/2}+\varepsilon\,2^{5k/2}\bigr).$$
For $k<k_1$ the second term is at most $\varepsilon^{1/6}$, and the sum over $k$ is geometric. So the nodes with $d\le|v|<k_1$ contribute at most $C\sqrt\varepsilon\,(2^{-3d/2}+\varepsilon^{1/6})$ to (6).

**Nodes of depth less than $d$.** A node is cut in the best pruning if $(Z_v)^2+K(v_1)+K(v_2)<\frac{r_v^3}{12}$ there and at all nodes above, where $K(v_i)$ are the best costs of its two parts. For $\varepsilon\to0$ these costs converge to those of the middle tree: up to $C4^{-d'}$ they depend on finitely many continuous quantities. Equality has probability zero, since $Z_v^0$ is independent of the parts and has a density. So $1\{v\in T_\varepsilon\}\to1\{v\in T_*\}$ in probability. With (4) and the moments of (3)
$$\frac1{\sqrt\varepsilon}E\bigl[(Z^\varepsilon_v)^2-(Z^0_v)^2;v\in T_\varepsilon\bigr]\to E\bigl[2Z^0_v\zeta_v;v\in T_*\bigr].$$

**The symmetry.** $T_*$ is a function of the squares $(Z^0_u)^2$ alone. By (5) and since $Z^0_v$ is symmetric and independent of all $Z_u^0$ with $u\ne v$,
$$E[Z^0_v\,\delta_v^\pm;v\in T_*]=\kappa\sqrt{r_u}\,E[Z^0_vs_u;v\in T_*]=0 .$$
So the ends of a bin do not matter, only its own cut:
$$E[2Z^0_v\zeta_v;v\in T_*]=4\kappa\,E[Z^0_v\,\mathrm{sign}(Z^0_v-\sqrt{a_v});v\in T_*].$$
For $|Z|<\sqrt a$ the integrand is $-Z$, which has mean zero by symmetry. For $|Z|>\sqrt a$ it is $|Z|$. This gives $4\kappa E[|Z^0_v|;|Z^0_v|>\sqrt{a_v},v\in T_*]$. Let $\varepsilon\to0$ and then $d\to\infty$. This gives $\liminf\ge d(l)$ with (1).

**Upper bound.** $T_*$, cut off at depth $k_1$, is also a pruning of the $\varepsilon$ tree. So $K_\varepsilon-K_0\le\sum_{v\in T_*,|v|<k_1}((Z_v^\varepsilon)^2-(Z_v^0)^2)+C\varepsilon^{2/3}$. On $T_*$ $|Z^0_v|\le C2^{-3k/2}$, and the same two estimates give $\limsup\le d(l)$.

**It is positive.** At the root $\sqrt a<|Z|$ means $Z^2>\frac{l^3}{16}$. The root is cut if $Z^2+K(v_1)+K(v_2)<\frac{l^3}{12}$. The parts are cheaper than their bias $\frac{l^3}{96}$ each if they are cut with small noise, and $\frac{l^3}{12}-2\frac{l^3}{96}=\frac{l^3}{16}$. So with positive probability a cut with $Z^2$ slightly above $a$ is worth keeping for the sake of the cuts below it. $\square$

### Step 3. The greedy tree

A greedy cut lowers the cost. So stopping at depth $k_1$ raises $G_\varepsilon$ and $G_0$ by at most the bias that is left, $C\varepsilon^{2/3}$. Now compare the two trees up to depth $k_1$.

**The rule at a node.** In the limit $v$ is cut in the $\varepsilon$ tree if $|Z^0_v|<\sqrt{a_v}-\sqrt\varepsilon\,\mathrm{sign}(Z^0_v)\zeta_v$, where by (4) with $\sigma=\mathrm{sign}(Z^0_v)$, $s_v=-\sigma$,
$$-\sigma\zeta_v=\frac2{\sqrt{r_v}}\Bigl(\max_{|y-c_v|\le r_v}(-\sigma B_v(y))+\tfrac\sigma2(\delta_v^-+\delta_v^+)\Bigr).$$
Its mean given $|Z^0_v|$ and all other $Z^0$ is $2\kappa$, as $\sigma$ is an independent fair sign. (By symmetry of $Z^0_v$ and independence of the $\delta$ from $Z^0_v$.)

**Change of the cost.** Let $\Gamma_v$ be the gain of the whole greedy tree from $v$ down, its own cut included. Then exactly
$$\text{cost}^\varepsilon-\text{cost}^0=\sum_{v\text{ cut in both}}\bigl((Z^\varepsilon_v)^2-(Z^0_v)^2\bigr)-\sum_{v\text{ cut in }\varepsilon\text{ only}}\Gamma^\varepsilon_v+\sum_{v\text{ cut in }0\text{ only}}\Gamma^0_v+O(\varepsilon),$$
where the last two sums are over nodes that are reached in both trees, and $O(\varepsilon)$ is the change of the bias on the common part. No node is counted twice. For a node of depth less than $d$:

* If $v$ is cut in both trees the noise changes by $2Z_v^0\zeta_v\sqrt\varepsilon=-2|Z_v^0|(-\sigma\zeta_v)\sqrt\varepsilon$, with mean $-4\kappa|Z^0_v|\sqrt\varepsilon$.
* If $|Z_v^0|$ is between the two thresholds, $v$ is cut in one tree only. Its own gain is $a_v-Z_v^2=O(\sqrt\varepsilon)$ and does not matter, as the event has probability $O(\sqrt\varepsilon)$. What changes is the gain of the cuts below $v$. $|Z^0_v|$ has density $2\phi$, so the mean change is $-2\phi(\sqrt{a_v})\cdot2\kappa\sqrt\varepsilon\cdot2u(\frac{r_v}2)$. Here the gain below $v$ and the event that $v$ is reached are functions of the squares of the other $Z^0$, so $\sigma$ still averages out the $\delta$.

**Proof of the second item.** The event has width $\sqrt\varepsilon$, and convergence in law says nothing at this scale. Use (7) at $v$.

(i) $h=0$ outside $v$ and near its ends. So whether $v$ is reached, in either tree, and its displaced ends and window are functions of $W'$ alone.

(ii) $h$ is constant on the window. So at each allowed cut $x$ of $v$, $Z_x=m_x\xi+A_x$ with $m_x=1+O(\varepsilon)$ and $A_x$ a function of $W'$. The middle tree cuts if $|m_0\xi+A_0|<\sqrt{a_v}$, and the $\varepsilon$ tree if $|m_x\xi+A_x|<\sqrt{a_x}$ for some $x$. Given $W'$ these are explicit sets of $\xi$. Their ends near $\pm\sqrt{a_v}$ differ by $\sqrt\varepsilon\lambda_\pm+O(\varepsilon(1+|W(v)|))$ with
$$\lambda_\pm\to\frac2{\sqrt{r_v}}\Bigl(\max_{|y-c_v|\le r_v}(\mp B_v(y))\pm\tfrac12(\delta_v^-+\delta_v^+)\Bigr).$$
So given $W'$ the probability of a cut in the $\varepsilon$ tree only, minus that of a cut in the middle tree only, is $\sqrt\varepsilon\,\phi(\sqrt{a_v})(\lambda_++\lambda_-)+O(\varepsilon)$. In the sum the $\delta$ cancel for every path, and its mean is $4\kappa$.

(iii) On each half of $v$ the tent $h$ is linear except near the windows. So the $Z_w^0$ below $v$ depend on $\xi$ only by $O(\varepsilon)$, and they are asymptotically independent of the local increments. The gain below $v$ is at most $Cr_v^3$ and converges to that of the middle tree, with mean $2u(\frac{r_v}2)$. The product of the means is $8\kappa\sqrt\varepsilon\,\phi(\sqrt{a_v})u(\frac{r_v}2)$, as claimed.

So the nodes up to depth $d$ give (2) up to depth $d$.

**Deep nodes.** If $v$ is cut in one of the trees then $|Z_v|\le\sqrt{a_v}(1+C\varepsilon2^k)$ there, so the change of the noise is bounded as in Step 2. If it is cut in one tree only, then $|Z^0_v|$ is within $\Delta_v+C\varepsilon2^k\sqrt{a_v}$ of $\sqrt{a_v}$, by (7) with probability at most $C\sqrt{\varepsilon2^k}$ and at a cost of at most $Cr_v^3$. The sum over $2^k$ nodes is $C\sqrt\varepsilon\,2^{-3k/2}$. $\square$

## Remarks

* **Why pruning cannot undo it.** The best pruning keeps a cut by the size of its noise. To use the good half of the moves it would have to see their direction before the cut is made.
* **A blind choice in the window** has first-order effect zero under the best pruning, by the same proof: $s_v$ is then independent of the noise. So the data tree is worse than a tree that ignores the data, for small windows.
* **Limits.** This is a first-order argument around the middle. The simulated harm grows on to the middle half. There, at $l=32$ with 65 points and without the noise of the root, the best pruning has $0.825$, and equal bins of the best width $0.794$.

**Open.** The same uniformly in $l$. The middle half, or any fixed window. Samples.
