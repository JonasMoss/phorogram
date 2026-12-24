# How fast a finer set of split fractions approaches free knots

*By an AI agent. Theorem 1 and Corollary 2 are in Lean: `counting_bound`, `fraction_price`, `fraction_profile` and `fraction_liminf` in [CountGap](../lean/CountGap.lean). Theorem 3 is on paper. One referee, also an AI agent, has read the first version and found every proved statement correct ([report](../reviews/split-rate-referee.md)). Its repairs are included. Step 4 and the choice of the top cell in step 1 are new since then. They are simpler, and Lean has checked them. No human has checked the note. Notation as in [split-constants.md](split-constants.md) and [brownian-constant.md](brownian-constant.md).* The two steps of the lower bound that are easy to get wrong are tested in [check_lower.py](../sim/splitconst/check_lower.py).

## 1. Results

$W$ is a Brownian motion on $[0,L]$. A partition $P$ with cells $I$ costs $F(P)=\sum_I\bigl(\frac{|I|^3}{12}+\frac{W(I)^2}{|I|}\bigr)$, and $\frac1L\mathbb E\inf_PF(P)\to C$ over all finite partitions. $K,\kappa$ without further mention are absolute constants that may change between lines.

**Theorem 1 (counting bound).** There is an absolute $\kappa>0$ such that the following holds. Let $A\ge1$, and for each $L$ let $\mathcal T_L$ be a family of partitions of $[0,L]$, fixed before $W$ is seen, with at most $A^N$ members that have $N$ inner knots, for each $N\ge1$. Then
$$\liminf_{L\to\infty}\frac1L\,\mathbb E\inf_{T\in\mathcal T_L}F(T)\ \ge\ C+\frac\kappa{A^2}.$$
The constant is tiny: the proof gives about $10^{-18}$. So the content is the power of $A$. The version in Lean holds for every $L\ge1$, with the lower bound $(C+\frac\kappa{A^2})L-K$ for the mean of the infimum and absolute $\kappa>0$ and $K$.

**Corollary 2.** For every set $S$ of $q$ split fractions the profile satisfies $P_S\ge C+\kappa/q^2$, with a new absolute $\kappa>0$. So $C_S\ge C+\kappa/q^2$ if $P_S$ is constant, and in all cases
$$\liminf_n n^{2/3}\,\mathbb EL_n^*\ge\Bigl(C+\frac\kappa{q^2}\Bigr)\int_0^1(f|f'|)^{2/3}\qquad\text{for every fixed }f\in H^1[0,1].$$

*Proof.* A tree with $N$ cuts is a binary tree with $N$ inner nodes, of which there are at most $4^N$, with a label from $S$ at each. So $A=4q$. The second claim is (1) of split-constants.md. $\square$

The first bound in Lean was $\kappa(q+1)^{-10}$. The same proof covers menus that depend on the node, on $L$ or on the path of cuts that led to the node, as long as each node offers at most $q$ choices fixed in advance. It also covers $q$ patterns that cut a cell into any number of pieces: plane trees with $N+1$ leaves and no node with a single child number at most $6^N$, so $A=6q$. All these statements are for the Brownian model. The passage to samples is proved only for sets $S$ of fractions.

**Theorem 3 (upper bound).** Let $\delta\le\frac14$ be the largest gap between neighbours in $S\cup\{0,1\}$. Then
$$P_S\le C+K\Bigl(\delta\log\frac2\delta\Bigr)^{1/4}.$$

For $q\ge2$ equally spaced fractions $\frac j{q+1}$ the group of split-constants.md contains $\log(q+1)$ and $\log\frac{q+1}q$, so also $\log q$. The ratio of $\log q$ and $\log(q+1)$ is irrational, so the group is dense and $P_S=C_S$ is constant. The two theorems give
$$\frac\kappa{q^2}\le C_S-C\le K\Bigl(\frac{\log q}q\Bigr)^{1/4},\qquad q\ge3 .$$
So the price of a finite menu is a power of $q$, up to the logarithm. The simulation has local exponents between $0.8$ and $1$ for $5\le q\le31$. Section 4 says why this need not be the limit.

## 2. Proof of Theorem 1

**Proposition 4 (one fixed partition).** There is an absolute $K_1$ such that for every fixed partition $T$ of $[0,L]$ with $N\ge1$ inner knots, and every $0<\varepsilon\le1$,
$$\mathbb E\exp\Bigl(-\frac1\varepsilon\bigl(F(T)-\inf_PF(P)\bigr)\Bigr)\le(K_1\sqrt\varepsilon)^N .$$

*Proposition 4 implies Theorem 1.* Let $E(T)=F(T)-\inf F$. Put $\varepsilon=(e^3AK_1)^{-2}$, where $K_1\ge1$, and $\eta=\frac\varepsilon6$. If $T$ has at most $\frac L6$ cells, then $F(T)\ge\frac{L^3}{12(L/6)^2}=3L$, by convexity. By cutting $[0,L]$ into long blocks and the law of large numbers, $\inf F\le(C+1)L\le2L$ with probability tending to 1. Then these $T$ have $E(T)\ge L>\eta L$. The others have $N+1>\frac L6$. By Markov's inequality and Proposition 4
$$\mathbb P\bigl(\exists T\in\mathcal T_L,\ N>\tfrac L6-1:\ E(T)\le\eta L\bigr)\le\sum_{N>L/6-1}A^Ne^{\eta L/\varepsilon}(K_1\sqrt\varepsilon)^N\le\sum_{N>L/6-1}e^{N+1}e^{-3N}\to0,$$
since $\frac{\eta L}\varepsilon=\frac L6<N+1$. The partition without inner knots is among those with few cells. So $\inf_TE(T)\ge\eta L$ with probability tending to 1. $E\ge0$ always, so $\mathbb E\inf_TF(T)\ge\mathbb E\inf F+(1-o(1))\eta L$. $\square$

**Proof of Proposition 4.** Let $h_1,\dots,h_{N+1}$ be the lengths of the cells of $T$. The path is determined by two independent parts: the increments of $W$ over the cells, and the bridges inside the cells, which are independent of one another. I bound $E(T)$ from below by removing knots, which uses only the increments, and by adding knots, which uses only the bridges.

**Step 1: a merge tree.** Put $\hat h_i=h_i\varepsilon^{-1/3}$ and $x_i=\log^+\hat h_i$. A block is a set of consecutive cells. For each block of at least two cells choose its *top* $c$: a cell with the largest value of $\frac15x_c+\log d_c$, where $d_c$ is the position of $c$ in the block, counted from the nearer end, starting at 1. So the top is long, or near the middle. The rest are a left block $A$ and a right block $D$, one of which may be empty. Merge $A$ and $D$ into single cells recursively. Then merge the shorter of the two with $c$, and then the longer one with the result. Starting from the block of all cells this removes the $N$ knots one by one. Let $w$ run over these $N$ merges.

At a merge $w$ two adjacent intervals of lengths $a,b$ with standardized increments $Z_a,Z_b$ become one. As in Proposition 1 of split-constants.md the noise falls by $Y_w^2$ and the bias grows by $b_w=\frac{ab(a+b)}4$, where $Y_w$ is standard normal and independent of the increment of the merged interval. So $(Y_w)_w$ are independent standard normals. They are an orthonormal system in the increments.

Let $\ell_v$ be the length of the block $v$ at which $w$ happens, and $\ell$ the length of the side ($A$ or $D$) that is merged. Put $\beta_w=\ell\,\ell_v^2$. Then $b_w\le\frac14\beta_w$. Let
$$u_w=\min\Bigl(1,\frac\varepsilon{\beta_w}\Bigr).$$

*$u$ does not increase from a merge to a later one that contains it.* Say $w'$ happened inside $w$, that is, inside the interval that $w$ creates. If $w'$ is inside the side merged by $w$, then $\beta_{w'}\le\ell^3\le\beta_w$. If $w$ is the second merge at $v$, then $w'$ can also be the first one, with a shorter side and the same $\ell_v$, or be inside the shorter side. In both cases $\beta_{w'}\le\beta_w$.

So for every $t\in(0,1]$ the merges with $u_w\ge t$ can be carried out without the others. They give a partition with cost $F(T)-\sum_{u_w\ge t}(Y_w^2-b_w)\ge\inf F$. Integrate over $t$:
$$E(T)\ge\sum_wu_w(Y_w^2-b_w).\tag{1}$$

**Step 2: adding a knot in each cell.** In a cell of length $h$ let $z$ be a zero of its bridge, at distance $z$ from its left end. A knot there leaves the noise unchanged, since the chord passes through this point, and lowers the bias by $\frac{z(h-z)h}4\ge\frac{h^2}8\min(z,h-z)$. Let $\zeta_i$ be the supremum of $\min(z,h_i-z)$ over the zeros of the bridge in cell $i$. The cells can be treated separately, so
$$E(T)\ge\sum_i\frac{h_i^2}8\zeta_i.\tag{2}$$
For a bridge on $[0,1]$ the probability of no zero in $[s,1-s]$ is $\frac2\pi\arcsin\frac s{1-s}\le2s$ for $s\le\frac12$, by the formula for $p(s,t)$ in section 2 of brownian-constant.md. So $\mathbb P(\zeta_i\le s)\le\frac{2s}{h_i}$ for all $s>0$.

**Step 3: the two together.** Add half of (1) to half of (2). The two sums are independent, and so are the terms in each.
$$\mathbb Ee^{-E(T)/\varepsilon}\le\prod_w\mathbb E\exp\Bigl(-\frac{u_w}{2\varepsilon}(Y_w^2-b_w)\Bigr)\prod_i\mathbb E\exp\Bigl(-\frac{h_i^2}{16\varepsilon}\zeta_i\Bigr).$$
In the first product $\frac{u_wb_w}{2\varepsilon}\le\frac18$, so a factor is at most $e^{1/8}(1+\frac{u_w}\varepsilon)^{-1/2}\le e^{1/8}\sqrt{\max(\varepsilon,\beta_w)}$. In the second, $\mathbb Ee^{-\theta\zeta}=\int_0^\infty\theta e^{-\theta s}\,\mathbb P(\zeta\le s)\,ds\le\frac2{\theta h}$ gives at most $\min\bigl(1,\frac{32\varepsilon}{h_i^3}\bigr)$. In the units of step 1, with $\hat\beta_w=\beta_w/\varepsilon=\hat\ell\,\hat\ell_v^2$,
$$\mathbb Ee^{-E(T)/\varepsilon}\le K^{N+1}\varepsilon^{N/2}\exp\Bigl(\sum_w\tfrac12\log^+\hat\beta_w-3\sum_ix_i\Bigr).\tag{3}$$

**Step 4: the exponent in (3) is at most $13(N+1)$.** For a block $v$ of $n$ cells with length $\ell_v$ let $\Sigma_v$ be the sum of $\frac12\log^+\hat\beta_w$ over the merges inside $v$. I show by induction on $n$ that
$$\Sigma_v+\tfrac12\log^+\hat\ell_v+15\log(n+1)\le\sum_{i\in v}(3x_i+13).\tag{4}$$
The block of all cells then gives the claim.

Let $c$ be the top, with $a$ cells to its left and $b$ to its right, $a+1+b=n$. The merge of the side $A$ costs $\frac12\log^+\hat\beta_w\le\frac12\log^+\hat\ell_A+\log^+\hat\ell_v$. The first term is the one that (4) for $A$ pays for. The same holds for $D$. An empty side costs nothing. So (4) for $v$ follows from (4) for $A$ and $D$ and
$$\tfrac52\log^+\hat\ell_v+15\log(n+1)\le3x_c+13+15\log(a+1)+15\log(b+1).\tag{5}$$
With $a=b=0$ it also implies (4) for a single cell. To prove (5), put $y=\log d_c$. By the choice of $c$

* $x_j\le x_c+5y$ for all cells $j$ of $v$, as $d_j\ge1$. So $\log^+\hat\ell_v\le x_c+5y+\log n$.
* $\log\frac n2\le\frac15x_c+y$, since a cell in the middle has $d_j\ge\frac n2$ and $x_j\ge0$.

One of $a+1$, $b+1$ is $d_c$. The other one is at least $\frac{n+1}2$, as the two add up to $n+1$. So the right side of (5) is at least $3x_c+13+15y+15\log(n+1)-15\log2$. The left side is at most
$$\tfrac52x_c+\tfrac{25}2y+\tfrac52\log n+15\log(n+1)\le3x_c+15y+\tfrac52\log2+15\log(n+1),$$
and $\frac{35}2\log2<13$. This proves (5). In (3) this leaves $K^{N+1}\le K^{2N}$, since $N\ge1$. $\square$

*What is different in Lean.* The path lives on a mesh, and real knots are reached by rounding. In step 2 the arcsine law is replaced by an argument with cyclic shifts: the steps of the bridge on $n$ points are exchangeable, and among the $n$ cyclic shifts of a path at most $2d$ are positive at all distances at least $d$ from the ends, since two such shifts are at distance less than $d$. So the bridge has no sign change at distance $d$ or more from the ends with probability at most $\frac{4d}n$. The term $(\inf F-2L)^+$ is bounded in mean by a constant, through the variance of a sum of squares.

*Tests.* On 300 random paths and partitions, with free optima on a mesh by dynamic programming, (1) and a mesh version of (2) hold and the weights are monotone. The quotient $\bigl(\sum_w\frac12\log^+\hat\beta_w-3\sum x_i\bigr)/(N+1)$ was at most $2.26$ in my runs, and $2.36$ for $2^{15}-1$ equal cells with $x_i=0$. For the earlier choice of the top the referee found the same $2.36$ and nothing larger. The referee also simulated Proposition 4 for 49 choices of cells and $\varepsilon$. The $N$-th root of the mean was at most $0.75\sqrt\varepsilon$, and between $0.66\sqrt\varepsilon$ and $0.75\sqrt\varepsilon$ for cells of length $\varepsilon^{1/3}$. So $\sqrt\varepsilon$ per knot is sharp for one fixed partition.

## 3. Proof of Theorem 3

Let $\Lambda=\log\frac2\delta$, $\ell\ge1$ a length to be chosen, and $L$ large. It is enough to treat small $\delta$: for $\delta\le\frac14$ one can always cut within $\frac14$ of the middle, down to lengths of order one, and this has bounded cost per unit length.

**Blocks.** While a node is longer than $4\ell$, cut it at the fraction nearest to $\frac12$. It lies in $[\frac14,\frac34]$. This ends with blocks of lengths in $[\ell,4\ell]$ that do not depend on $W$. For a block of length $T$ the mean of the free optimum with both ends forced is at most $CT+K$ (brownian-constant.md, section 1). So the forced ends cost at most $\frac K\ell$ per unit length.

**A good partition of a block.** Let $P_0$ be the optimal partition of the block with knots in a fine finite mesh that contains the ends of the block. As the mesh is refined its mean cost tends to that of the free optimum. By the first claim of Lemma 3 of [mesh-excess.md](mesh-excess.md), whose proof holds for $\varepsilon=0$, the jump of the slope at an inner knot is at most half the sum of the two adjacent cells. So $\sum_p|\kappa_p|\le T$.

Let $0<\rho\le1$. Go from left to right and merge cells until the length is at least $\rho$, then start again. A last piece shorter than $\rho$ joins the group before it. Call the result $P_\rho$. All cells have length at least $\rho$. Noise does not increase. A group consists of a run of total length below $\rho$ and one cell of length $h$, so its bias grows by at most $\frac14\rho(\rho+h)^2\le\frac12\rho(\rho^2+h^2)$. There are at most $\frac T\rho$ groups, and $h^2\le h+h^3$. The last group can contain runs of total length up to $2\rho$ and is treated in the same way. So
$$F(P_\rho)\le F(P_0)+K\rho\,(T+F(P_0)).\tag{6}$$
The slope of a group is a weighted mean of the slopes of its cells. Means over consecutive groups do not increase the total variation. So $\sum_p|\kappa_p|\le T$ also holds for $P_\rho$.

**A tree close to it.** Let $\sigma=4\delta\ell$ and suppose $4\sigma\le\rho$. Start with the block as a node. If the node contains a knot $p$ of $P_\rho$ that has not been used, cut at the allowed point $t_p$ nearest to $p$. Since $p$ lies between two neighbours of $S\cup\{0,1\}$ in the coordinates of the node, $|t_p-p|\le\delta\cdot4\ell=\sigma$. Repeat in the children. By induction each node is an interval whose ends are within $\sigma$ of knots of $P_\rho$, and it contains exactly the unused knots between these two. They are at distance at least $3\sigma$ from its ends, so $t_p$ is at least $2\sigma$ inside, and the order of the knots is kept, because $\rho\ge4\sigma$. The final tree has cells $h'$ with $|h'-h|\le2\sigma$.

Let $M$ be the largest $|W(s)-W(t)|$ in the block with $|s-t|\le\sigma$. Then $\mathbb EM^2\le K\sigma\Lambda$, as $\frac{8\ell}\sigma=\frac2\delta$. Put $e_p=W(t_p)-W(p)$, $|e_p|\le M$, with $e=0$ at the ends of the block. A cell with increment $\Delta$ and slope $s=\frac\Delta h$ gets the increment $\Delta+d$, where $d$ is the difference of $e$ at its ends. So
$$\sum\frac{(\Delta+d)^2}{h'}\le\Bigl(1+\frac{4\sigma}\rho\Bigr)\sum\Bigl(\frac{\Delta^2}h+2sd+\frac{d^2}h\Bigr),\qquad\sum sd=-\sum_p\kappa_pe_p\le MT,\qquad\sum\frac{d^2}h\le\frac T\rho\cdot\frac{4M^2}\rho,$$
and $h'^3\le(1+\frac{2\sigma}\rho)^3h^3\le(1+\frac{10\sigma}\rho)h^3$. Together
$$F(\text{tree})\le\Bigl(1+\frac{10\sigma}\rho\Bigr)\Bigl(F(P_\rho)+2MT+\frac{4M^2T}{\rho^2}\Bigr).\tag{7}$$

**Choice of the parameters.** Take means in (6) and (7), divide by $T$ and sum over the blocks. Since $\mathbb EF(P_0)\le KT$, the excess per unit length is at most
$$K\Bigl(\frac1\ell+\rho+\frac\sigma\rho+\sqrt{\sigma\Lambda}+\frac{\sigma\Lambda}{\rho^2}\Bigr).$$
With $\rho=(\sigma\Lambda)^{1/3}$ this is at most $K(\frac1\ell+(\sigma\Lambda)^{1/3})$ for $\sigma\Lambda\le1$. With $\ell=(\delta\Lambda)^{-1/4}$ we get $\sigma\Lambda=4(\delta\Lambda)^{3/4}$, so both terms are of order $(\delta\Lambda)^{1/4}$. For small $\delta$ also $4\sigma\le\rho$. $\square$

The exponent $\frac14$ is not optimized. A proof with nodes of all sizes, in place of blocks of one size, should give $\frac12$ up to logarithms. I have not written it.

## 4. What the true rate might be (heuristic)

*Without extra cuts the exponent should be $\frac12$.* A typical knot of the free optimum has a jump of the slope of order one. A position near it costs at most $\varepsilon$ more only if the path there is within about $\varepsilon$ of its local extreme. The time spent there is about $\varepsilon^2$. A node offers positions at distance about $\frac1q$, so $\varepsilon\approx q^{-1/2}$. The same holds for a mesh of width $\frac1r$, where $r^{-1/2}$ is the proved order (Theorem 2 of mesh-excess.md).

The first moment alone is misleading here. A fixed position between two cells of about equal length, of order one, is within $\varepsilon$ of optimal with probability about $\varepsilon^{3/2}$, but rare knots with a jump below $\sqrt\varepsilon$ dominate this number. It would predict $\frac23$, also for the mesh, where that is wrong. An earlier version of this section made this mistake.

*Extra cuts can raise the exponent, at most to 2.* A cut that makes cells of length $\varepsilon^{1/3}$ costs only $\varepsilon$ with probability about $\sqrt\varepsilon$. So for $\varepsilon\gg q^{-2}$ there are many such cuts, and each one gives a new set of positions for the next cut. If these choices are nearly independent, a few extra cuts per knot give an excess close to $q^{-2}$, which is the bound of Corollary 2.

So the heuristic range for the exponent is $\frac12$ to $2$. The measured exponent near $0.86$ for $q\le31$ lies inside. It is above $\frac12$, which suggests that the choice among trees does help, and it may still change with $q$. I do not know the limit.

## 5. Open

* The order of $C_S-C$ for equally spaced $S$, and for the best $S$ of size $q$.
* Theorem 3 in Lean.
