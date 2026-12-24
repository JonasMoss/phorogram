# A fixed tree gains more slowly from its first bits

*By an AI agent. The formulas for the Gaussian model are proved on paper below, and the passage from the sample to the model is only sketched. [Numerical checks](../sim/halving_rate/check.py), [output](../sim/halving_rate/check.txt). Not in Lean. Nobody else has checked it.*

For all partitions the gain at a small information rate $r$ is of order $\sqrt r$ ([small-rate.md](small-rate.md)). It comes from sliding the grid, which costs nothing on average and changes the noise. A tree fixed in advance cannot slide. For pruned halving the typical order is $r^{2/3}$.

## 1. Setting

The partition must be a pruning of the dyadic tree on $[0,1]$. Otherwise everything is as in small-rate.md: $m=n^{1/3}$, the rule knows $f\in H^1$ and the sample, and $I(X;\widehat P)\le rm$. A node of length $2^{-k}$ has scaled length $h=m2^{-k}$. The values of $h$ depend on $n$ through the phase $\varphi=\log_2m\bmod1$, so the limits below are along sequences of $n$ with a fixed phase. Put
$$u=\frac{f'^2h^3}{16f}.$$

**One node.** Cutting a node near $x$ lowers the scaled bias by $fu$ and raises the noise by $fZ^2$, where $Z$ is its standardized Haar contrast. In the model with constant $f$ and $f'$ the $Z$ of different nodes are independent. Up to the same constant for all trees, the loss is
$$\sum_{\text{cut}}fZ_\nu^2+\sum_{\text{not cut}}fu_\nu. \tag{1}$$
Blind to the noise one cuts when $u>1$. The two choices tie at $u=1$, that is at $h=(16f/f'^2)^{1/3}$. Since $u$ changes by the factor $8$ from one level to the next, at most one level is near a tie at any $x$. The blind risk is on average over the phase $0.8588\,J$, against $KJ=0.8255\,J$ for the best grid.

## 2. The curve

Let $\theta>0$ be the multiplier: minimize the loss plus information$/\theta$. For one node with $f=1$ this is
$$\psi_\theta(u)=\min_{0\le q\le1}\ -\frac1\theta\,E\log\bigl(q\,e^{-\theta Z^2}+(1-q)\,e^{-\theta u}\bigr).$$
The function is convex in $q$, so the minimum is at $q=0$ iff $E\,e^{-\theta(Z^2-u)}\le1$ and at $q=1$ iff $E\,e^{\theta(Z^2-u)}\le1$. So the choice is open only for
$$\frac{\log(1+2\theta)}{2\theta}<u<\frac{-\log(1-2\theta)}{2\theta}, \tag{2}$$
with no upper end for $\theta\ge\frac12$. For small $\theta$ this is about $1-\theta<u<1+\theta$.

**Proposition 1 (model).** For the loss (1) the least loss plus information$/\theta$ over all rules is at least $\sum_\nu f\psi_{\theta f}(u_\nu)$. If $\theta f\le0.498$ there is equality, also when the cut nodes must form a tree.

*Proof.* Let $g=\sum_\nu g_\nu$ with $g_\nu=-\theta^{-1}\log(q_\nu e^{-\theta fZ_\nu^2}+(1-q_\nu)e^{-\theta fu_\nu})$ at the optimal $q_\nu$. The conditions for the minimum over $q_\nu$ say that $E\,e^{-\theta(\ell_\nu-g_\nu)}\le1$ for both choices $\ell_\nu$ at the node. The nodes are independent, so $E\,e^{-\theta(L-g)}\le1$ for every fixed set of cut nodes. The entropy inequality ((2) in small-rate.md) gives $E\,L+I/\theta\ge E\,g$. Conversely choose at each node independently with the tilted law. This attains $E\,g$. If $\theta f\le0.498$ then eight times the lower end of (2) is above the upper end. So when the choice at a node is open, its ancestors are cut for certain and its descendants are not, and the cut nodes form a tree. $\square$

For small $\theta$ put $v=1-u$. Then $\psi_\theta(u)=\min_q\{q+(1-q)u-\theta q(1-q)\}+O(\theta^2)$, because $\operatorname{Var}Z^2=2$, and the gain over the blind choice is
$$\min(1,u)-\psi_\theta(u)\approx\frac{(\theta-|v|)_+^2}{4\theta}. \tag{3}$$

**In the sample.** The nodes near $x$ number $1/h$ per unit of scaled length. With $h_j=2^{\varphi+j}$, $j\in\mathbb Z$, and $u_j(x)$ the matching values, the gain at multiplier $\theta$ is
$$G_\varphi(\theta)=\int_0^1\sum_j\frac f{h_j}\bigl\{\min(1,u_j)-\psi_{\theta f}(u_j)\bigr\}dx,$$
and the least risk is the blind risk minus $\min_\theta\{G_\varphi(\theta)+r/\theta\}$ as long as the minimizing $\theta$ has $\theta\max f\le0.498$. For every other $r$ the risk is at least this.

*Sketch.* Upper bound: random coding over the many nodes with the same $f,f'$ and level, as in section 2 of small-rate.md. Lower bound: section 3 there with $g$ the capped sum above over the nodes inside a block. It is easier here. The blocks are dyadic, so no bin crosses a block without containing it, and above a fixed depth there are finitely many trees, so weak convergence at a point where $f$ is differentiable applies directly. The nodes that are very short have $u\to0$ much faster than $E(1-e^{-\theta V})$ for their noise $V$. We have not written out these estimates.

## 3. The rate at small $r$

By (3) the gain depends on how much of $[0,1]$ is near a tie.

**A smooth crossing.** Suppose $f$ and $|f'|$ are $C^1$ and positive near the finitely many points $x_i$ with some $u_j(x_i)=1$, and $\kappa_i=|\partial_x\log u_j(x_i)|>0$. Since $\int(\theta f-|v|)_+^2dv/(4\theta)=\theta^2f^3/6$,
$$G_\varphi(\theta)\sim c\,\theta^2,\qquad c=\sum_i\frac{f(x_i)^3}{6\,h_i\kappa_i},$$
and minimizing $c\theta^2+r/\theta$ gives
$$\boxed{\ \text{gain}\sim3\,(c/4)^{1/3}\,r^{2/3}\ }$$
**On average over the phase** ($\log n$ uniform, the budget $r$ also on average) this holds for every nonuniform $f$. Then $\log u$ is uniform over a period of length $\log8$, and
$$c=\frac1{18\cdot16^{1/3}\log2}\int_0^1f^{8/3}|f'|^{2/3},\qquad \text{gain}\sim0.599\Bigl(\int_0^1f^{8/3}|f'|^{2/3}\Bigr)^{1/3}r^{2/3}.$$

**Other exponents.** The exponent is not the same for all $f$ and all phases. If the part of $[0,1]$ with $|v|<s$ has measure of order $s^a$, then $G\asymp\theta^{1+a}$ and the gain has order $r^{(1+a)/(2+a)}$.

| near a tie | $a$ | gain | example |
|---|---|---|---|
| a set of positive measure tied | $0$ | $r^{1/2}$ | $f=(\alpha+\beta x)^2$ at its tie phase, since $f'^2/f$ is constant |
| smooth crossing | $1$ | $r^{2/3}$ | $f=\frac12+x$, at 53 percent of the phases |
| $\log u$ has a quadratic extremum at the tie | $\frac12$ | $r^{3/5}$ | |
| no tie | | at most $r$ | $f=\frac12+x$, the other phases |

Without a tie, (2) is empty for $\theta$ below some $\theta_0>0$, so the gain is at most $r/\theta_0$.

If the risk is defined by a limsup over all $n$, as for $D_f$, the phase with the largest blind risk decides. For $f=\frac12+x$ this phase, $0.408$, has a tie, so the order there is $r^{2/3}$.

## 4. Numbers

For $f=|f'|=1$ on average over the phase:

| rate $r$ | $\theta$ | halving | first order of the best over all partitions |
|--:|--:|--:|--:|
| 0 | 0 | 0.8588 | 0.8255 |
| 0.00006 | 0.1 | 0.8579 | 0.819 |
| 0.0015 | 0.3 | 0.8510 | 0.792 |
| 0.0058 | 0.49 | 0.8403 | 0.760 |

The first-order formula $0.599\,r^{2/3}$ is within 5 percent over this range. The bound $\theta f\le0.498$ stops the exact curve at the last row.

* **Check of the tree.** For the five trees of depth two, minimizing over all laws on trees with the Blahut–Arimoto algorithm agrees with Proposition 1 to within $10^{-7}$ for $\theta\le0.45$.
* **Check of the crossing formula.** For $f=\frac12+x$ at two phases the ratio to the boxed formula tends to $1$. At phase $0.8$, without a tie, the gain is zero up to $\theta=0.2$.
* **What the oracle spends.** The best pruning for each sample has risk $0.7217$ on average ([split-constants.md](split-constants.md)). Coding each decision with its frequency at its level shows that it spends at most about $0.69$ nats per unit of $m$. The lower bound curve requires at least $0.42$. Without the tree condition the best choice of cut nodes has risk $0.8588\,E|Z|^{4/3}=0.7135$, so the tree condition costs the oracle about one percent.

## 5. What this says

A tree with free pruning pays twice at small budgets. It starts higher, since the widths are powers of two. And its near ties fill only a fraction of order $\theta$ of the line, while a grid can be shifted everywhere. The exponent $\frac12$ requires ties on a set of positive measure.
