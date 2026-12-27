# An explicit cutoff for the long-root comparison

*Paper calculation by an AI agent, awaiting review. The cutoff is far too large for the proposed integrations.*

A [subsequent argument](cart-recovery.md#7-explicit-tail-budgets) reaches the same 0.002 budget at $2^{128}$ by retrying after disagreements. The [one-pass argument](cart-cancel.md) reduces that length to $2^{46}$ and [later alignment](cart-align.md) reaches $2^{31}$.

This tracks constants in the [coupling](cart-long.md#4-coupling-a-tree-to-a-forest). Write $L=2\sqrt[3]6$, $h=\log R$ and $D(R)=L|C(2R)-C(R)|$. For $R\ge2^{512}$ we obtain
$$
 D(R)\le 2\cdot10^{14} h^8 R^{-1/4},\qquad
 \sum_{j\ge0}D(2^jR)<0.002. \tag{1}
$$
Consequently the [signal-grid test](cart-finite.md#1-a-concrete-target) on the **single** octave $b=2^{512}$ would imply a uniform lower bound of $3.148$ per $L$ from then on. The test has finitely many hypotheses but more than $2^{768}$ sample points in the signal alone. Its expectations are unknown. This calculation locates the loss in the estimates and leaves the sign open.

## 1. Keeping the large-node estimates explicit

Throughout, $h>354$, $k=\lfloor(\log_2 R)/4\rfloor$, $n=2k$, $T=R2^{-n}\ge\sqrt R$ and $H_0=10h^2$. We have $n+1\le h$, $T>100H_0$. For numerical inequalities below one may use $e^{h/2}>10^{12}h^6$ in this range, by monotonicity of the ratio.

Consider just the length $2R$ tree and the two length $R$ trees. The event
$$
 |W(x)-W(y)|\le32\sqrt{h(1+|x-y|)}
$$
holds simultaneously on the three paths with failure probability at most $R^{-10}$. Indeed impose $8\sqrt h$ for every unit-cell oscillation measured from its left endpoint and $8\sqrt h$ times the square root of distance for every integer pair. Extend to the next integer. There are at most $100R^2$ tests with failure at most $4\exp(-32h)$ each. Rounding down and adding two endpoint errors suffices.

Use $s,m,d,H,G$ of [Section 2](cart-long.md#2-two-facts-about-large-nodes). For $l\ge\sqrt R/3$,
$$
 |\Delta_I W|\le46\sqrt{lh},\quad |B_I|\le92\sqrt{lh},\quad
 |H-l^2/8|\le120\sqrt{lh}.
$$
Indeed $s\ge\sqrt3/2$, the scaled score is positive and we may compare it to its value at the center. Since $4H/(l^2s)<0.6$, a winner satisfies
$$
 0.2d^2\le46\sqrt{h/l}|d|+32\sqrt{h(1+|d|)}.
$$
This excludes $|d|\ge h$ by division by $d^2$. For $|d|\le4h$, use $s^{-1}-1\le 4d^2/l^2$ in the formula for $G'$ to get
$$
 |G'(x)+d/2|
 \le46\sqrt{h/l}+560|d|\sqrt h/l^{3/2}+2|d|^3/l^2
 \le50\sqrt{h/l}.
$$
The stopping-at-width-one pruning costs at most $40000h$ per length since each final width lies in $[1/4,1]$. This forces all the upper splits, and bounds each frontier cost by $10^5 Th$ as the width is at most $2T$. The endpoint induction only requires $(n+1)h\le h^2$.

Use the same tilt radius for all tests,
$$
 \eta=20 h R^{-1/4}<1/2 .
$$
Indeed the translated midpoint error is bounded by $\delta=h2^{-k}\le 2hR^{-1/4}$, and $(\eta-\delta)/2>50\sqrt{h/l}$. The derivative comparison therefore applies at all the necessary scales.

## 2. A bound for one parabolic comparison

Let $F(u)$ maximize $Y_u(z)=V(z)-(z-u)^2/4$ as in [Section 3](cart-long.md#3-making-cuts-agree-exactly). The probability that $F(-\eta),F(\eta)$ disagree or either lies outside $[-h,h]$ is at most
$$
 R^{-10}+10^7\eta h^5. \tag{2}
$$
To see this, a winner with $t\le |z|\le 2t$, $t\ge h$, needs $V(z)\ge t^2/8$ by comparison to zero. Reflection up to $2t$ and summation over $t=2^j h$, signs and sides give at most $16\exp(-h^3/256)<R^{-10}$. The probability of displacement at least one is at most $2\eta$ since monotonicity and translation give $E(F(\eta)-F(-\eta))=2\eta$.

For smaller positive displacements with both winners inside $[-h,h]$, group distances into $[b,2b]$ for $b=2^{-j}$, $j\ge1$. Cover the two points by cells of length $b/8$ on a regular grid. There are at most $256 h/b$ ordered pairs at this scale. Indeed the first cell has at most $16h/b+2$ choices and the second at most 12. The gap is at least $3b/4$.

The left and right cell maxima of $Y_{-\eta}$ differ by at most $2\eta b$. This follows by comparing the two winners and using $Y_\eta(z)-Y_{-\eta}(z)=\eta z$. The left maximum is global, so the signed difference lies in $[0,2\eta b]$. Given increments inside both cells, this difference has a Gaussian contribution from the gap with density bounded by $1/\sqrt b$. The probability of this necessary condition is at most $2\eta\sqrt b$.

There are two more necessary conditions on the outside increments. At either winner the supporting parabola bounds $V$ above by a cone of slope $K=h+2$ for distances up to one. Starting from the outer end of each cell and going outward for time $1/2$, the path must stay below the line of slope $K$ with initial slack at most $s_0=\operatorname{osc}_{\rm cell}V+Kb/8$. The [reflection formula with drift](greedy-entrance-audit.md#1-a-random-monotone-map) bounds this probability by $4K s_0$ using the normal density bound and $1-e^{-2Ks_0}\le2Ks_0$. The two outside processes are independent of each other, of the gap and of both cell increments. The mean oscillation is at most $2\sqrt{b/8}$ by reflection. Thus each outside factor averages to at most $8K^2\sqrt b$. The two cell increments are independent, so after imposing the uniform gap bound we can multiply the averaged factors.

The per-pair probability is at most $128\eta K^4 b^{3/2}$. Multiply by $256h/b$, sum using $\sum_{j\ge1}2^{-j/2}<3$, and use $K\le2h$. Including the term $2\eta$ proves (2).

## 3. From a single address to all later doublings

The coupling and the two-turn condition discard an expected fraction at most
$$
 2^{1-k}+(n+1)(R^{-10}+10^7\eta h^5)
 \le 3\cdot10^8 h^7 R^{-1/4}.
$$
On the oscillation event, each discarded address costs at most $10^5 Th$ in absolute difference. There are $2R/T$ addresses. After division by $2R$ and multiplication by $L<4$ this costs at most $1.2\cdot10^{14}h^8 R^{-1/4}$ in expectation. On the exceptional event, simply use the cost of stopping at each root. The $L^2$ norm of each cost per length is at most $R^2$ by the Gaussian fourth moment, so this adds at most $8R^{-3}$ by Cauchy–Schwarz. This gives the first part of (1).

The right side of (1) is decreasing for $h>354$ and at $R=2^{512}$ is bounded by $2\cdot10^{14}356^8/2^{128}<0.00016$. Each further doubling multiplies it by
$$
 2^{-1/4}(1+(\log 2)/h)^8
 <0.85(1+1/354)^8<0.9 .
$$
Summing gives a tail below $0.002$.

The factors most worth improving are the uniform oscillation charge for an unmatched subtree, the parabolic comparison using worst-case slopes across a growing window, and charging the full cost whenever even one auxiliary cut differs. An estimate sensitive to the **difference of costs** on such branches could matter much more than a smaller numerical constant in (2).

[Lean](../lean/HaarRisk/CartLong.lean) checks the last numerical implication in `cutoff_gap`. It assumes the displayed geometric envelope for downward changes and a lower bound of 3.15 throughout the starting octave. The estimates leading to that envelope are on paper.
