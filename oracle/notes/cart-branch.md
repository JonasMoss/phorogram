# Enclosing the lower score on one selected CART branch

*Brownian model. Paper argument with deterministic checks in Lean. The [pilot](../sim/cart/branch/README.md) uses ordinary floating point. Its sample means do not certify expectations.*

The [alignment result](cart-align.md#1-bounds) asks for a lower bound on $B(R)=E Z_R$ throughout $2^{20}\le R\le2^{21}$. Here $Z_R\in[0,8]$ is the [capped local charge](cart-local.md#2-a-bounded-quantity-along-one-branch) at an independent uniform location in the original root. A chosen child may have been searched almost completely by earlier cuts. We keep every observation on one common Brownian path, including observations off the eventual branch.

The construction below returns a number $Y\in[0,8]$ with a one-sided error bound under exact sampling and arithmetic. A fixed query budget suffices for validity. Poor resolution or an unresolved cut reduces the score. No assertion about how often this happens is needed.

## 1. A simultaneous band for an adaptive tree

Start with $W(0)=0$ and $W(R)\sim N(0,R)$. Store dyadic cells, sampling the midpoint of a previously unsplit cell of length $s$ at the average of its endpoint values plus an independent $N(0,s/4)$. A new query may depend on all **observations** so far, including the choice of uniform location. On revisiting a cell reuse the same values and children. Never reveal a band success indicator.

Use a band of radius $c\sqrt s$ around the chord of each cell. For budget $M$ midpoint samples the probability that **any** band fails is at most
$$
 \delta=2(2M+1)e^{-2c^2}. \tag{1}
$$
Indeed at creation of each cell the residual is a fresh Brownian bridge conditional on the observations, by recursive Gaussian conditioning. Use the two-sided reflection bound at that time. A cell may later be split adaptively. Sum over birth indices up to $2M+1$, counting the initial root. Do not condition on the final refinement pattern. In particular $c=3.6$, $M=250000$ give $\delta<0.0000056$.

## 2. Excluding a continuum of possible cuts

Use the [scaled signed score](cart-long.md#2-two-facts-about-large-nodes) on an interval of true length $l$ with midpoint $m$, increment $T$ and chord residual $B$. Denote
$$
 d_x=x-m,\qquad v_x=\sqrt{1-4d_x^2/l^2},\qquad
 S(x)=(l^2/8)v_x+B(x)/v_x .
$$
Retain boxes for both endpoint locations and values. A witness $z$ is any observed location in the intersection of the possible middle halves. A witness chosen to give a large observed score is useful, but its optimality is immaterial. If there is no witness yet, refine.

For $x$ in the true middle half, put $H=S(z)$, $k=4H/l^2$. The difference satisfies the exact identity
$$
 \begin{aligned}
 v_x(S(x)-H)&=W(x)-W(z)+(x-z)F(x),\\
 F(x)&=(d_x+d_z)\left(\frac{k}{v_x+v_z}-\frac12\right)-T/l . \tag{2}
 \end{aligned}
$$
Indeed multiply by $v_x$, subtract the equality at $z$ and use $(v_z-v_x)(v_z+v_x)=4(d_x^2-d_z^2)/l^2$. This cancels the common height error. The uncertain coefficient is multiplied by the **distance to the witness**, which is especially useful near a sharp peak.

For a dyadic cell $[a,b]$ discard it immediately if disjoint from the union of possible search intervals. Otherwise bound $F$ over all possible candidates there, using interval arithmetic on (2) and $k=v_z/2+4B(z)/(l^2v_z)$. The fractional displacement may be intersected with $[-1/4,1/4]$ before bounding $v_x$. Evaluate interval bounds $A_a,A_b$ for
$$
 W(t)-W(z)+(t-z)F,\qquad t=a,b
$$
using that same range of $F$. For each possible $x$ use the **same** value $F(x)$ at both endpoints. Linear interpolation and the band then put the left side of (2) between
$$
 D_-=\min(\inf A_a,\inf A_b)-c\sqrt{b-a},\qquad
 D_+=\max(\sup A_a,\sup A_b)+c\sqrt{b-a}.
$$

If $H\in[H_-,H_+]$ and $v_x\ge v_*>0$, a winner of the absolute score must satisfy at least one of
$$
 D_+\ge 2v_*\max(0,-H_+),\qquad
 -D_-\ge 2v_*\max(0,H_-). \tag{3}
$$
In fact $S(x)\ge |H|$ or $-S(x)\ge |H|$. This handles either sign of a small-node cut. Discard only when **both** tests fail. This works even if an endpoint of the cell lies outside the search interval. Its path value is used only to form the chord.

Refine surviving cells to a prescribed depth. Take the hull of their possible locations and of their path bands as the new endpoint box. Different witnesses may be used at each refinement level. On simultaneous band success every true maximizer is retained, including ties. One may also give up at any stage.

## 3. Lower charges with uncertain children

For a split of $I$ into lengths $l_1,l_2$ define
$$
 A_I^2=|I|l_1l_2/4,\qquad N_I=B(x)^2|I|/(l_1 l_2).
$$
These are the decrease of cubic bias and the split noise squared. If $J,H$ are the children then the charge with child stumps is exactly
$$
 q_1(I)=\min\{N_I,\ A_I^2+(A_J^2-N_J)_++(A_H^2-N_H)_+\}. \tag{4}
$$
This follows by subtracting each child's one-step optimal price from its bias. Use lower bounds for $N_I,A_I^2$ and for each child saving. The last is obtained from a lower bound for $A_j^2$ and an **upper** bound for $N_j$, or zero if the child search fails. These quantities are computed from the endpoint boxes, including the new winner box. Correlations between boxes can only make these enclosing estimates looser.

Descend only when the uniform location is certainly on one side of the winner box. An interval of possible uniform locations works as well. Charge a node only if its whole length box lies inside $[L/16,16L]$, with $L=2\sqrt[3]6$. Multiply its lower charge by $L$ divided by the **upper** length. An uncertain turn, an unresolved ancestor or exhaustion of the query budget can terminate descent without losing the already justified charges. Stop also when the interval is certainly too short. Cap the accumulated score at 8.

Inducting along this branch and the one-step child searches gives $Y\le Z_R$ whenever all bands hold. On an exception the excess is at most 8. Therefore
$$
 \boxed{\displaystyle E Y-8\delta\ \le\ B(R)\ \le\ LC(R).} \tag{5}
$$
In particular (1) costs less than 0.000045 in the mean for the pilot parameters. The adaptive search preserves the ancestral selection by construction. A new independent bridge at the **selected interval** would give a different experiment.

## 4. Scope

[CartBranch.lean](../lean/HaarRisk/CartBranch.lean) checks the witness identity, the cell exclusion and absolute-score tests, the one-step savings formula and the lower charge calculation. The adaptive Gaussian sampling argument, expectation comparison and implementation are outside Lean. The [numerical experiments](../sim/cart/branch/README.md) probe how large the lower scores are at fixed lengths. A [separate test](cart-anchor.md) targets one length with explicit numerical and statistical allowances. The [phase grid](cart-grid.md) would suffice for the entire starting octave if the lower bounds were established at every site. A [sweep over intervals of lengths](cart-sweep.md) instead encloses a continuum of root lengths on one path.
