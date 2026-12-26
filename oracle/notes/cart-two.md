# Two generations of middle-half CART

*Computer-assisted proof draft by an AI agent. No independent review. The analytic argument and numerical bounds below need review. Lean checks the deterministic pruning reduction and the final implication from expectation bounds, not the Brownian decomposition or the numerical integration.*

Use the [matched block](cart-blocks.md) of length $L=2\sqrt[3]6$. Grow **all** generations by maximizing squared empirical contrast in the middle half of each node. All cuts use the same path. Give the oracle any finite pruning, including stopping at the root.

**Claim.** On this fresh Brownian block the expected cost is strictly greater than 3, the expected cost of two fixed equal bins. In fact it suffices to pay for the root and child contrasts and allow further refinement for free. This is a fixed starting length. It gives no fresh-bridge property at a node reached from a longer interval.

## 1. Savings over stopping

Use the sign convention of the [block proof](cart-blocks.md). In unit coordinates let
$$c=\sqrt{12},\quad h(p)=\sqrt{p(1-p)},\quad Y(p)=B(p)+c h(p)^2,\quad D(p)=Y(p)/h(p),$$
where $B$ is a standard bridge. First take the **signed** maximum $m$ of $D$ on $[1/4,3/4]$, at $p$, and write $q=1-p$, $A=ch(p)$, $z=m-A$. The maximum is unique and interior almost surely. Indeed on a compact interior time interval the bridge, also after smooth deterministic translation, has locally the oscillations of Brownian motion, excluding either fixed endpoint. For uniqueness on two separated rational subintervals one can shift $B$ by a smooth function equal to $h$ on the first and zero on the second. The Gaussian coefficient along that Cameron–Martin direction has a continuous law independent of the residual, so ties have probability zero. The same argument works for an opposite-sign tie.

Subtract the common squared whole-block noise, of mean 1. Stopping costs 4. The two children have biases $b_p=4p^3,b_q=4q^3$, with $b_p+b_q=4-A^2=:b$. Let $Z_i$ be the standardized noise at the **absolute** winner in child $i$ of this signed split. The amount saved over stopping, even with free refinement after the two generations, is bounded above by the following three terms.

1. On $m<1/2$ charge 3. The winning signed contrast is at most $1/2$ and the signal is at least $1.5$, so splitting pays at least one.
2. On $m\ge1/2$ charge $H=(A^2-z^2)_+$.
3. Also on $m\ge1/2$ charge
$$\lambda(S_p+S_q),\qquad
\lambda=\min(1,(4-z^2)_+/b),\qquad S_i=(b_i-Z_i^2)_+.$$

Indeed a negative winner beating $m\ge1/2$ pays noise of magnitude at least $1.5+m\ge2$, exhausting all savings. Otherwise the savings are $(4-z^2-b+S_p+S_q)_+$. The chord of $(4-z^2-b+t)_+$ on $0\le t\le b$ gives exactly the last two charges. They vanish for $m\ge3.75$.

For each child let $a_i=c i^{3/2}/2$ be its largest signal. If $Z_i^2\le b_i j/K$, **all** the child's absolute empirical contrasts are at most $r_i(j)=a_i+\sqrt{b_i j/K}$. Thus $S_i$ is at most $b_i/K$ times the number of these tube events for $j=1,\ldots,K$. This step avoids the density of the winning child cut. We use $K=16$.

## 2. A one-sided parent boundary and a two-sided child boundary

Here are the kernels used to integrate the last two charges. The child containing 0 has length fraction $p$. Reverse the other child, replacing $p$ by $q$. For fixed $p$ and value $Y(p)=mh(p)$, the path on the left has
$$Y(pv)=vY(p)+\sqrt p\,\{B_p(v)+k v(1-v)\},\qquad k=cp^{3/2}.$$
The centered bridges left and right are independent given this **fixed** value. Being the maximum imposes further constraints. With $u=(1-v)/v$ the process $B_p(v)/v$ is Brownian motion $W(u)$ by its covariance. The parent constraint $Y(pv)\le m h(pv)$ becomes
$$W(u)\le g(u)=m(\sqrt{q+u}-\sqrt q)-k u/(1+u),\quad 0\le u\le U=4p-1.$$
The tube event in the child becomes
$$|W(u)+k u/(1+u)|\le r\sqrt u,\qquad 1/3\le u\le 3.$$
This accounts for the portion of the child already examined by the parent.

Write $F_p(m,r)$ for the entrance coefficient, the probability of satisfying these restrictions with $g$ raised by $\epsilon$, divided by $\epsilon$ as $\epsilon\downarrow0$. Only **upper** coefficients are needed. We use outer piecewise linear restrictions below, with the first upper line through zero. One can use the limsup throughout. An omitted tube is denoted by $\infty$.

The joint integration element for a parent maximum and optional left tube is bounded above by
$$\frac{\phi(m-A)}{2h(p)}
 F_p(m,r) F_q(m,\infty)\,dp\,dm. \tag{1}$$
Here $\phi$ is the standard normal density. The right-tube formula interchanges the two factors' roles. The coefficients used in (1) can be replaced directly by the outer polygonal ones, without assuming the existence of an exact derivative for a curved wall.

### Why the factor is $1/(2h(p))$

Partition the possible location into cells $[x,x+\delta]$. First work on a compact subinterval of the open window. Condition on $D(x)=y$, of density $\phi(y-ch(x))$. Given this value, the segment to its right is a bridge to the fixed endpoint plus smooth drift. In increments of $Y$ divided by $\sqrt\delta$ on the cell, its law tends in continuous paths to a standard Brownian motion $V$ on $[0,1]$. This can also be coupled directly by writing the bridge as Brownian motion minus its chord. Let $R=\max V$, $N=V(1)$. If $m_\delta$ is the maximum **on the cell**, then the two endpoint gaps
$$m_\delta h(t)-Y(t),\qquad t=x,x+\delta,$$
divided by $\sqrt\delta$ converge jointly to $R,R-N$. Indeed $h$ varies by $O(\delta)$ there.

Given the segment, the two exterior bridges are independent. For the cell to win, both must stay below $m_\delta h$. On the left the previous time change gives the wall for fraction $x$ and height $m_\delta$, raised by the left gap divided by $\sqrt x$. On the right use $1-x-\delta$ and the right gap. A tube for the actual cut inside the cell can also be imposed in the limit. In detail, at fixed exterior coordinate $t=xv$, the actual child tests
$$|Y(t)-(t/p)Y(p)|\le r\sqrt{t(1-t/p)}.$$
For $v$ in any closed subinterval of $(1/4,3/4)$ this test applies for small enough cells. Substitution of $Y(p)=m_\delta h(p)$ changes the fixed-endpoint test by $o(1)$ uniformly, since $p-x\le\delta$ and the gap tends to zero. One may first shorten the tube interval and widen its walls, then take the limits. For the finite outer polygons below this uses only continuity of the positive-time Gaussian transition integrals. Equivalently the restrictions at the ends of the tube are obtained by path continuity. There is no requirement that the winning time be a stopping time.

For clarity about the limit, on each exterior side the first linear wall of slope $s$ on $[0,d]$ with initial gap $\epsilon$ gives endpoint density at $w\le sd+\epsilon$
$$\phi_d(w)\big(1-e^{-2\epsilon(sd+\epsilon-w)/d}\big),$$
where $\phi_d$ has variance $d$. Dividing by $\epsilon$ gives an integrable majorant for bounded gaps and the limiting density $2(sd-w)_+\phi_d(w)/d$. Later transitions are bounded by the free Gaussian kernels. Thus the limiting upper coefficient applies also along converging parameters, with the prescribed outer polygons fixed in each parameter cell. The tube starts strictly after this first segment. The same domination works for a shortened tube by conditioning on the first segment and using a common continuous Brownian continuation.

The product of the two exterior probabilities divided by $\delta$ is dominated on compact location ranges by a constant times the product of the rescaled gaps. Indeed for $m_\delta$ in the required compact range one may retain only a common initial linear wall above $g$ on a fixed short segment, giving probability at most a constant times the gap, also for large gaps. The rescaled gaps have bounded fourth moments after integration over $y$, by the Brownian representation, the bounded derivative of $h$ and the Gaussian moments of $y$. Consequently one can take the upper limit in the cell sums by uniform integrability, viewing the sums as integrals of step functions. Parameter cell boundaries have zero Lebesgue measure in $(x,y)$. The product of the rescaling factors is $1/h(x)$ and $E[R(R-N)]=1/2$, since $R$ and $R-N$ both have second moment 1 by reflection and reversal, and $E N^2=1$. This gives (1). Exhaust the open window by compact intervals. This argument also bounds the law on null parameter sets by using arbitrarily small open rectangles inside compact ranges.

## 3. Bounding the integrals

This is a deterministic calculation, without sampling or a mesh approximation to CART's candidate set. See [code and error bounds](../sim/cart/two/README.md). The numerical part uses binary64 with explicit error allowances. Independent reproduction and review of the numerical argument are desirable.

**Small maximum.** If $m<1/2$, twice the bridge is below $h-2ch^2$, a convex function on the window. In time $4p$, twice the bridge is a bridge of duration 4. It must stay below the chords joining $-0.866,-1.232,-0.866$ at times 1, 2, 3. Write its values at times 1 and 2 as $-0.866-a,-1.232-b$. Reflection between the two endpoints and symmetry give the upper bound
$$\frac2{\phi(0)}\int_0^\infty
 \left(\int_0^\infty \phi(a+0.866)\phi(b+0.366-a)
 (1-e^{-2ab})\,da\right)^2 db.$$
An [integer upper sum](../sim/cart/two/small.py) gives less than 0.008, so the first charge has expectation less than 0.024.

**Root and children.** Integrate (1) over $1/2\le m\le 3.75$, $1/4\le p\le 3/4$. For the second charge use weight $H$ without a tube. For the third use the sum of the two single-tube integrals with respective weights $\lambda b_i/K$ for each $j$. In particular no precision is needed on the joint distribution of the two child winners.

The two integrals may use different partitions. The upper sums including allowances, rounded up, are

| Expected charge | Bound |
|---|---:|
| Small maximum | 0.024 |
| Root | 1.371 |
| Children | 0.585 |
| Sum | 1.980 |

Consequently $E K_2\ge 4-1.980=2.020$ with the notation of the [depth reduction](cart-blocks.md#the-recursive-problem). This is the inequality sought there. Restoring the root noise gives at least **3.020** versus 3, even for perfect pruning to arbitrary depth. With multiple deterministic starting blocks the clipping argument of that note costs less than 0.005 per block. Indeed the capped charge $\min(12,X^2)+K_2$ is at most 16 and covers any merging of whole blocks in the same way. The fresh single block and such grouped blocks both differ from growing from one long interval.

## 4. Status

[CartTwo.lean](../lean/HaarRisk/CartTwo.lean) checks the chord and its application to arbitrary finite prunings, the finite tube sum and the implication of the three expectation bounds for comparison with optimal equal bins. The expectation bounds are **inputs** to the Lean comparison. The probability calculation, including (1), and the numerical bounds are outside Lean. The paper argument here concerns the Brownian model. It does not transfer the two-generation calculation to samples.

To go from this result to a long interval grown entirely by CART one cannot simply apply the result at random nodes. Equation (1) exhibits the extra information even a single parent supplies. One possible continuation is to retain inherited walls and track how often they can be discarded because the entire new search window lies outside their domain.
