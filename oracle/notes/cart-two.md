# Two generations of middle-half CART

*Computer-assisted proof draft by an AI agent. No independent review. The analytic argument and numerical bounds below need review. Lean checks the deterministic pruning reduction and the final implication from expectation bounds, not the Brownian decomposition or the numerical integration.*

Use the [matched block](cart-blocks.md) of length $L=2\sqrt[3]6$. Grow **all** generations by maximizing squared empirical contrast in the middle half of each node. All cuts use the same path. Give the oracle any finite pruning, including stopping at the root.

**Claim.** On this fresh Brownian block the expected cost is strictly greater than 3, the expected cost of two fixed equal bins. In fact it suffices to pay for the root and child contrasts and allow further refinement for free. If all fixed depths use CART, [§6](#6-cart-at-every-fixed-depth) gives a stronger comparison for both Brownian and sample losses. This is a fixed starting length. It gives no fresh-bridge property at a node reached from a longer interval.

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

Write $F_p(m,r)$ for an upper entrance coefficient. Use the outer piecewise linear restrictions described below, with first upper line through zero. Raise the parent wall by $\epsilon$, take the probability of satisfying the restrictions, divide by $\epsilon$ and take the upper limit as $\epsilon\downarrow0$. Undo any time scaling as in the numerical notes. An omitted tube is denoted by $\infty$.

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
where $\phi_d$ has variance $d$. Dividing by $\epsilon$ gives an integrable majorant for bounded gaps and the limiting density $2(sd-w)_+\phi_d(w)/d$. Later transitions are bounded by the free Gaussian kernels. Thus the limiting upper coefficient applies also along converging parameters, with the prescribed outer polygons fixed in each parameter cell. Tube conditions start at positive time, at or after the end of the first segment. The same domination works for a shortened tube by conditioning on the first segment and using a common continuous Brownian continuation.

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

## 4. Samples with deterministic starting blocks

**Paper corollary, conditional on the computer-assisted estimate.** Take the [sample setup](cart-blocks.md#samples-on-the-unit-interval) with positive $C^1$ density on $[0,1]$, $|f'|$ bounded away from zero, $w=(f'^2/f)^{1/3}$, $J=\int fw$, and $k_n\sim n^{1/3}\int w/L$ deterministic blocks of equal $w$-mass. In each block and its two children choose middle-half cuts by empirical gain. As in the block note assume absolute contrasts within a uniform $o(1)$ of the supremum, or use deterministic fraction grids of vanishing mesh. Deeper cuts are arbitrary. Then for any pruning with empirical heights,
$$\liminf_n n^{2/3} E\mathcal L\ge \frac{3.020}{L}J$$
if the original block boundaries are kept. Allowing any merges of adjacent whole blocks gives $3.015$ in place of $3.020$. The midpoint comparator costs $3J/L$ and consists of equal bins when $f$ is the square of a positive affine function with nonzero slope. In general the block construction uses $f$.

**Proof.** Follow any sequence of starting blocks $I$ of width $r$ and midpoint density $f_i$. Use cost units $f_i/n$ and sign $\sigma=\operatorname{sign}(f')$. Write $I_t$ for the left fraction $t$ and set
$$B_n(t)=\sigma\sqrt{\frac{n}{rf_i}}\left[t(P_n-P)(I)-(P_n-P)(I_t)\right].$$
Jointly with the standardized whole increment $X_i$ of the block note this converges to a standard bridge and an independent standard normal, with continuous path limit. To see this, condition on the count $N$ in $I$. It tends to infinity in probability and $N/(nrf_i)\to1$. The positions inside have conditional distribution function $F_I(t)=P(I_t)/P(I)\to t$ uniformly. Conditional on $N$ their centered empirical process is the uniform empirical bridge at $F_I(t)$, times $\sqrt{N/(nrf_i)}$ and a sign. Apply the usual empirical process central limit theorem. The remaining term $\sigma(t-F_I(t))X_i$ vanishes uniformly in probability. The count satisfies the binomial central limit theorem, and the conditional limit of the position process is the same for every typical count sequence, giving the joint assertion.

Add the deterministic term $\sigma\sqrt{n/(rf_i)}(tP(I)-P(I_t))$ to $B_n$. This converges uniformly in its deterministic part to $ct(1-t)$ by $nr^3 f_i'^2/f_i\to48$, so the resulting process tends to $Y$. Subtracting a chord and dividing by the contrast normalizer on a subinterval gives every signed empirical contrast used in the first two generations. For instance on the left child this is
$$(Y_n(pv)-vY_n(p))/\sqrt{pv(1-v)}.$$
All denominators are bounded away from zero. The same transformation applied to $B_n$ gives the noise alone. Uniform path convergence therefore suffices, including at moving arguments.

Pass to any subsequential joint limit of the process, count fluctuation and the three selected fractions, which exist by tightness and compactness of the fraction window. Use a representation with almost sure convergence (the empirical paths can be taken right continuous, with the usual Skorokhod topology). Uniform convergence to the continuous limit implies that all three limiting cuts maximize their respective squared contrasts. No uniqueness at a random child is needed, since the tube argument works for every maximizing choice.

Exactly as for the Brownian cost, the block cost is bounded below by $X_i^2$ plus the two-generation lower bound. In that recursion use the actual scaled projection biases and noise contrasts, with terminal descendant costs set to zero. This follows from the orthogonal decomposition of squared error into squared errors of empirical leaf masses and projection bias. Every retained split adds its squared noise contrast to the former. Uniform Taylor expansion gives the three limiting biases $4,4p^3,4q^3$. Hence the nonnegative recursion converges along the representation and its limiting mean is at least 2.020 by the pathwise charges and the calculation above. Fatou suffices for a lower bound. The sequence of blocks was arbitrary, giving uniform lower bounds up to $o(1)$. For merges, clip $X_i^2$ at 12, losing at most 0.005 in the limiting mean. The recursion is bounded above by the block bias $4+o(1)$, so the merged-leaf bias estimate and summation in [the block note](cart-blocks.md#samples-on-the-unit-interval) apply unchanged. $\square$

## 5. Status

[CartTwo.lean](../lean/HaarRisk/CartTwo.lean) checks the chord and its application to arbitrary finite prunings, the finite tube sum and the implication of the three expectation bounds for comparison with optimal equal bins. The expectation bounds are **inputs** to the Lean comparison. The probability calculation, including (1), and the numerical bounds are outside Lean. The sample transfer is also a paper argument and uses deterministic starting blocks.

To go from this result to a long interval grown entirely by CART one cannot simply apply the result at random nodes. Equation (1) exhibits the extra information even a single parent supplies. One possible continuation is to retain inherited walls and track how often they can be discarded because the entire new search window lies outside their domain.

## 6. CART at every fixed depth

**Computer-assisted.** Use the sample setup of §4. Require the stated middle-half CART rule through each fixed depth, with the uniform error allowed to depend on that depth and tend to zero for each fixed depth. Equivalently for this lower bound one may stop or prune earlier, provided every retained cut follows the rule. In particular the rule can hold through a deterministic depth tending to infinity, with arbitrary refinement thereafter. The [full-mass bound](cart-walls.md#a-full-mass-calculation) gives
$$
           \liminf_n n^{2/3} E\mathcal L\ge \frac{3.319278}{L}J.
$$
With merges of adjacent whole blocks the numerator can be taken to be 3.314278. The analogous Brownian claim for $k$ deterministic matched blocks is an expected cost of at least $3.319278k$, or $3.314278k$ allowing merges. No human has read this and it has not had independent AI review.

### Passing to arbitrary depth

**Paper.** Here are details of the transfer conditional on the numerical Brownian estimate. The argument has not had independent AI review. No human has read this.

In the Brownian limit the maximizer of the absolute contrast is unique almost surely at **every** finite address. Induct on depth. For a given address choose a closed rational subinterval of the interior of its node containing the entire search in its own interior. There are countably many candidates. Fix such a subinterval and expose the path outside its interior. For every ancestor on the address compute the maximizer ignoring the unexposed open interval, using a fixed tie rule. If the chosen subinterval works, these maximizers agree with the actual ancestors by uniqueness at the earlier depths. Indeed none of the ancestor cuts is interior to this node. Thus on success the node endpoints, values and search can be recovered from exterior data alone. On failure of this exterior construction to give a search strictly inside the subinterval there is nothing to prove for this candidate.

Conditional on the exterior, the missing path has an ordinary bridge law plus its deterministic interpolation and drift. Before imposing any event that the construction succeeds, the recovered search has zero probability of a tie. For separated compact subwindows shift the path by a smooth function supported in the unexposed interval, equal to the fixed contrast denominator on the first subwindow and zero on the second. The Gaussian coefficient argument in §1 works for each pair of signs. Use countably many subwindows, allowing search endpoints. Restricting a null event to success still gives a null event. This proves the induction without resampling any selected child.

For fixed $d$ fill in missing splits through depth $d$ by admissible approximate maximizers. All node lengths as fractions of the original block are at least $4^{-d}$. The tightness and chord argument of §4 applies to this finite vector of cuts. Uniform path convergence and uniqueness identify the whole limiting tree through depth $d$. Its free-frontier cost is [the recursion $K_d$](cart-blocks.md#the-recursive-problem). Orthogonality and Fatou give a lower limit for each block of $1+E K_d$ in block units, or $0.995+E K_d$ after clipping. This is uniform in the blocks for fixed $d$ by the same subsequence argument. Sum and take the lower limit before sending $d$ to infinity. The pathwise truncation error is at most $4(7/16)^d$.

For either the Brownian or the sample claim the clipped charge is bounded by 16 in the limit. The [merged-leaf bias bound](cart-blocks.md#samples-on-the-unit-interval) therefore pays all clipped charges, with the same uniform $o(1)$ allowance in the sample case. The improvement over §4 uses control below the first two generations. It does not change the claim there when those further cuts are arbitrary.
