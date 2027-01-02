# Paying for the last short CART interval without searching it

*Brownian model. Paper argument. Lean checks the numerical inequalities and the expectation comparison under the stated event bounds. The deterministic integration of the earlier cuts remains open.*

There is a way to stop the [one-branch calculation](cart-spine.md) at length 0.67, before observing the split there. The terminal payment depends only on length. This works even though CART picks intervals using the path.

## 1. Two stopping rules

Write $L=2\sqrt[3]6$, so $3.63<L<3.64$. Let $Z$ be the [original capped local score](cart-local.md#2-a-bounded-quantity-along-one-branch) with mean $B(R)$. For each cutoff $s$ take the first node with length $l\le s$ on the branch through the uniform location. These nodes partition the root when all locations are considered. Use the one-child score only above this frontier, setting the visited child's saving to zero if it is on the frontier. Denote this subtotal capped at 8 by $X_s$. All lengths here are physical.

* For $s=0.67$, add $g(l)=3Ll^2/64$ when $l\ge L/16$, and zero otherwise. Let $Y=\min(8,X_s+g(l))$, with the zero convention. We obtain
  $$B(R)\ge E Y-0.000077.$$
  Thus **$E Y\ge3.0401$** throughout the starting octave suffices for the sign under the [doubling estimate](cart-audit.md). At most 52 cuts are needed, since $2^{21}(3/4)^{52}<0.67$. The unobserved terminal contribution can be booked when the location enters that child.
* For $s=0.91$, use the constant $c=9/1024$ instead. Every terminal length is at least $0.2275>L/16$. We obtain
  $$B(R)\ge (1-c/8)E X_s+0.999c.$$
  This gives the unconditional lower bound $B(R)\ge0.999c$ for $R>0.91$ within this paper argument. It would suffice to show $E X_s\ge3.0346$ on the octave. At most 51 cuts are needed.

The [shorter-root mesh pilots](../sim/cart/spine/README.md) suggest the length-dependent rule is more promising. The constant rule loses too much in several phases.

## 2. What a missed payment forces

For a terminal interval with fraction $p$ and winning noise $z$, the original charge per location is at least
$$
 Q=\frac{L}{l}\min(z^2,l^3p(1-p)/4)
$$
inside the length band. The bias term after scaling is at least $3Ll^2/64$. Use $F(t)=W(t)-t^2/2$ so its chord residual at an interior site is the signed observed contrast times $h_t=\sqrt{lp_t(1-p_t)}$. The signal at that site is $lh_t/2$.

If the length-dependent payment fails, $Q<g(l)$, then $|z|$ is smaller than the signal at the winner. Since every $h_t\le\sqrt l/2$, the winning absolute contrast is at most $l\sqrt l/2$. Thus throughout the middle half, $F$ differs from its interval chord by at most $l^2/4$.

If the constant payment fails, $Q<c$, then $|z|<0.05\sqrt l$ because $c<3.63\cdot0.05^2$. The analogous chord error is at most $l^2/8+0.025l$. No uniqueness or stopping-time law for the winning interval is used.

## 3. A fixed grid of tests

Put $n=\lfloor50l\rfloor$, which lies between 11 and 45 in either test whenever a payment can fail. Starting at the first multiple of $1/100$ in the middle half, take a subinterval of length $h=(n-1)/100$. It lies inside that half and $l/2-0.02\le h\le l/2$. On a window of length $h$, the function $t^2/2$ is within $h^2/16$ of a line, by shifting its chord down by $h^2/16$. Therefore a failure requires $W$ to be within $b$ of some affine function throughout this fixed window, where
$$
 b=\begin{cases}
 l^2/4+h^2/16 & (s=0.67),\\
 l^2/8+0.025l+h^2/16 & (s=0.91).
 \end{cases}
 \qquad b/\sqrt h\le0.213 .
$$
For example in the first case $b\le0.178l$ and $0.315l^2\le0.67^2 h$ for $0.22\le l\le0.67$. In the second $b\le0.153l$ and $0.435l^2\le0.91^2h$.

For each **deterministic** window, subtract the Brownian chord and rescale to a standard unit bridge. The candidate line now has both endpoint values in $[-0.213,0.213]$. Approximate each by a midpoint of 24 equal cells. Linear interpolation costs at most $0.213/24$ everywhere. One of $24^2$ fixed lines must therefore be within $w=0.222$ of the bridge. We bound these tests before inspecting which windows CART uses.

## 4. Survival of a unit bridge

For a fixed line the difference is a bridge between some $a,b\in[-0.213,0.213]$. We use the open strip $(-w,w)$, since the preceding enlargement was strict. For Brownian motion starting at $a$ and first exit time $\tau$, put $f(x)=\cos(\pi x/(2w))$, $\lambda=\pi^2/(8w^2)>25$. The stopped exponential times cosine is a martingale by the Gaussian characteristic function and bounded-time stopping. Since $f$ vanishes at exit,
$$
 E_a[1_{\tau>0.96}f(W(0.96))]=e^{-0.96\lambda}f(a).
$$
From $x$ inside the strip, survival for another $0.02$ is at most
$\sqrt{2/\pi}(w-|x|)/\sqrt{0.02}\le1.6 f(x)$
by reflection at the closer wall and concavity of the cosine on the positive half. Drop the strip constraint for the final $0.02$. For the bridge ending at $b$, the density ratio from time $0.98$ is bounded by
$\phi_{0.02}(0)/\phi_1(b-a)\le8\exp(2\cdot0.213^2)$.
Consequently one line costs at most
$$
 p_*=8\cdot1.6\exp(2\cdot0.213^2)\exp(-24).
$$

## 5. Counting and the cap

On every path the failed frontier intervals have disjoint interiors. Their grid starts are distinct, since each is strictly inside its own interval. There are at most $100R$ positive grid starts, allowing 35 lengths and $24^2$ lines at each. By summing the test probabilities the expected failed count is at most $100R\cdot35\cdot24^2p_*$. Each interval has length at most 0.91. Thus the probability that the independent uniform location belongs to a failed interval is at most
$$
 91\cdot35\cdot24^2p_*<0.001 .
$$
This estimate is for the sampled location. The probability of a failure somewhere in a long tree could be much larger.

For the smaller cutoff $Y\le Z$ on success. Always $X_s\le Z$ and $g(l)\le0.077$, giving the stated loss. For the larger cutoff use
$\min(8,X_s+c)\ge(1-c/8)X_s+c$
on $0\le X_s\le8$. Failure costs at most $c$ in this inequality even if the subtotal and failure event are dependent. This proves both comparisons.

[CartShort.lean](../lean/HaarRisk/CartShort.lean) checks the small-noise implication, the tube arithmetic, cutoff depths, exponential constants, count arithmetic and cap inequalities. The coverage by grid windows, Brownian martingale and reflection argument, and their application to a selected interval are paper steps. This argument uses no random experiment.
