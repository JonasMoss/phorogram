# Matching a CART branch in one pass

*Brownian model. Paper proof awaiting review. The strict comparison with equal bins remains open.*

The [later alignment bound](cart-align.md) uses the Gaussian score directly and reduces the cutoffs in §1.

The [retry proof](cart-recovery.md) compares each CART cut to a free parabola. But the two cuts can have almost the **same** chord error. We couple all three pieces of the incoming gap together, subtract the two supporting slopes and follow a branch up to its first disagreement. This gives an inverse-length bound with explicit logarithmic factors, without retries.

## 1. Result

Use the [one-root definitions](cart-long.md#1-statement-and-consequence-for-equal-bins). The cost $Y_R$ is the optimal pruning cost per length including root noise, $C(R)=E Y_R$ and $L=2\sqrt[3]6$. Write $M_R$ for the spatial average of the [capped score](cart-local.md#2-a-bounded-quantity-along-one-branch) on a single path and $B(R)=E M_R\le LC(R)$. Equal bins cost 3 in these units.

Take $h=\log_2 R\ge24$. We claim
$$
 \begin{aligned}
 |B(2R)-B(R)|&\le 9.1\cdot10^6 h/R,\\
 L|C(2R)-C(R)|&\le 61\cdot10^6 h^{5/3}/R. \tag{1}
 \end{aligned}
$$
For $R+\delta$ in place of $2R$, $0\le\delta\le1$, the orders are the same. The errors in the **limiting mean profiles** have these same orders, and
$$
 \operatorname{Var} M_R=O(h^2/R),\qquad
 \operatorname{Var} Y_R=O(h^{10/3}/R).
$$

Here are bounds on the sum of absolute changes over **all further doublings**. Lengths are physical, without division by $L$.

| Mean | Starting length at least | Total change less than |
|---|---:|---:|
| $B$ | $2^{33}$ | 0.08 |
| $B$ | $2^{42}$ | 0.0003 |
| $LC$ | $2^{40}$ | 0.06 |
| $LC$ | $2^{46}$ | 0.002 |

For example, a continuum lower bound of 3.09 on $B$ throughout $[2^{33},2^{34}]$ would give a gap of at least 0.01 over equal bins at all larger lengths. We have no such certified bound yet.

## 2. The scale of the last comparison

Put
$$
 u=h^{1/3},\qquad r=8u,\qquad w=2r,\qquad
 n=\left\lfloor\log_2(R/(512u))\right\rfloor,\qquad T=2^{-n}R.
$$
Then $512u\le T<1024u$. Paired cuts have nominal parent lengths $s=s_j=R2^{-j}$ for $0\le j<n$. Thus $s\ge 2T\ge128r$.

On the two marginal Brownian paths of length at most $2R+1$ let $G$ require simultaneously
$$
 |W(x)-W(y)|\le3.5\sqrt h(\sqrt{|x-y|}+3/8). \tag{2}
$$
Concatenate the independent halves of the forest. Round down to mesh $1/64$, extending by one cell if needed. Test all distinct grid pairs at $3.5\sqrt h$ standard deviations and all within-cell absolute excursions from the left endpoint at $3.5\sqrt h/8$. Rounding adds at most $1/8$ to the square root of distance. By Gaussian tails and reflection the combined failure probability is at most $2^{17}R^2 e^{-6.125h}\le R^{-6}$. We never condition the next draw on $G$.

For actual length $l$ within $2r$ of $s$, or the extra initial cut at $2R$, we have $l\ge1000u$. On $G$ the interval increment has absolute value at most $3.6\sqrt{hl}$, the chord residual at most $8\sqrt{hs}$ (take $s=2R$ for the extra cut). Indeed bound the partial increment and the fraction times the whole separately. Throughout the middle half the scaled score
$$
 S=(l^2/8)v+B_I/v,\qquad v=\sqrt{1-4d^2/l^2}
$$
at displacement $d$ is positive. Its maximum $H$ satisfies $|H-l^2/8|\le10\sqrt{hl}$ by comparison with the center, and $4H/(l^2v)<0.6$. The [height transformation](cart-long.md#2-two-facts-about-large-nodes) gives at a winner
$$
 0.2d^2\le3.6\sqrt{h/l}|d|+3.5\sqrt h(\sqrt{|d|}+3/8).
$$
At $|d|=r$ the two sides divided by $u^2$ are 12.8 and at most 11.6, and the ratio of right to left decreases. A window of radius $w$ centered within $r$ of the midpoint therefore contains every true winner. Child length error is at most half the parent error plus $r$, preserving the $2r$ bound.

Also on $G$, stop each branch when its length first falls to $r$ or below. Leaves have lengths in $[2u,8u]$. The cost per length on each is at most
$$
 (8u)^2/12+3.5^2 h(1+(3/8)/\sqrt{2u})^2/(2u)\le14u^2 .
$$
Hence all ancestors above the terminal level must split in the optimal recursion, by the stopping bias alone. All have length above $16L$, so contribute zero to the capped score.

## 3. Common increments and totals

Compare A, one root of length $2R$, to B, two independent roots of length $R$. Use a fair initial half choice and $n$ fair turns. In the nearby comparison take $R+\delta$ and $R$ with no initial half choice. The following construction preserves the marginal laws **for every fixed address**.

As in [the exposure procedure](cart-recovery.md#2-expose-only-what-the-next-search-uses), expose just the strips at the ends of each current interval and the total increment $D$ on its unexamined gap. To initialize the doubling comparison use an identical window of radius $w$ around $R$ and identical totals on the two remaining gaps of length $R-w$. These three draws are independent before making the extra cut. Use the window winner in A and the deterministic boundary $R$ in B. The selected halves have common gap total. Only their inner endpoint differs, by $d_0=|\hat x-R|$, and their exposed increments differ by $E_0=|W(\hat x)-W(R)|$. In the nearby case expose an extra right strip of length $d_0=\delta$ in A, with $E_0$ its absolute increment. Use a common total on the remaining length $R$.

Center both windows at the respective midpoints **except at the last turn**. There keep A centered and shift B so that the distances of the two window centers to the endpoint retained by that turn are equal. The shift $e$ has magnitude half the incoming length difference. At each turn couple the following jointly by maximal coupling.

* The full window increments, in coordinates relative to the window center.
* The totals $P,Q$ on both exterior pieces of the gap.

Use the absolute score winner in each window. End the comparison on the first disagreement of the coupled draws or the winning coordinates. Also end it if the exposed bounds used below fail. Fill any unused pieces by their own correct conditional laws. These rules inspect only exposed information. Given that information, the two exterior pieces in each marginal have independent residual bridges. The selected cut uses just the window and totals, so this representation holds again after the turn by conditional sampling. Equivalently, induct backward from the last turn, with the correct conditional completion for each marginal at every pair of states. No leaves on an unselected branch need be coupled.

On successive centered agreements each new exposed strip is identical, the retained gap totals match, and the length difference halves. Entering step $j$ write $J_j$ for the indicator that the initially differing endpoint is still retained. It requires $j$ specified turns, so $E J_j=2^{-j}$, including $J_0=1$. On a surviving history we have
$$
 d=|l_1-l_2|=2^{-j}d_0,\qquad
 \text{sum of strip width discrepancies}=d_0J_j,\qquad
 \text{sum of strip increment discrepancies}=E=E_0J_j. \tag{3}
$$
After a successful last turn the lengths coincide. If $J_n=0$, both strips and the intervening gap total now agree. Fill that gap identically. On $G$ the actual terminal trees then translate exactly. Charge $J_n=1$ at its full probability $T/R$.

The observable checks are the length and displacement bounds, positivity and the bounds on the increments, residuals and heights above, $d_0\le r$, incoming strip widths at most $3r$, and the gap and window bounds in [the local lemma](cart-window.md#3-integrating-over-the-height). All hold on $G$ until disagreement. In detail, centered steps create strips of width at most $w+r$, and the final strips need no further search. Each exterior gap length is at least $s/2-7r\ge0.44s$, and the incoming gap length $g$ lies in $[s-8r,s+2r]\subset[0.93s,1.02s]$. Thus $|D|\le4\sqrt{hs}$. In A the window increments $V$ about zero after subtracting the gap slope obey
$$
 \sup |V|\le 3.5\sqrt h(\sqrt w+3/8)+4\sqrt{hs}\, w/(0.93s)\le18u^2.
$$

## 4. Cost of one step

### Matching the exposed data

Given an incoming pair and turn, write $a,b$ for the left and right exterior gap lengths and $X$ for the total window increment. Then $g=a+b+2w$, $Q=D-P-X$. With respect to $dP$ and a free Brownian window the joint density is
$$
 \frac{\phi_a(P)\phi_b(Q)}{\phi_g(D)}
$$
where $\phi_t$ is the centered Gaussian density of variance $t$. The two experiments use the same $D$. Interpolate linearly in $a,b$. Differentiating the log density in $a$ gives
$$
 \tfrac12[-1/a+P^2/a^2+1/g-D^2/g^2].
$$
Under this law $P/a$ is normal with mean $D/g$ and variance $\sigma^2=1/a-1/g$. Substitute $D/g+\sigma Z$ with $Z$ standard normal. Half the integrated absolute derivative of the density is at most
$$
 \tfrac12\sigma^2+\tfrac12 |D|\sigma/g\le 2(1+|D|/\sqrt s)/s .
$$
The bound for $b$ is identical. Integrate along the segment using the same geometric bounds throughout. The sum of the absolute changes of $a,b$ is at most $d+2|e|+d_0J_j\le2d+d_0J_j$. Total variation, hence probability of a failed draw, is at most
$$
 \frac2s(1+|D|/\sqrt s)(2d+d_0J_j). \tag{4}
$$

### Matching the cut

On common draws the two exterior increment discrepancies come only from the inherited strips. The [shared-window lemma](cart-window.md) bounds the conditional probability of agreement of the draws **and** passage of the checks **and** different winners by
$$
 A_s(60\eta+16e^{-16h}),\qquad
 A_s=1.1+55u^2/\sqrt s,\qquad
 \eta=2|e|+2E/s+8\sqrt h\,d/s^{3/2}+2r^2d/s^2. \tag{5}
$$
In particular the chord fluctuation of order $\sqrt{h/s}$ has acquired a factor $d/s$. The event bounded here is joint. The successful part of a maximal coupling need not itself have the original bridge law.

## 5. Summing over histories

For each fixed address include an indicator of survival with all checks so far in the following moment bounds. We use marginal path estimates with that indicator, never a moment conditional on survival.

* We have $\|d_0 1_{\rm valid}\|_2\le9$ and $E[E_0 1_{\rm valid}]\le12$. This is immediate for the nearby comparison. For the extra cut, the height comparison with the center holds on passing the initial observable checks, and $3.6\sqrt{h/(2R)}\le0.01$. Thus $t\le d_0\le2t$ for $t\ge1$ requires some Brownian gain at least $0.19t^2$ within distance $2t$ of $R$. By reflection on both sides this has probability at most $4e^{-0.009t^3}$. For the second moment of $d_0$ use $64+\sum_{t=8,16,\ldots}4t^2\cdot4e^{-0.009t^3}<81$. For $E_0$ use Doob's $L^2$ inequality on the two sides and Cauchy–Schwarz to bound its first moment by $8+\sum_{t=8,16,\ldots}\sqrt{16t}\sqrt{4e^{-0.009t^3}}<12$.
* We have $\|D1_{\rm valid}\|_2\le\sqrt s+20u^2$. In A each endpoint at level $j$ is within $(j+1)r$ of its deterministic dyadic location by midpoint induction. The gap endpoints are within $(j+5)r$. Compare with the nominal interval increment and bound the two end errors by absolute Brownian maxima on either side, extending the field if necessary. Doob gives $\sqrt s+2\sqrt{8(j+5)r}\le\sqrt s+20u^2$ since $j\le h$.

Apply Cauchy–Schwarz to (4) at fixed bits, then average (3) over the bits. The resulting probability at step $j$ is at most
$$
 54(2+20u^2/\sqrt s)/R.
$$
Similarly the expectation of $\eta$ including the survival indicator is bounded by
$$
 \frac{18T\,1_{\{j=n-1\}}+24+72\sqrt{h/s}+18r^2/s}{R}. \tag{6}
$$
Here $2^{-j}=s/R$ and $2|e|=d$ on the last step only. These estimates do not require independence of a past successful match and the address.

For clarity the sums below range over $s=2^k T$, $1\le k\le n$. We have $\sum s^{-1/2}\le2.42/\sqrt T$, $\sum s^{-1}\le1/T$ and $\sum s^{-3/2}\le1/T^{3/2}$. Thus
$$
 \begin{aligned}
 \sum A_s &\le 1.1h+55\cdot2.42u^2/\sqrt{512u}\le2.4h,\\
 \sum A_s\sqrt{h/s}&\le0.12u+0.108u^{5/2}\le0.09h,\\
 \sum A_s r^2/s&\le0.138u+0.304u^{5/2}\le0.21h.
 \end{aligned}
$$
Use $u^2\ge8$, $\sqrt u\ge1.69$ and $h\ge24$. In units of $1/R$ the total draw error is at most $300h$, the escape term at most $h$, the stale endpoint at most $124h$, and the centered terms of (5)–(6) at most $60(24\cdot2.4+72\cdot0.09+18\cdot0.21)h$. The remaining term is $1080 A_{2T}T$ with
$$
 A_{2T}T\le1127u+1245u^{5/2}\le (1127/8+1245/1.69)h.
$$
By a union bound up to the first failure,
$$
 \boxed{\Pr(G\text{ and no exact terminal match})\le10^6 h/R.} \tag{7}
$$
The last shift accounts for most of this upper bound.

## 6. From addresses to profiles

Use the [fair address average](cart-recovery.md#5-one-address-gives-the-mean). On the actual terminal node take the integral of the capped score from that node down, divided by $T$ and clipped at 9, or its optimal total cost including root noise divided by $T$ and clipped at $15u^2$. The clips are inactive on $G$ since the lengths are at most $T+2r$. By §2 the averages over all addresses there give $M_{2R},Y_{2R}$ and the means of the two respective half-root values. For nearby lengths the longer root's average needs a final multiplier $R/(R+\delta)$.

To discard exceptions use $\sup_{a\ge1}\|Y_a\|_2\le500$. Indeed the [width-one pruning](cart-long.md#2-two-facts-about-large-nodes) has cost density at most $1+16\operatorname{osc}_{[x-1,x+1]}(W)^2$. The oscillation has fourth moment bounded by $16(4/3)^4\cdot12<610$ by Doob, so Jensen gives the claim. The same argument gives a finite uniform fourth moment of $Y_a$.

Each marginal path has its correct law at every fixed address. Replace its true statistic by the address average on its own good event before comparing the clipped observables. The latter coincide on $G$ and exact match. Writing $p=10^6h/R$, the resulting bounds are
$$
 |B(2R)-B(R)|\le9p+40R^{-6},\qquad
 L|C(2R)-C(R)|\le60u^2p+10^4R^{-3}
$$
by Cauchy–Schwarz on the exceptions and $L<4$. This proves (1). The nearby comparison has the same orders since restoring the denominator costs $O(1/R)$ in expectation.

For two independent addresses in the same tree, use the same construction on their shared prefix. Every centered comparison works for **both** children since both exterior totals are coupled. After divergence the two pairs of residual gaps can be treated separately by conditional independence within each marginal, including if the initial half choices differ. If the first different turn is the final one, pay the entire probability, at most $2^{-n}$. Otherwise each address uses its usual comparison until the first failure. A union bound over the two paths gives error probability $O(h/R)$. This also covers equal addresses. Products of the clipped observables therefore have expectation differences $O(h/R)$ and $O(h^{7/3}/R)$ respectively. These compare the second moment at $2R$ with the second moment of the mean of **independent** copies at $R$, by averaging over the address pair and using the fourth moment on exceptions. Together with (1) this gives
$$
 v(2R)\le v(R)/2+O(h^q/R),\qquad q=1\text{ or }7/3.
$$
Multiply by $2R$ and sum from a fixed octave to obtain $v(R)=O(h^{q+1}/R)$.

For (1) both continuous envelopes decrease with $R$ and contract on doubling by at most $\frac12(25/24)^2<0.55$. Divide the envelopes by $1-0.55$ to obtain the table in §1 and uniform convergence along dyadic rays. For a phase increment $t$ near zero choose representatives $R,2^t R$ of order $1/|t|$ at distance at most one. As in [the profile construction](cart-long.md#5-passing-to-the-limit), the nearby and tail bounds give a modulus $O(|t|\log^q(1/|t|))$, with $q=1$ for $B$ and $5/3$ for $LC$.

## 7. Scope

[CartWindow.lean](../lean/HaarRisk/CartWindow.lean) handles deterministic score comparisons and the change of variables for a fixed rough path. [CartCancel.lean](../lean/HaarRisk/CartCancel.lean) checks the algebra of the exposure and the error budget, including the numerical cutoffs and a conditional gap test. The Brownian estimates, coupling, construction of the Gaussian envelope, and passage from one or two addresses to expectations are paper arguments. See the [build and audit commands](cart-status.md#what-to-verify-next).
