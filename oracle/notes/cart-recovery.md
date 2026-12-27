# How a CART branch forgets earlier disagreements

*Paper argument by an AI agent, awaiting review. Brownian model only. The sign of the comparison with equal bins is open.*

A [later one-pass argument](cart-cancel.md) uses cancellation of common chord errors and gives smaller cutoffs.

The [first coupling](cart-long.md) discards a branch after one failed cut test. We can try again. The information to carry forward consists of the exposed strips at the two endpoints and the **total increment on the unexamined gap**. The gap shrinks and its increment discrepancy contracts. When both strips have been replaced, we have a chance to match the whole remaining subtree exactly.

## 1. Conclusions

Keep the [single-root conventions](cart-long.md#1-statement-and-consequence-for-equal-bins). Let $Y_R$ be optimal pruning cost per length, $C(R)=E Y_R$, $L=2\sqrt[3]6$. Let $M_R$ be the spatial average on one path of the [branch score](cart-local.md#2-a-bounded-quantity-along-one-branch) capped at 8, and $B(R)=E M_R\le LC(R)$.

**Claim.** For $f=C,B$, every $0<\alpha<1$ and $0\le u\le1$,
$$
 |f(2R)-f(R)|+|f(R+u)-f(R)|=O_\alpha(R^{-\alpha}). \tag{1}
$$
Consequently each mean has a one-periodic profile in $\log_2 R$ with error $O_\alpha(R^{-\alpha})$, Hölder continuous of every order below one. Also
$$
 \operatorname{Var}(Y_R)+\operatorname{Var}(M_R)=O_\alpha(R^{-\alpha}).
$$
The argument compares moments using one or two randomly selected addresses. It makes no corresponding assertion about a coupling of all branches at once.

[Tracking the constants](#7-explicit-tail-budgets) gives the following absolute budgets, in units where equal bins cost 3.
$$
 \begin{array}{ll}
 R\ge2^{96}: &\sum_{j\ge0}|B(2^{j+1}R)-B(2^jR)|<0.0003,\\
 R\ge2^{128}: &L\sum_{j\ge0}|C(2^{j+1}R)-C(2^jR)|<0.002 .
 \end{array} \tag{2}
$$
These are improvements over the [first cutoff](cart-tail.md), still impractical for direct integration. Neither bound supplies a lower estimate on the starting octave.

## 2. Expose only what the next search uses

Write $h=\log R\ge64$ and $w=16h$. Compare A, one $2R$ root, to B, two independent $R$ roots. First make an extra split in A and pair its two children to B's two roots. For the nearby-length comparison start with roots $R+u$ and $R$ and no extra split. Nominal lengths are $s=R2^{-j}$ at level $j$, starting at zero. Stop at a fixed level $n$ with $T=R2^{-n}\ge h^5$. Choose fair bits for the nominal addresses independently of the data, including the initial choice of half for the doubling experiment. We will weight terminal costs by their actual sizes when appropriate.

### Localization and observable checks

On each marginal Brownian path require
$$
 |W(x)-W(y)|\le32\sqrt{h(1+|x-y|)}. \tag{3}
$$
As in [the oscillation estimate](cart-tail.md#1-keeping-the-large-node-estimates-explicit), the union of failures costs at most $R^{-10}$, also for $h\ge64$ by the same integer-pair bound. We only use this event to verify localization and bound the final exceptional contribution.

For length $l$ within $5h$ of $s\ge T$, the scaled signed score at distance $d$ from the midpoint is
$$
 (l^2/8)v+B_I/v,\qquad v=\sqrt{1-4d^2/l^2}.
$$
On (3) it is positive over the middle half. At its maximizing point
$$
 0.2d^2\le46\sqrt{h/l}|d|+32\sqrt{h(1+|d|)}
$$
by the [height transformation](cart-long.md#2-two-facts-about-large-nodes), since $|H-l^2/8|\le120\sqrt{lh}$ for the maximum $H$ and $4H/(l^2v)<0.6$. Division by $d^2$ excludes $|d|\ge2h$ for $h\ge64$. Thus any radius-$w$ window whose center is within $5h$ of the midpoint contains the true winner. Child length errors are at most half the parent error plus $2h$, preserving the $5h$ bound. The same estimates start the extra split at length $2R$.

For the actual sampling procedure use the absolute winner **inside the window**. Abort the comparison if the local signed score is not everywhere positive, $|d|>2h$ at the winner, $|\Delta_I W|>46\sqrt{lh}$ or $|H-l^2/8|>120\sqrt{lh}$. These tests use only revealed data. On passing, the derivative of the smooth part $G$ in the height transformation satisfies throughout the window
$$
 |G'(x)+d/2|
 \le46\sqrt{h/l}+560|d|\sqrt h/l^{3/2}+2|d|^3/l^2
 \le55\sqrt{h/s}. \tag{4}
$$
Here $|d|\le21h$, $s\ge h^5$. All ancestors above level $n$ have length greater than $16L$, and on (3) must split under optimal pruning because the width-one pruning costs at most $40000h$ per length.

### The conditional state

At each incoming interval keep its length, the full increments on the two exposed strips at the ends (each width at most $2w$), and the total increment $D$ in the remaining gap of length $g$. Also abort if the length or strip bounds fail or $|D|>50\sqrt{s h}$. No abort occurs on (3).

The extra split can be initialized by revealing a central window about $R$ and the increments across the two gaps of length $R-w$. Use these same data for the nominal halves in B, cutting the window into two at $R$. The corresponding gaps have identical totals at level zero. In the nearby-length case take the same total on $[0,R]$ and expose the extra strip of width $u$ in A.

Given a state, place the next width-$2w$ window inside the gap. Let $a$ be the distance from the gap endpoint on the side being kept to the near edge of the window. Draw the window total $X$ and the retained-side gap total $D_+$ by
$$
 X\sim N\left(\frac{2wD}{g},\,2w(1-2w/g)\right),\qquad
 D_+\mid X\sim N\left(\rho(D-X),\, (g-2w)\rho(1-\rho)\right),
 \quad \rho=\frac a{g-2w}. \tag{5}
$$
The other total is $D-X-D_+$. Add an independent standard Brownian bridge of duration $2w$ to the chord of $X$ in the window. This gives everything needed to compute the score there. The retained child inherits its outer strip, the portion of the window between the cut and the near edge, and the gap of length $a$ and total $D_+$.

These are the Gaussian conditional laws for a bridge on the incoming gap. Within a marginal, the remaining holes are independent bridges given their totals. To justify adaptive coupling, fix the bits. At each step the window choices may use the joint revealed history, including the next direction. For either marginal and any such fixed placement, drawing (5) and filling all residual holes with independent bridges gives back exactly the incoming bridge. By backward induction this remains true if those fills are instead made by later coupled steps, with ordinary fills on abort. In particular the marginal data law given the bits is unchanged, and the two roots within B are independent. All concentration estimates below condition only on revealed history. Testing whether the provisional winner beat all unobserved competitors during the construction would spoil this argument.

## 3. Two estimates for a paired step

Use a prime for B and $\Delta=|D-D'|$. Couple each normal pair in (5) so its probability of differing equals total variation and its expected absolute difference is at most
$$
 |\mu-\mu'|+|\sigma-\sigma'| \tag{6}
$$
for means $\mu$ and standard deviations $\sigma$. To get both at once, match the common density on the diagonal and pair the two residual laws by quantiles. In one dimension the mean absolute distance under this coupling is the integral of the absolute difference of the two distribution functions. Indeed at each threshold the residual quantile coupling crosses it in at most one direction. This integral is a lower bound on the distance for any coupling by integrating crossing probabilities. Apply the common-standard-normal coupling for the upper bound (6). Total variation is at most (6) divided by $\min(\sigma,\sigma')$, by integrating the normal density derivatives in mean and scale. The half $L^1$ norms in standard units are $E|Z|/2$ and $E|Z^2-1|/2$, both at most one.

**Gap totals.** Use the same bridge in both windows. For any allowed placement, conditionally on the incoming states and turn,
$$
 \begin{split}
 E|D_+-D'_+| &\le \Delta/2+16000 h^{3/2}/\sqrt s,\\
 \Pr(D_+\ne D'_+) &\le 2\Delta/\sqrt s+40000 h^{3/2}/s. \tag{7}
 \end{split}
$$
These are before discarding any samples. Here are details of the constants.

* $s-70h\le g\le s+5h$. Each window mean has magnitude at most $1700h^{3/2}/\sqrt s$, and its standard deviation lies between $5\sqrt h$ and $\sqrt{32h}$, within $200h^{3/2}/s$ of the latter. Thus $E|X-X'|\le4000h^{3/2}/\sqrt s$, $E|X|\le7\sqrt h$ and $\Pr(X\ne X')\le800h/\sqrt s$. For $E|X|$ use the square root of the second moment, since $32+1700^2 h^2/s\le49$. The law of the A window increments has total variation at most $400h/\sqrt s$ from free Brownian increments, since the conditional bridge is identical in law.
* $|a-s/2|\le56h$ and $|(g-2w)-s|\le102h$. Thus $|\rho-1/2|\le120h/s$. The conditional standard deviation of $D_+$ is at least $0.49\sqrt s$ and within $100h/\sqrt s$ of $\sqrt s/2$ by $\rho(1-\rho)=1/4-(\rho-1/2)^2$.
* In the difference of the conditional means, separate $(D-D')/2$, $-(X-X')/2$ and the two terms with coefficients $\rho-1/2,\rho'-1/2$. Each $E|D-X|$ is at most $51\sqrt{s h}$. Substitution in (6) gives the first line of (7). Dividing the same estimate by $0.49\sqrt s$ gives the second.

**New strips.** In A center the window at the midpoint. In B let the center be displaced by absolute distance $e\le5h$ from its midpoint. The probability of passing the observable checks but failing to obtain the same winning coordinate relative to the two windows with identical window increments is at most
$$
 18e+1600 h/\sqrt s . \tag{8}
$$
Indeed, discard differing $X$'s and pay the stated variation cost for testing the A window against free Brownian increments. For a free window centered at zero extend to a two-sided Brownian motion. Apply the [linear jump bound](cart-jumps.md) at centers $\pm\eta$, $\eta=e+120\sqrt{h/s}$. If both optimizers agree and lie in the window, the derivative comparison (4) forces both local winners to be that point. This uses the strict secant comparison on the window, regardless of the chords or heights in the two scores. For the bound one only needs $\eta<1/2$, since otherwise the right side of (8) already exceeds one. The two parabolic winners escape the window with probability at most $16\exp(-w^3/256)\le R^{-10}$ by reflection on dyadic annuli. The sum of $1200h/\sqrt s$, $18\eta$ and this tail is bounded by (8). We used a union bound, without conditioning the window on agreement of totals or survival of local tests.

## 4. Retrying after a miss

Call a pair **joined** when lengths, both strips with all their increments, and gap totals agree. Fill the two remaining gaps identically, making the whole subtrees exact translates. A pair that is neither joined nor aborted is **open**. At any level write
$$
 p=\Pr(\text{open}),\quad d=E[\Delta\,1_{\rm open}],\qquad
 \Phi=p+d/(100\sqrt h).
$$
Initially $\Phi\le1$. Aborted trials are accounted for separately through (3).

Use a block of $t\ge1$ paired steps ending at nominal length $V\ge h^5$. On the first $t-1$ steps center both windows at the respective midpoints. At the last step move the B center so its distance to the endpoint being kept equals the corresponding A distance. The displacement is half the current length difference, at most $5h$. In particular all windows fit inside their gaps. We claim
$$
 \boxed{\displaystyle
 \Phi_{\rm end}\le \left(200h\,2^{-t}+\frac{6000h}{\sqrt V}\right)\Phi_{\rm start}.} \tag{9}
$$

Fix an open starting history, with gap discrepancy $\Delta_0$. Each centered success in (8) halves the length difference exactly since the signed offsets are equal. Hence before the final cut, on preceding successes, $e\le10h\,2^{-t}$. A final success gives equal child lengths. Every successful step supplies an identical new strip, so if both directions occur then both old strips have been replaced. The chance of seeing just one direction is $2^{1-t}$. Bits beyond a block boundary have not been used in its incoming history.

Sum (8) until the first failed strip comparison, using $\sum_{\rm steps}s^{-1/2}\le(1+\sqrt2)/\sqrt V$. The probability of a failed comparison before abort is at most $180h\,2^{-t}+4000h/\sqrt V$. The last gap must also agree. Iterating the first line of (7), even after a failed comparison and with zero discrepancy charged after joining or abort, gives at step $i\le t$
$$
 E[\Delta_i1_{\rm open}\mid\text{start}]
 \le2^{-i}\Delta_0+40000 h^{3/2}/\sqrt V .
$$
Applying the second line at the last step bounds the extra probability by $4\cdot2^{-t}\Delta_0/\sqrt V+120000 h^{3/2}/V$. Since $\sqrt V\ge h^{5/2}$, averaging gives
$$
 \begin{split}
 p_{\rm end}&\le(200h\,2^{-t}+5000h/\sqrt V)p_{\rm start}
             +4\cdot 2^{-t}d_{\rm start}/\sqrt V,\\
 d_{\rm end}&\le2^{-t}d_{\rm start}
               +40000h^{3/2}p_{\rm start}/\sqrt V .
 \end{split} \tag{10}
$$
Adding with the displayed weight proves (9). The discrepancy term is essential. Conditioning the gap totals on a failed match could give large errors in the next block. We control their unconditioned first moment including the indicator of still being open.

## 5. One address gives the mean

Fair addresses give equal weight to nodes of different lengths. Correct for this as follows. For the cost, place at the level-$n$ node its true optimal total cost including its own root noise, divided by $T$ and clipped at $10^5h$. For the branch statistic, integrate the capped score restricted to descendants including that node over the node's interval, divide by $T$ and clip at 9. Use actual CART nodes to define these observables on all paths.

On (3), provisional cuts followed along the sampled address are true cuts. All frontier lengths are in $[T-5h,T+5h]$, also on addresses not sampled, by the deterministic localization. The clips are inactive there. Averaging the observables over fair addresses gives $Y_{2R}$ and $M_{2R}$ in A and the averages of the two corresponding half-root statistics in B. Indeed the number of addresses is $2R/T$, the upper nodes must split and none contributes to the branch score. For nearby lengths the common normalization is $R$, so multiply the longer root's average by $R/(R+u)$ at the end.

For every fixed address the adaptive procedure preserves the marginal Brownian laws. Thus the expectations of these address observables can be compared using the matching probabilities even though different addresses use different couplings. Joined states give identical observables on (3). Off (3) the observables remain bounded. The true cost per length is bounded by the stopping cost per length with $L^2$ norm at most $R^2$ for the roots here. In taking the address average, the error from clipping or localization can be bounded on each marginal path before averaging over that marginal. Thus for doubling, if $\phi$ is the product of the factors in (9),
$$
 \begin{split}
 |B(2R)-B(R)|&\le9\phi+40R^{-10},\\
 L|C(2R)-C(R)|&\le4\cdot10^5h\,\phi+20R^{-3}. \tag{11}
 \end{split}
$$
For nearby lengths restoring the denominator costs $O(h/R)$.

Take any fixed positive integer $b$ and run $b$ blocks of $t=\lfloor(\log_2 R)/(b+2)\rfloor$ steps. Every terminal nominal length is at least $2^{2t}$, eventually greater than $h^5$. Consequently
$$
 \phi\le(6200h\,2^{-t})^b=O_b(h^b R^{-b/(b+2)}).
$$
Choosing $b/(b+2)>\alpha$ proves (1). The [geometric sum and nearby-phase argument](cart-long.md#5-passing-to-the-limit) then gives the profile assertions.

## 6. Two addresses give concentration

For the second moment of an address average use two independent fair addresses in the **same** tree. Before their first different bit generate just the shared branch. At the divergence step use the first address's placement and coupling and give the other child the complementary gap total from (5). The two residual gaps within each marginal are conditionally independent. After divergence apply the one-address construction separately on those gaps. When the initial half choices already differ, the initialization supplies two such gaps directly. Once joined, fill the entire remaining pair identically, even if the addresses have yet to diverge.

Condition on the index of the first different bit, including the possibility of none. The first address is still fair, as is the common prefix, and both suffixes after divergence have fresh fair bits. The placement at divergence could be wrong for the other address. Allow the **entire block** containing it a constant factor in place of (9). Here are details. Open probability cannot increase, discounting aborts. At divergence the complementary total is $D-X-D_+$, so its expected discrepancy is at most
$$
 1.5\Delta+20000h^{3/2}/\sqrt s
$$
by (7) and the bound on $E|X-X'|$. The same local observable checks and geometry apply to the other child. At all other steps (7) controls its discrepancy. Iterating on both sides of that one step bounds $d_{\rm end}$ by $1.5d_{\rm start}+120000h^{3/2}p_{\rm start}/\sqrt V$. Thus $\Phi_{\rm end}\le 3\Phi_{\rm start}$ for that block. No independence between the successes of the two addresses is used.

For the equal-block choice, the probability of either address still being open is therefore $O_b((6200h\,2^{-t})^{b-1})$. Products of clipped observables cost at most $10^{10}h^2$. Off (3) use the uniform fourth moment from [the width-one pruning](cart-long.md#2-two-facts-about-large-nodes) and Cauchy–Schwarz. For any $\alpha<1$ take $(b-1)/(b+2)>\alpha$. The second moment of each statistic at $2R$ differs by $O_\alpha(R^{-\alpha})$ from the second moment of the mean of two independent copies at $R$. With (1) this gives, for either variance,
$$
 v(2R)\le v(R)/2+O_\alpha(R^{-\alpha}).
$$
Iteration gives the claimed rate. In particular the standard deviations are $O_\alpha(R^{-\alpha/2})$.

## 7. Explicit tail budgets

For each row set $R=2^{m+x}$ with $x\ge0$. Choose the block lengths as follows, adding $\lfloor x/3\rfloor$ to the **first** length only.

| Statistic | $m$ | Base step counts | Lower bounds for the base $\sqrt V$ |
|---|---:|---|---|
| $B$ | 96 | 29, 19 | $2^{33},2^{24}$ |
| $LC$ | 128 | 40, 26, 17 | $2^{44},2^{31},2^{22}$ |

The square roots are at least these entries times $2^{x/3}$, so $V\ge h^5$ throughout by checking at $x=0$ and comparing log derivatives. Bound the first factor in (9) by $h2^{-x/3}$ times $400\cdot2^{-t_1}+6000\cdot 2^{-a_1}$, where $t_i$ is a base count and $a_i$ a displayed exponent. Bound subsequent factors by $h$ times $200\cdot2^{-t_i}+6000\cdot2^{-a_i}$.

At $x=0$ use $h\le67,89$ respectively. The main terms of (11) are at most $0.00005$ and $0.00031$ using these envelopes. For instance the latter is bounded by
$$
 4\cdot10^5\,89^4
 (400/2^{40}+6000/2^{44})
 (200/2^{26}+6000/2^{31})
 (200/2^{17}+6000/2^{22}).
$$
On each further doubling the continuous envelope decreases by a factor at most $2^{-1/3}(1+1/96)^4<0.83$ for both rows. The same ratio bound holds for the exceptional terms, each initially below $10^{-8}$. Summing geometric series gives (2). In particular the [finite test](cart-finite.md) at $b=2^{128}$ matched blocks would suffice for the full risk. The number of signal points is still prohibitive.

## 8. What remains

The [simulation](../sim/cart/README.md#recovery-after-a-disagreement) tests repeated attempts with three steps per block and a fixed radius. Its paired windows, mesh resolution and normal coupling are illustrative. The proof above uses continuum windows, growing radius and a coupling controlling both total variation and expected distance. The derivation of (9) is independent of the simulated recovery probabilities. The most expensive remaining estimates are worst-case control of the chord on the whole root and the comparison with a free parabola even when the two chord errors are nearly the same.

## Lean scope

[CartRecovery.lean](../lean/HaarRisk/CartRecovery.lean) verifies the side-mean inequality, iteration of a halving bound with additive error, and the implication from the two bounds (10) to the contraction (9) and its product over successive blocks. It checks the two numerical envelopes at the base scale, the ratio arithmetic and a conditional gap implication. The Gaussian coupling, jump bound, estimates (7), (8), (10), address averaging and the derivation of the asymptotic rates are on paper. See [build and audit instructions](cart-status.md#what-to-verify-next).
