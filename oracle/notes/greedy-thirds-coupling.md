# One start versus three starts at a common location

**Paper argument.** For unrestricted greedy splitting the two starting rules beat each other locally on sets of positive length, with positive probability at a uniform mark, even as the root grows. Each sign persists on a positive fraction of disjoint deterministic intervals with probability tending to one. This gives a strict first-order improvement over **both** starting rules by a local restart. It does not decide the sign of their mean difference. The constants may be extremely small.

The construction uses the exterior conditioning idea in [the finite certificate, Section 5](greedy-certificate.md). It needs neither the phase formula nor a proof of uniqueness of the limiting entrance.

## Statements

Use a Brownian path $Z$ on $[0,T]$ of variance rate $v\in[1/2,3/2]$. Use the same input for the tree from one root and the forest from three equal roots, denoting the outputs by superscripts 1 and 3. Each bin $[a,b]$ of length $l$ has cost
$$
 V=\frac{l^3}{12}+\frac{(\Delta Z)^2}{l}.
$$
Two local versions of the loss at $t\in[a,b]$ are
$$
 Y(t)=l^2/12+(\Delta Z/l)^2,\qquad
 y(t)=\left(\Delta Z/l+(a+b)/2-t\right)^2.
$$
Each integrates to $V$ on the bin. Use limits along the marked branch if necessary. These exist because a positive cut changes the noise slope by at most half the discarded length. On any fixed subtree these functions are uniformly bounded over depth, so the identity for integrated costs survives in the limit.

Choose a sufficiently large **fixed** $L_0$. Write $T=3L\,2^j$ with $L_0\le L<2L_0$. Divide $[0,T]$ into the $2^j$ nominal blocks of length $3L$. There are constants $p,\gamma>0$, independent of $T$ and $v$, such that with probability tending to one, at least a fraction $p$ of the blocks $D$ satisfy both
$$
 \int_D (Y^{(1)}-Y^{(3)})\,dt\ge\gamma L^3,\qquad
 \int_D (y^{(1)}-y^{(3)})\,dt\ge\gamma L^3. \tag{1}
$$
At least a fraction $p$ satisfy the reversed inequalities with 1 and 3 interchanged. For either local loss, each sign with a fixed positive margin occurs on a positive fraction of the total length with high probability. The gap of the two local losses at a uniform mark cannot converge to zero in probability, even if the full integrated losses per length approach the same number.

These assertions also hold for $f(x)=1/2+x$, $T=n^{1/3}$, using the sample and the two unrestricted fits to $f$ or to the same estimated line $g(x)=1+\widehat b(x-1/2)$ of [the transfer note](greedy-transfer-audit.md). The true pointwise loss in the display is then
$$
 y^{(i)}(t)=T^2(H^{(i)}(t/T)-f(t/T))^2 .
$$
For $Y$ average this squared error over the containing bin. Use observed masses relative to global $n$. All conclusions hold also on restricting the fractions to blocks within any fixed subinterval of positive relative length.

## Two deterministic paths giving opposite signs

Use positions in units of $L$ and path heights, after an additive shift, in units of $L^2$. This divides costs by $L^3$ and leaves cut choices unchanged. The common nominal block becomes $[0,3]$. Its one-root version begins on that interval, while its three-root version begins on $[0,1],[1,2],[2,3]$. For an interval of length $l$ the split gain at offset $u$ is
$$
 D(u)=lu(l-u)/4-l R(u)^2/[u(l-u)],
$$
where $R$ is residual from the endpoint chord. The second term subtracted here is the increase in mass energy $(\Delta Z)^2/l$, which can never be recovered by further subdivision.

1. **Three starts win.** Set the path equal to $0.33$ on $[1.01,1.99]$, zero off $[1.002,1.998]$, with linear ramps. On $[0,3]$ the midpoint gains $27/16-4(0.33)^2/3=1.5423$. Off the plateau the bias gain alone is at most $3(1.01)(1.99)/4<1.508$. Therefore the whole-interval cut incurs mass energy at least $4(0.33)^2/3=0.1452$. The central third alone has unsplit cost $1/12$. The two outer thirds are flat and repeated midpoint cuts drive their costs to zero.
2. **One start wins.** Set the path equal to $0.06$ on $[0.254,0.746]$, zero off $[0.25,0.75]$, with linear ramps. On the first third the midpoint gains $0.0481$, strictly above the bias gain anywhere off its plateau. This first third therefore incurs at least $0.0144$ in mass energy. On the whole block the first cut is exactly $1.5$, then the left child cuts exactly at $0.75$, because each midpoint has zero chord residual. On $[0,0.75]$ the next best split costs no more than cutting at $0.25$, which gives
$$
 (0.25^3+0.5^3)/12=0.01171875.
$$
The rest consists of flat intervals $[0.75,1.5]$ and $[1.5,3]$.

For either path five generations in each of the specified flat intervals leave combined cost less than $0.0004$. The strict gap at these finite stages exceeds $0.002$ in both examples, with the more expensive side bounded below at *every* later stage by mass energy. All bounds persist with gap $0.0015$ for sufficiently small uniform path and endpoint perturbations, even with vanishing jumps and either choice at a jump. Indeed the required zero-residual midpoint cuts are strict unique maxima, so their locations and heights converge under these perturbations. One can use an interior competitor approaching $0.25$ for the last upper bound in the second example. For the lower bounds the strict bias exclusion keeps the selected cut on the plateau, away from the endpoints. No assumption on the subsequent cuts is needed.

For a conservative explicit tolerance take $\eta=10^{-48}$ or smaller. To check it, both templates are 50-Lipschitz. Whenever a required exact midpoint has zero chord residual and the two current endpoint errors are at most $e\ge\eta$, the perturbed midpoint residual is at most $102e$. The relevant parent lengths are at least $0.02$, so the midpoint gain is positive for $e\le10^{-12}$ and any maximizing displacement from the perturbed midpoint is at most $4(102e)/0.02$. Thus a new endpoint error is bounded by $30000e$. No more than seven such generations are used. The resulting errors are below $10^{-15}$. Testing the fixed $0.25$ competitor in the second example after these perturbations and evaluating the other flat terminal intervals involve lengths in $[0.02,3.01]$ and endpoint heights differing from the unperturbed ones by at most $10^{-12}$. The change of each upper-bound cost is below $10^{-10}$ by the formula for $V$, and there are fewer than 100 terms. For the first-cut exclusions in either example the midpoint gain and the bias gain off the plateau change by less than $10^{-10}$ by the same bounds (the bias expression has no denominator). On the plateau the penalty is bounded below by four times the square of the plateau height minus endpoint and path errors, divided by the perturbed length, i.e. at least $4(A-10^{-12})^2/(l+10^{-12})$ for nominal height $A$ and length $l$. These errors preserve the quoted strict margins.

Allow actual root endpoints to differ from each nominal one by at most $\eta$, allowing different errors in the two rules. The above comparison is first between the costs on the respective actual intervals. It applies also to the comparison formed by **restarting one of these intervals with the other rule**, since a perturbation of the whole interval's endpoints by at most $\eta$ perturbs its own trisection points by at most $\eta$.

To pass to the two integrals on the *same* nominal block, require also that the adjacent whole and third cells at either end are present with endpoints within $\eta$ and that the path throughout $[-4,7]$ is within $\eta$ of the template extended by zero. For $\eta<0.01$ all these actual initial cells have length between $0.98$ and $3.02$ and initial slope of magnitude at most 1. The slope telescoping bound implies $0\le Y,y\le 25$ on every descendant. Moving the integrations to $[0,3]$ thus costs at most $100\eta$ in either comparison. Fix $\eta$ small enough for a remaining gap of at least $0.001$. This bounds the errors in strips even if arbitrarily many descendants occur there. For a gap of $\gamma$ on $[0,3]$, with individual losses bounded by 25, the subset on which the pointwise difference is at least $\gamma/6$ has length at least $\gamma/50$. This applies separately to $Y$ and $y$.

## The two grids and the exterior

Index the large blocks by $i=0,\ldots,2^j-1$. In the one-start tree a depth-$j$ word has nominal length $3L$. In the three-start forest a depth-$j$ word **in its own tree** has nominal length $L$. Concatenate those three lists in spatial order. The three consecutive words $3i,3i+1,3i+2$ line up nominally with the whole word $i$. This alignment is exact even if they cross an original boundary of the forest. At all coarser generations the nominal endpoints and midpoints of both constructions are multiples of $L$.

For each interior block track the whole word and its immediate neighbors and the three corresponding small words and their two immediate exterior neighbors, eight words in total. The following controls ensure that all these words exist, with endpoints within $\eta L$ of their nominal endpoints, for every greedy choice. Use the path in physical $t$ coordinates. For every ancestor of these words of nominal length $l$ enlarge the nominal interval by
$$
 h(l)=1000\,l^{-1/4}
$$
on both sides, restricting to the root when necessary. Remove the open interval $J$ whose coordinates relative to this block, in units of $L$, are
$$
 (1.001,1.999) \text{ in the first example},\qquad (0.2,0.8) \text{ in the second}.
$$
Require the oscillation over the remaining part of that window to be at most $l^{3/4}$. Choose $L_0$ so large that $h(L)/L<\min(\eta,0.0005)$.

Suppose the actual endpoint errors are at most $h(l)$. The two endpoints and the actual midpoint are all outside $J$, so the midpoint residual has magnitude at most $l^{3/4}$. For actual length $r\ge l/2$ the gain there is positive for large $L_0$. A cut displaced by $u$ from that midpoint loses $ru^2/4$ in bias gain and can save at most $4 l^{3/2}/r$ in mass penalty. Thus every selected cut has $|u|\le 8l^{-1/4}$, and the endpoint errors passed on are bounded by
$$
 h(l)+8l^{-1/4}\le h(l/2).
$$
Induct from the roots. This argument is uniform over all fillings of $J$ and uses either limiting value at a jump. It also applies to adjacent words, whose ancestors may include this very block. The template is supported strictly inside $J$.

## Positive density for both signs

First consider Brownian input. For either template require the exterior controls just described with each oscillation threshold halved. Require also that on the local window $[-4,7]$ in block coordinates, outside $J$, the path relative to its value at the block origin stay within $\eta L^2/4$ of zero. The probability of these exterior conditions is at least $1/2$ by taking $L_0$ large. Indeed the full-window oscillations have fixed $q$th moments bounded by $C_q l^{q/2}$, and there are a bounded number of ancestors per dyadic scale. The sum of failure probabilities is at most $C_q L^{-q/4}$ plus the local window failure, which tends uniformly to zero with $L_0$.

Condition on the exterior and fill $J$ by its bridge. The chord is small, and the remaining bridge on the normalized coordinates has multiplier $\sqrt v L^{-3/2}$. There is a common probability $p_0>0$ of approximating the template to within $\eta/4$ in uniform norm by the centered bridge, because the template vanishes at the endpoints and the multipliers lie in a compact subset of $(0,\infty)$. This uses Brownian bridge full support and a finite subcover. Hence with probability at least $p_0/2$ the full local template error is at most $\eta/2$ and the halved exterior bounds hold. This works for each sign with the same lower bound, taking the smaller of two positive numbers. Shrinking $\eta$ and then increasing $L_0$ as needed preserves positivity. There is no subtraction of the unconditional probability of a bad ancestor from a rare local probability here.

The passage from a marginal probability to a positive fraction needs some care, particularly for the empirical problem. Keep only ancestor controls for the first $d$ levels going up from each word, with $d$ fixed. Give a block a score in $[0,1]$ equal to one if the local template error and retained oscillations meet the halved bounds, and zero if any full bound is exceeded. For example, use the continuous piecewise linear function of the maximum ratio to the full bounds that is one up through $1/2$ and decreases to zero at 1. The local template error uses **all** of $[-4,7]$. As a functional of the input path the score depends only on increments in a neighborhood of radius $O(2^d L)$ of the block. Ignore the $O(2^d)$ boundary blocks where the neighborhood touches a root boundary of either rule. Brownian expected scores are at least $p_0/2$. The variance of their average tends to zero since only $O(2^d)$ other blocks overlap any such neighborhood.

For empirical input and either pilot, put $c=1$ or $c=\max(\widehat b,1/2)$, and use
$$
 Z(t)=c^{-1}\left\{\frac{N[0,t/T)-nF(t/T)}T
                 +T^2(F-F_c)(t/T)\right\},
$$
with $F_c$ the cumulative fitted line of slope $c$. Include both limiting values at jumps. As in [the transfer note](greedy-transfer-audit.md), the bin cost is $n/c^2$ times integrated squared error against that line. The actual normalized squared error in the $t$ coordinate is $c^2 y(t)$. On a deterministic window of length $l\ge1$ the oscillation has $q$th moment at most $C_q l^{q/2}$, including the fitted drift. Indeed the centered count bound follows by symmetrizing and applying the maximal inequality for partial sums of independent signs conditional on the window count, of mean at most $1.5 T^2 l$. The drift oscillation is at most $\sqrt n |c-1| l/(2\sqrt T)$ before division by $c$, with all fixed moments of $\sqrt n|c-1|$ bounded.

For fixed $d$ the expected empirical scores are eventually at least $p_0/3$ uniformly over retained blocks, and pairs of scores from disjoint neighborhoods have covariance $o(1)$ uniformly. To see this, take any sequence of one or two retained neighborhoods. Pass to a subsequence on which $L$, their macroscopic centers and the finitely many nominal ancestor words relative to their centers converge (the discrete configurations can be fixed). Centered window increments converge locally to Brownian motion of variance rate $f$ at the limiting center. For disjoint neighborhoods the limits are independent even when the limiting centers coincide. Indeed each window mass is $O(1/T)$, and the covariance of disjoint counts divided by $T^2$ is $O(1/T)$. The multinomial CLT applies since jumps are $1/T$. Conditionally on the window counts, the two sets of locations are independent and their empirical bridges after the conditional CDF transform converge to independent Brownian bridges. The conditional CDFs tend to linear ones and the fitted drift increments vanish in probability on these fixed windows. This proves the asserted joint convergence with a continuous limit, so the scores converge in distribution and moments. All exterior windows retain both sides of the removed interval if they cross it, and their endpoints vary continuously in this normalization (nominal endpoints lie on the integer grid and the enlargements are smaller than the margin to $J$). The same variance argument as before now gives concentration of the mean score. The clipping at $1/2$ can be removed on an event of probability tending to one.

In either model the expected fraction of blocks failing any **omitted** full exterior bound is at most $C_q(2^d L_0)^{-q/4}$ by the moment estimate. For fixed $d$, the mean score exceeds $p_0/4$ with probability tending to one. Delete every block with a failed omitted control. By Markov's inequality the limsup probability of deleting a fraction greater than $p_0/8$ tends to zero as $d\to\infty$. Thus each sign is witnessed on a fraction at least $p_0/8$ with high probability, simultaneously by a union bound. Exactly the same argument holds for any fixed macroscopic subinterval.

For the empirical statements the gap and boundedness on the witness cells persist when replacing the pilot by the truth for scoring. In fact $c\to1$ and $T\|f_c-f\|_\infty=o_P(1)$ uniformly over the support, and $L$ lies in a fixed compact range. On the controlled cells and their adjacent strips the scaled pilot errors divided by $L$ are uniformly bounded. The same is true for whole bins intersecting those cells, which also justifies the comparison of bin averages. For example one may take $\gamma=0.0005$ in (1), with individual losses bounded by $50L^2$ on the witnesses for large $T$ with high probability. This proves the assertions.

## A strict risk improvement by restarting at a single depth

The witnesses imply a procedure with a **uniformly positive** first-order gain. The chosen $L_0$ may make this procedure impractical. No optimization of its magnitude is claimed.

* In the one-start tree keep the splits down to depth $j$. On each reached interval compare ordinary greedy continuation to starting afresh with three equal subintervals and running greedy on each. Keep the cheaper fit by integrated squared error against the same pilot. Earlier stops stay as they are.
* In the three-start forest keep the splits down to depth $j$. For each nominal triple of consecutive words as above, if all three are reached, compare their ordinary continuation to starting afresh with a single root on their **actual union**. Keep the cheaper fit. Leave other parts unchanged.

Both are empirical histograms. For the first candidate every three-starts-win witness gives a gain on its own actual interval. For the second candidate every one-start-wins witness gives a gain on its own actual triple. Each such gain in the $V$ units exceeds $0.001L^3$ by the deterministic comparison. Within either candidate all modified subtrees are disjoint. Thus the gain per total length in these units is at least $0.001pL_0^2/3$ with high probability for each, where $p=p_0/8$. On a sample the gain in $n^{2/3}$ times pilot loss is this times $c^2$, which tends to the same lower bound in the sense of a liminf in probability. More precisely, any strictly smaller lower bound holds with probability tending to one.

Finally choose between the two new candidates by total pilot loss. If $H_{\rm new}$ denotes the result and $H^{(i)}$ the original rules, there is a constant $\kappa>0$ such that for all sufficiently large $n$,
$$
 n^{2/3} E\|H_{\rm new}-f\|_2^2
 \le n^{2/3} E\min_{i=1,3}\|H^{(i)}-f\|_2^2-\kappa .
$$
Indeed the improvement against the pilot is always nonnegative and has the stated positive lower bound with high probability. The original normalized pilot risks are bounded by the marked-moment argument of [the risk draft, Section 2](greedy-risk.md) applied within each of the fixed number of roots. On the exponentially rare event $\widehat b<1/2$ one may instead use the polynomial unsplit bound for the original fits against the unclamped pilot. The newly selected pilot loss is bounded above by both original ones. Therefore replacing pilot losses by true losses in expectation costs $o(1)$ in normalized units by Cauchy–Schwarz and $T^2 E\|g-f\|_2^2=o(1)$, also inside the minimum.

The gain comes from allowing a new choice on intervals of **fixed** length in the scaled coordinate. A choice made only on blocks whose scaled lengths diverge can average away the local disagreements, as in [the comparison characterizing constancy](greedy-amise.md). Persistence of both local signs is compatible with either possibility for the global mean.
