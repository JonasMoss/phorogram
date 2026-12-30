# Reducing a long CART tree to one interval with two endpoint constraints

*Brownian model, paper argument awaiting review. The [shorter test in §5](#5-a-shorter-test-with-credit-for-the-upper-tree) includes the upper splits and needs terminal lengths only from 16 to 48. Both uniform tests remain open. The reductions do not use the octave experiment or the alignment estimates.*

Write $L=2\sqrt[3]6$ and use the [single-root conventions](cart-long.md#1-statement-and-consequence-for-equal-bins). The target is $\liminf LC(R)>3$, allowing every finite pruning of the middle-half CART tree. Here is a sufficient test involving intervals of lengths **32 to 96**, with at most **18 cuts on a branch**. It would give
$$
                     LC(R)>3.0005\qquad(R>96).
$$
A [contact limit](cart-contact.md) removes the four strip and pin parameters from the test and allows shorter prefixes. The price for removing the whole early history is uniformity over some potentially unusual inherited constraints. We give the test in Section 4.

## 1. A lower bound that can be averaged along one branch

At length $l$ write $b=l^3/12$ and $K_0=K-(\Delta W)^2/l$. If the chosen cut has fraction $p$ and standardized noise $z$, the split charge is $N=z^2$. The chord identity and the bias identity give
$$
 K_0=\min(b,N+K_{0,l}+K_{0,r}),\qquad G=b-b_l-b_r=l^3p(1-p)/4 .
$$
Here subscripts $l,r$ on costs refer to children. In particular $K_0\ge0$ by the same identity for every finite pruning. At **any** finite stopping frontier, $K_0$ dominates the sum of the frontier $K_0$'s. Indeed stopping above costs $b\ge b_l+b_r$ and splitting pays a nonnegative charge. Take the first intervals of length at most 96 on the actual tree.

In each of these intervals $I$ force stops at the first lengths at most $s=0.67$. Denote this more expensive optimum by $U$. We can pay for the difference once over the whole root,
$$
 \frac{L}{R}E\sum_I(U(I)-K_0(I)) < 0.000184. \tag{1}
$$
For this, mark the **first** nodes on each branch of length at most $s$ with $N<G$, ignoring any larger ancestors. The marked nodes have disjoint interiors. In the short region, any split before such a mark costs at least the bias it removes. At a mark, all possible savings below it including that split are at most its bias. Apply this to every finite pruning and take the infimum. Equivalently the extra restriction propagates up through the minimum recursion with at most the sum of the two child errors.

Group the marks by $l=q l'$, $q=2^{-k}$, $s/2<l'\le s$, $k\ge0$. At a mark $|z|$ is less than the signal at the winner. The winning absolute contrast is at most $l\sqrt l/2$. Thus $W(t)-t^2/2$ stays within $l^2/4$ of its chord throughout the middle half. Use the [fixed-window argument](cart-short.md#3-a-fixed-grid-of-tests) at mesh $q/100$. Take the first grid start in the middle half and length $qh$, $h=(\lfloor50l'\rfloor-1)/100$. After subtracting an affine function and dividing by $\sqrt{qh}$ the tube radius is at most
$$
 q^{3/2}\frac{(l')^2/4+h^2/16}{\sqrt h}\le0.213.
$$
There are at most $100R/q$ positive starts and at most 35 lengths per start. Marks in this group use distinct starts and have length at most $0.67q$. The same $24^2$ line tests and bridge survival bound give expected marked length divided by $R$ at most $0.001$ in each group. Sum the nonnegative contributions, using
$$
 \sum_{k\ge0}0.001\cdot 3.64\,(0.67\cdot2^{-k})^2/12<0.000184 .
$$
This pays for the **full** short stopping bias, including any potential benefit of much deeper refinement.

For a cheaper integral than $U$ use an incoming budget $t\ge0$. Define $B=\min(t,b)$. At a forced stop put $V(t)=B$. Otherwise put
$$
 a=\min(B,N),\qquad t_i=(B-a)\frac{b_i}{b_l+b_r},\qquad
 V(t)=a+V_l(t_l)+V_r(t_r).
$$
Induction gives $0\le V(t)\le\min(t,U)$. The payments sum to at most $B$ and the split pays at most $N$ plus the two child optima. Other nonnegative shares adding to one also work. Define
$$
 H(I)=L V_I(b_I)/|I|.
$$
For fixed noise this is the spatial mean of $La/l$ along a uniform branch, summed down to and including the last $LB/l$ payment. Computing one path of payments needs no sibling searches. There are at most 18 cuts since $96(3/4)^{18}<0.67$. Also $0\le H\le 3.64\cdot96^2/12<2800$ for the **spatial mean**. We have proved
$$
             E\sum_{I\ \mathrm{actual}}\frac{|I|}R H(I)
               \le LC(R)+0.000184. \tag{2}
$$

## 2. Restricting the searches above 96

At each length $l>96$ let $S=96\cdot2^k$ with $S\le l<2S$. In the modified coarse tree maximize the **signed** contrast on the centered interval of radius
$$
 w_k=16\quad(0\le k<24),\qquad w_{24+j}=16(j+2)\quad(j\ge0).
$$
Keep the leftmost convention and stop the coarse tree at the first lengths at most 96. Each radius is at most $l/6$, so every terminal length is in $[32,96]$. Inside a terminal interval use ordinary absolute middle-half CART for $H$.

Let $X$ be independent uniform on the root. For each scale require on $[X-2S,X+2S]$ that
$$
 |W(v)-W(u)|\le A(\sqrt{|v-u|}+3/8),\qquad A=\sqrt{78+3.2k}. \tag{3}
$$
Extend the motion beyond the root if necessary. Conditional on $X$, round both ends down on a grid of spacing $1/64$. There are at most $258S$ grid starts. Require every grid pair to satisfy the bound without the $3/8$ and the oscillation from each left endpoint within its cell to be at most $A/8$. Rounding changes the square root by at most $1/8$. Gaussian tails for unordered pairs and reflection for the cells give total failure probability at most
$$
 \sum_{k\ge0}2^{17}(96\cdot2^k)^2 e^{-39-1.6k}<10^{-7}.
$$

On (3) the actual and modified coarse trees agree along the path to $X$. For any candidate interval containing $X$ let $x$ measure displacement from its center, $v=\sqrt{1-4x^2/l^2}$ and $B_x$ be its noise chord residual. The signed contrast times $\sqrt l/2$ is
$$
 l^2 v/8+B_x/v.
$$
Weighting the increments from the two endpoints and using concavity gives $|B_x|\le A(\sqrt{l/2}+3/8)$. Throughout the middle half $v\ge\sqrt{3/4}>0.866$, and $A/\sqrt l\le\sqrt{78/96}<0.902$, so the contrast is positive. Beating or tying the center requires
$$
 0.232x^2\le\frac{v x^2}{2(1+v)}\le B_x-vB_0.
$$
Since $1-v\le2.15x^2/l^2$, the right side is at most
$$
 A\left(\sqrt{|x|}+\frac38+\frac{|x|}l(\sqrt l+3/8)
              +\frac{2.15x^2}{l^2}(\sqrt{l/2}+3/8)\right).
$$
After dividing by $x^2$ the bound is nonincreasing in $|x|$ and $l$. At $|x|=w_k$, $l=S$ the undivided bound is below $57.466$ for the first 24 scales, versus $0.232\cdot16^2=59.392$. For $k=24+j$, $m=j+2$, use $S\ge8\cdot10^8m$ and $A\le13\sqrt m$. The same bound is below $57m$ versus $59.392m^2$. Thus the winner lies inside the modified search. All these comparisons are simultaneous along the branch.

## 3. Which ancestors can still constrain the path?

For the modified tree discard a terminal interval meeting any ancestor search window with $k\ge24$. A branch meets at most three nodes per scale since $(3/4)^3<1/2$. Integrating multiplicity over locations gives at most $3R/S$ nodes per scale. Every discarded interval lies within 96 of such a window. The discarded fraction is bounded pathwise by
$$
 \sum_{j\ge0}\frac{3(64(j+2)+192)}{96\cdot2^{24+j}}
      =24/2^{24}<0.0000015 .
$$
Every other ancestor window extends at most 32 beyond its winning cut. If that cut is not an endpoint of the terminal interval then at least one whole terminal interval separates it from the interior. Consequently **at most one window at each endpoint** can reach inside. This is where the minimum terminal length matters.

To condition at deterministic sites, take $\delta=2^{-20}$. For each terminal $[a,b]$ choose its core
$$
 [u,v]=[\delta(\lceil a/\delta\rceil+1),\ \delta(\lfloor b/\delta\rfloor-1)].
$$
There are finitely many possible cores at each fixed $R$. For one fixed core expose the path outside $(u,v)$, including both core endpoint values. Run the modified coarse searches omitting $(u,v)$, following the child containing the open core. Reject an empty search or a final interval that does not map back to this core. Also reject the large-window discards above. This produces at most one candidate. All its cuts, lengths, winners and noise chords are exterior data.

If this core occurs in the tree, its ancestors' winners are exterior, so the procedure recovers them by induction. Conversely the candidate occurs exactly when every omitted comparison loses to its exterior winner. Use strict inequality at sites to the left of the winner and weak inequality to its right. The choice of closed exterior sets includes $u,v$ in the initial searches. The tests over the open core are measurable by exhaustion with compact intervals. The exterior procedure avoids conditioning at a maximizer of a continuous process. Before imposing the omitted comparisons, the core has the ordinary Brownian bridge law given its endpoints, by independence of its chord residual from the exterior.

Subtract the terminal noise chord and translate to $[0,s]$, now writing $s=b-a$. Write $Y$ for the resulting path, $Y(0)=Y(s)=0$. At a cut endpoint use inward distance $t$. Let $l$ be its ancestor length, $d$ the cut's displacement from that ancestor's center in the inward direction, $z$ the standardized winning noise and $\beta$ the slope of the ancestor noise chord minus that of the terminal chord, measured in the same direction. Write $Y_e(t)=Y(t)$ at the left and $Y_e(t)=Y(s-t)$ at the right. With $r_t=\sqrt{l/4-(d+t)^2/l}$, the omitted comparison is
$$
 \frac{lr_t}2+\frac{Y_e(t)-\beta t+r_0 z}{r_t}\le\frac{lr_0}2+z .
$$
Equivalently require
$$
 Y_e(t)\le U_e(t)=\beta t+(t^2+2dt)\frac{r_t/2-z/l}{r_t+r_0},
                 \qquad t\le16-d, \tag{4}
$$
only inside the open core. Use strict inequality for the right endpoint. An ancestor cut producing the last child of length $s$ necessarily has $l=2(s+d)$.

Retain only candidates satisfying the parameter bounds below. On (3), all ordinary cut winners have $|z|\le20$ by the residual bound and $r_0\ge0.471\sqrt l$. Each ancestor slope has magnitude at most 1, and the terminal slope at most 2 by (3) at $k=0$. Thus $|\beta|\le3$. To bound the pins $Y(u-a),Y(v-a)$, require deviations at most $0.019$ on forward windows of length $3\delta$ from the $\delta$-grid starts within 97 of $X$. Reflection bounds the additional failure probability by
$$
 4(200/\delta)\exp(-0.019^2/(6\delta))<10^{-10}.
$$
The increments across the two strips have magnitude at most $2\cdot0.019$ by rounding their left ends down, and the terminal chord adds at most $4\delta$. This gives pin magnitudes below $0.04$. These good events are used only to estimate lost mass and disagreement. **Do not condition the core on them.** Retention tests only exterior data, followed by the omitted comparisons.

## 4. The remaining test

Take the following deterministic data.

* A terminal length $32\le s\le96$ and two strip widths $\eta_l,\eta_r\in[\delta,2\delta]$. The core runs from $\eta_l$ to $s-\eta_r$. Give it an ordinary Brownian bridge with two specified pin values in $[-0.04,0.04]$.
* At each end take zero or one wall (4) with $96\le l\le96\cdot2^{24}$, $|d|\le16$, $|z|\le20$, $|\beta|\le3$. Require at least one end to have the last-parent relation $l=2(s+d)$, even if its wall ends in the strip. This is a superset of the retained states. For example, it ignores further relations between the two slopes.
* Let $A$ be passage below the specified walls in the open core, with the tie convention above. Compute $H$ by ordinary middle-half searches with zero terminal endpoint values. Every queried interior site is at least $0.67/4$ from both terminal endpoints since the searched nodes are longer than $0.67$. No values inside the two omitted strips are needed. Subtracting an affine function leaves every noise contrast unchanged.

A sufficient inequality for **every** such state is
$$
                      E[(H-3.001)1_A]\ge0. \tag{5}
$$
This form also covers zero passage probability. It is enough to test exterior-realizable states. One can also replace $V$ throughout by $U$ at the cost of searching both children. Either version still requires a proof.

Indeed, for each possible core let $w$ be the candidate length divided by $R$ on acceptance and zero otherwise. Let $g=wH$ there and zero elsewhere. In the conditional expectation of $g-3.001 w$ given the exterior, all factors except $(H-3.001)1_A$ are nonnegative exterior data. Thus (5) implies $E\sum g\ge3.001 E\sum w$ by conditioning separately for each core. Many cores can occur on one realization. The weights are spatial fractions of distinct terminal intervals.

The expected retained fraction is at least $1-0.000002$ by the three discard bounds using the independent tag. On agreement the actual interval at the tag has the same $H$ as the modified one. Else the retained spatial score at that tag exceeds the actual one by at most 2800. Averaging and using (2) gives
$$
 LC(R)\ge 3.001(1-0.000002)-2800\cdot10^{-7}-0.000184>3.0005 .
$$
The factor 2800 only multiplies disagreement. Discarded modified intervals are charged at 3.001 via their missing mass.

## 5. A shorter test with credit for the upper tree

**Computer-assisted, conditional.** A uniform inequality on one interval of length **16 to 48** implies
$$
                       LC(R)>3.0003\quad(R\ge48).                 \tag{6}
$$
Both (8) and [the alternative (14)](#using-the-parent-pin-in-the-terminal-test) remain open. The proof of the reduction has not had independent AI review. No human has read this.

### The terminal test

Use a Brownian bridge of length $16\le l<48$ with chord zero. At either end use an incident curve in physical inward distance $v$ or no test. The curve has parameters
$$
 a\ge48,\quad |e|\le8,\quad M=1+j/a,\quad |j|\le8,\quad |u|\le4,\qquad
 h(v)=\sqrt{1-4(e+v)^2/a^2}.
$$
In the actual tree $a$ is the length of the creating ancestor, $e$ the displacement of its pin from its midpoint in the inward orientation, $M$ its signed maximum divided by $a^{3/2}/4$ and $u$ the difference of inward chord slopes, ancestor minus terminal. The curve is
$$
 U(v)=u v+v(v+2e)\left(\frac12-\frac{M}{2(h(0)+h(v))}\right),
                     \qquad 0\le v\le a/4-e.                       \tag{7}
$$
The test is restricted to the current interval. Use the entire arm in the definition
$$
 r=\inf_{0<v\le a/4-e}\{U(v)/v-.20v\},\qquad
 P=\min(13,(-.30-r)_+).
$$
For an absent test put $P=0$. Use feasible contact laws as in [the pin argument](cart-walls.md#the-measure-at-the-winning-cut). In particular a test reaching the opposite endpoint has positive slack there, up to null pin events. The two tests can overlap.

One end is the last split, so we can impose
$$
 a=2(l+e),\qquad u=a^2 h(0)(M-h(0))/(8l).
$$
Indeed the signed pin is $lu$ above the ancestor chord. If present, the older test has $a'/2-e'\ge a$. In the consecutive case with equality, $u'=a'^2 h'(0)(M'-h'(0))/(8a)-u$ where $h'$ denotes the older radius function. This follows by reversing orientation at the last cut. The case of larger ancestors need not satisfy this last relation.

Write $K$ for the true residual cost, excluding common noise and allowing full hindsight pruning of the continuous absolute-search tree. Put $f(l)=(1.68-.05l)_+$. The sufficient inequality is
$$
       E K\ \ge\ 3.001 l/L-f(l)+.48(P_{\rm left}+P_{\rm right}).     \tag{8}
$$
It suffices to check the states described above. One could impose further necessary conditions on arrival. For instance, with zero endpoint charges, the required $L E K/l$ at length 24 is about 2.92832. The short side of an unequal split can use more credit than the long side.

### The payment on the upper tree

Grow the true signed tree down to first length below 48. Work with its internal intervals $H$ of lengths $b$, terminal intervals $I$ of lengths $l\in[12,48)$ and signed winning noises $z_H$. Restore the independent common chord when using Brownian increments. In this proof counts and costs of exceptions are expressed in units of $R/48$ before normalization by $L/R$.

There are two uses of the [overlap estimate](cart-barrier.md#only-two-curves-down-to-48). We may substitute the two incident laws for the full histories in conditional terminal means, and in the conditional means of the internal payments $\min(10.24,z_H^2)$. We keep the true histories in both sums, including the true child lengths. Indeed the sum of bias times total variation on all these nodes was bounded before telescoping in that estimate. No replacement inside a terminal subtree is made.

At an incident endpoint of $H$ define $r_H$ using (7) over the creating arm with the current chord subtracted. This definition makes sense for all parameters arising in the tree. Put $p_H=\min(13,(-.70-r_H)_+)$ there, zero at a free end. Call a creating node regular when $d=|e|\le8$, $|j|\le8$ and its absolute Brownian chord slope is at most 2. If the creators are regular and $H$ has absolute chord slope at most 2, the cap 13 is immaterial. In fact $r_H\ge-12$. For $v+2e<0$ use the coefficient at most $1/2$ in (7), giving $r_H\ge u+e$ on this part. Otherwise the coefficient is at least $.20-8/(2a(.942+.866))$ since $h(0)>.942$. Use $v+2e\le a/4+8$.

Take the [Gaussian window](cart-propagation.md#a-gaussian-component-shared-by-a-central-window) of radius 7 with an exterior piece of length
$$
                   t=10+5\max(p_{H,\rm left},p_{H,\rm right})
$$
at each end. Every incident test in the core has height at least $1.3v$ above the chord at inward distance $v$, since $v\ge t$. Use $\delta=14/b$, $\eta=(14+2t)/b$. We have $\delta+\delta^2\le1$ so the common variance is at least $1-\eta$ if $\eta<1$. Otherwise use nonnegativity. With $k=3.2$ the combined loss from truncation and restoring the core restrictions under the two incident tests is at most
$$
        4k\phi(k)/(1+k^2)+4k^2\bar\Phi(1.3\sqrt{10})<.004 .
$$
The window and full winner coincide unless the displacement exceeds seven. To pay $10.24$ times the mismatch probability under the genuine law, apply the total variation comparison to the **window** payment instead of the full payment. Use one unit per exceptional $H$ where regularity or the chord condition fails. Writing $W(b)=.996-34/b$, this proves a lower bound for the expected sum of squares $Z=E\sum_H z_H^2$ by
$$
     E\sum_H W(b)-E\sum_H\frac{10}{b}(p_{H,\rm left}+p_{H,\rm right})
$$
less the stated exceptions. The actual payment above terminal costs is at least $\min(b^3/96,z_H^2)$ by [the signed inequality](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees). We account separately for this truncation below.

### Sending the endpoint costs down the tree

At a given end of $H$ let $I$ be its extreme terminal. Since the same creating arm is used in both infima, $|r_I-r_H|=|S_I-S_H|$ where $S$ denotes the Brownian chord slope. The shift of .40 between the two charges gives
$$
 p_H\le P_I+\tfrac58 (S_I-S_H)^2 .
$$
Indeed $(x-.4)_+\le5x^2/8$ and both charges have the same cap. The claim is automatic at an original endpoint. Along the chain from $H$ to $I$, a change of slope on passing from $B$ to a child $B'$ has absolute value $|z_B|\sqrt{1/|B'|-1/|B|}$. Therefore
$$
 (S_I-S_H)^2\le(1/l-1/b)\sum_{H\supseteq B\supsetneq I}z_B^2.
$$
A given $B$ occurs at most on the chains from its two ends. At either end the sum of $1/b$ over contributing $H$ is at most $4/48$ by balance. Thus the squared differences cost at most $10(5/8)(1/12)\cdot2\cdot(4/48)Z<.087Z$ for $Z>0$.

Along one terminal endpoint the sum of $10/b$ improves to $25/48$ if all relevant cuts have displacement at most eight. In fact a child of length at least 48 then has parent length at least $2(48-8)/48=5/3$ times its own length. Any exception affects at most the two extreme ends of the displaced interval. Use $2\cdot13\cdot40/48<22$ per exception instead. Consequently, writing $P_*$ for the expected sum of all terminal endpoint charges,
$$
        E\sum_H W(b)\le1.087 Z+(25/48)P_*+\text{errors}.           \tag{9}
$$

### The allowance by length

Assign $D(b)=.996-34/(3b)$ to an internal node and $1.087 f(l)$ to a terminal node. At each split with displacement at most eight, the two assigned child values add to at most $D(b)+W(b)$.

* For two internal children use $1/x+1/y\ge4/b$.
* For one terminal child its length is at least $48-16=32$. Its allowance before multiplication is at most .08, the internal child's $D$ is at most the parent's and $W(b)>.28$.
* For two terminal children both lengths are at least 16. The two allowances add to at most .96, using $x+y\ge48$ if both are positive. Even at $b=48$ we have $1.087\cdot.96<D(b)+W(b)$.

Use three extra units on any other split since all assigned values are between zero and 1.18. Thus $1.087 E\sum_I f(l)$ costs at most the left side of (9) plus .996 at the root and these extra units. The root unit covers the .996. The terminal payment $.48P_*$ in (8) covers $(25/48)P_*/1.087$.

### Counting the exceptions

Here are upper bounds on the expected counts in **millionths per $R/48$**.

| Event | Count |
|---|---:|
| Internal displacement above 7 | 600 |
| Internal displacement above 8 | 14 |
| Irregular creator, without a weight | 15 |
| Irregular creator, with weight $j+1$ in length shell $[48(4/3)^j,48(4/3)^{j+1})$ | 23 |
| Internal interval with absolute slope above 2 | 1 |
| Terminal with absolute slope above 2 | 1 |

For the first two rows repeat the [record tail integration](cart-propagation.md#summed-tail-estimates) with threshold 48, abscissas $.2,.3,\ldots$ through 1.7 and 1.9 respectively. The second count with weight $j+1$ is at most 22. For this use $16=\sum_{j\ge0}(j+1)(3/4)^j$ in place of $9/4$ on the initial ordinate and square the geometric denominator $1-(3/4)e^{-x/3}$ for each slope increase. The [rational checks](../sim/cart/gate/test_cut_pressure.py) now use the odd polynomial of degree 97 for the two normal subtractions.

For an excessive height $M>1+8/a$, association and reflection bound the probability at a reached interval by $\exp(-3a/2)$. For a low height $M<1-8/a$ the midpoint has $-Z_0/\sqrt a>2$. Apply the same weighted reflected excess at threshold 1.9 with drift .95, dividing by .1. Use the [reflected slope estimate](cart-propagation.md#summed-tail-estimates) at the same threshold and drift for internal slopes, with the weighted denominator as above. The combined expected weighted count of these three failures is less than $10^{-12}$ per $R/48$. For terminal slopes use one disjoint family with minimum length 12.

An irregular cut in shell $j$ can reach at most $j$ internal descendants at either end before crossing 48. So the expected count of exceptional windows is at most 46 in the table units, using 22 for the displacement part and the much smaller bounds for the other failures. At a terminal, (8) is only needed if its length is at least 16, both creators are regular where present and its absolute slope is at most two. Each irregular cut supplies at most two terminal ends, and a terminal below 16 requires a parent displacement above eight, with at most one such child. Thus at most 46 terminals in the table units require a substitute. Charge 53 at each, sufficient for the entire right side of (8).

Finally the cost of replacing $Z$ by the actual capped payment bound is below $10^{-12}$ per $R/48$. At lengths in $[q,9q/8)$, $q=48(9/8)^i$, an event $z_H^2>t$ requires oscillation at least $\sqrt{3qt}/4$. The [range cover](cart-barrier.md#paying-for-the-three-failures) bounds the expected count by $36(R/q)e^{-3t/40}$. Integrate from $q^3/96$ and sum. Together with the total variation charge, one millionth per $R/48$ more than suffices.

After division by 1.087 where applicable, the combined cost in the table units is at most
$$
 10.24\cdot600+46+53\cdot46+22\cdot15+3\cdot15+1<9100.
$$
Thus (8) implies $LC(R)\ge3.001-.0091L/48>3.0003$. The implication requires no distributional assumption on the frequency of particular good terminal states.

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the change of charge, the three split cases and the implication from the summed inequalities in `Gate.contact_change`, `Gate.last_pair`, `Gate.last_single`, `Gate.interior_pair` and `Gate.shorter_gate`. The geometry, conditional laws, counting and numerical inputs are external. The terminal inequality is an assumption.


**Simulation.** On [twenty pairs of consecutive ancestors](../sim/cart/gate/README.md#two-consecutive-cuts-above-the-shorter-test), all the eight-step signed mesh means cleared their individual targets by at least 0.093. This is a diagnostic on selected states with a forced stop at 0.67. The means, numerical errors, cutoff correction and the other states still need bounds.

### Steep incoming walls already pass

**Computer-assisted.** Inequality (8) holds when the initial inward derivative of either curve is at most $-3.8$. This is a partial result on the actual conditional mean with unrestricted pruning depth. We also get a test at smaller slopes. The proof awaits independent AI review. No human has read this.

Let $p=U'(0)=u+e(1-M/(2h(0)))$. First we record three consequences of (7).

* $U''(v)=1-M/(2h(v)^3)\le k=7/12$.
* If $p\le-d<0$ and $d\le4.5$, the test reaches at least $2d$. For $e\le0$ this follows from $a/4\ge12$. Otherwise $d\le4-.38e$ since $h(0)>.942$.
* The charge satisfies $P\le(.7-p)_+$. Indeed the [tangent remainder](cart-propagation.md#terminal-prices-with-two-credits) gives
$$
 U(v)/v-.2v=p+v\left(.30-\frac{M}{2 h(0) G}\right),\qquad
 G=1-XY+h(0)h(v),\quad X=2e/a,\quad Y=2(e+v)/a .
$$
Write $t=48/a$. Then $h(0)\ge1-.058t$ by concavity. For $e\ge0$, $G$ lies above the line from $1+.866$ to $1-1/6+.942\cdot.866$, using $XY\le t/6$. For $e\le0$ use the line from $1+.866$ to $16/9$. Indeed for $Y\le0$ we have $G\ge2-2t^2/9$ and otherwise $G\ge1+.866(1-.058t)$. Replace $M$ by $1+t/6$ and the two factors in the denominator by these affine lower bounds. This upper bound on the ratio is convex, being a product of nonnegative increasing convex factors. Its initial value is below .30. The final excess over .30 times 12 or 20 respectively is below one. Since $v\le12/t$ or $20/t$ respectively, we have $r\ge p-1$ as required.

#### A bound for every partition

Suppose the path $W$ in chord coordinates lies below $-dx+kx^2/2$ on $[0,2d]$ with $d>0$. Put $\tau=.052d$, $D=d+\tau$, $v=D/k<2d$ and let $V(x)=-Dx+kx^2/2$. For **any** finite partition of the terminal interval,
$$
 \sum_i \left(\frac{(\Delta_i W)^2}{h_i}+\frac{h_i^3}{12}\right)
      \ge B(d,l):=\frac47 D^3-l\tau^2,\qquad h_i=\text{leaf length}. \tag{10}
$$
Indeed subtract $\tau x$ from the path. This increases the sum by exactly $l\tau^2$ because the original increments sum to zero, and the shifted path lies below $V$ up to $2d$.

Take the initial run of leaves whose right ends are at most $2d$ and whose secants of $V$ are nonpositive. Use these secants as test slopes $g_i$, padding by zero on all later leaves. They are nondecreasing. With $a_i$ the slopes of the shifted path, summation by parts gives $\sum h_i g_i a_i\ge\sum h_i g_i^2$ since the shifted path is below $V$ at all required knots and starts at equality. By completing squares the shifted energy is at least $\sum h_i g_i^2$. On each used leaf its term plus the bias covers the integral of $V'^2$ there. The difference from the squared secant term is $k^2 h_i^3/12$.

If the run stops at $x<v$, its next leaf ends at $y\ge2d$ or has positive secant, so $y+x\ge2v$ in the latter case. Either way $y-x\ge1.1085(v-x)$. Its bias covers the missing integral $k^2(v-x)^3/3$ since $1.1085^3>4k^2$. Thus the full integral through $v$ is covered, giving (10). For $d=4.5$ and $l\le48$ this exceeds 53, already sufficient.

#### Keeping the cost outside the steep part

Let $0<d\le4.5$ be available as above. Starting at the terminal, follow the signed branch containing the point $2d$ while its length is at least $4d$. Save each sibling entirely to the right of $2d$, with the orientation reversed for a wall on the right. Denote the saved intervals by $J$. Pin equality at the point can use either choice. We have the following pathwise bound.
$$
                   K\ge B(d,l)+\sum_J K_J .                         \tag{11}
$$
Here $K_J$ excludes the chord noise on $J$. For a pruning following the indicated splits, collapse all saved subtrees into leaves. Their chord energies stay in the partition. **Omit the bias of the collapsed leaves** in (10). This is valid because the proof uses bias only on the initial run and, if needed, a crossing leaf beginning before $v<2d$. Adding the residual costs of the saved subtrees proves (11) in this case.

At a first disagreement of length $b\ge4d$, the pruning either stops or takes a negative winner. The local residual is then at least $3b^3/64$ by the minimum signal. This covers all the later saved costs in that interval, whose total is at most the sum of its two signed child biases, at most $7b^3/192$. The remainder $b^3/96$ suffices for $B(d,l)\le2d^3/3$. Earlier saved subtrees still contribute their residuals. Take the infimum over prunings.

Under the signed history every saved interval has the [unrestricted lower price](cart-propagation.md#8-one-long-root) at least $.57|J|-1$. Indeed the entries plus one normalized using 3.63 are at least 2.175731 below length 12, apart from the initial cell where the unit suffices. From 12 to 48 use 2.099774 with multiplier 3.634241. These calculations allow all inherited tests here. Saved status is determined before searching the interval. Their total length is at least $l-6d$, and their count is at most the first $n\ge0$ with $(3/4)^n l<4d$. Thus
$$
          E K\ge B(d,l)+(.57(l-6d)-n)_+.                           \tag{12}
$$
For $d=3.8$ we may take $n=4$, and $B(d,l)>34.54$. If neither derivative is below $-4.5$, both charges are at most 5.2. Even omitting $f(l)$, (12) clears $.826 l+.48(5.2+5.2)$ throughout $16\le l\le48$. Since $.826>3.001/L$, this proves the stated part of (8).

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks summation by parts, the energy comparison given the pairing, the crossing and release inequalities and the final target in `Gate.steep_knots`, `Gate.steep_energy`, `Gate.steep_crossing`, `Gate.steep_release` and `Gate.steep_target`. The wall calculus, partition argument, tree conditioning and numerical inputs are outside Lean. See [the rational checks](../sim/cart/gate/test_cut_pressure.py) for the constants.

### Using the parent pin in the terminal test

**Computer-assisted, conditional.** Here is a second sufficient test for (6). It removes the entire charge at the newest endpoint, shares the parent's payment between siblings, and rules out large winning noises. The new inequality remains open. The calculation has not had independent AI review. No human has read this.

Use the same states as (8). With $a,e,M$ at the newest end let $y=a-l$ be the sibling length. Write
$$
 z=\frac{a^{3/2}}4(M-h(0)),\quad X=(z^2-10.24)_+,\quad
 G=1.992-\frac{136}{3a}+X.
$$
The two inward tangent slopes at this cut on its immediate children, after subtracting their chords, are $e/2+z/(\sqrt a\,h(0))$ and $-e/2+z/(\sqrt a\,h(0))$ by (7). Define the following **raw** allowance and charge.
$$
 F=\begin{cases}
   G/(2\cdot1.087)+e/40 &y<48,\\
   (G-D(y))/1.087 &y\ge48,
 \end{cases}
 \qquad
 Q=\begin{cases}
   0 &\text{no older wall},\\
   9.2 P_{\rm old}/a &\text{consecutive cuts},\\
   23 P_{\rm old}/a &\text{otherwise}.
 \end{cases}                                                       \tag{13}
$$
Here $D(y)=.996-34/(3y)$ and the old charge uses its whole creating arm as in (7). It suffices to prove
$$
                  E K \ge 3.001 l/L - F + Q .                        \tag{14}
$$
The length-only test (8) and this test are separate sufficient conditions. Some short leaves have less allowance under (13), others have more.

**Proof.** Use the same two-curve comparison, internal windows and transfer of squared chord changes. In (9) add the expected sum of the $X$'s on the left, since the window estimate was for the winning noise square **truncated** at 10.24. The larger truncation for the true payment has already been included in the errors.

An endpoint of a terminal can be charged in the transfer from an internal node only if the endpoint was present **before** that internal split. Thus its newest end contributes nothing. The chain for its older end starts at length $a$. For consecutive cuts that is the only member. Otherwise the sum of $10/b$ along it is at most $25/a$ subject to the very same exceptional displacement charge as above. Since $1.087\cdot9.2>10$ and $1.087\cdot23>25$, use $1.087 E\sum_I Q$ in place of $(25/48)P_*$ in (9).

At a regular split with at least one terminal child, the assigned values now add to exactly $D(a)+W(a)+X$. Indeed in the two-terminal case their displacements sum to zero. In the other case reserve $D(y)$ for the internal child. These assignments are nonnegative. For two terminal children the allowance is above .28 since $a\ge48$ and $|e|\le8$. For one, $a\ge80$ because $y-l\le16$, and again $F>.28$. At an irregular parent assign zero to any terminal. An internal child alone costs at most its parent's $D$, so this causes no new loss. At an exceptional terminal still charge at most 53 for the missing lower bound. The assigned $Q$ can use the same capped charge even at exceptional states. This proves (6) with the same error budget.

**Smaller domain.** The [steep wall proof](#steep-incoming-walls-already-pass) applies unchanged, since it needed only nonnegative allowance and charges bounded by $.48(P_{\rm left}+P_{\rm right})$. On the remaining states $P_{\rm old}\le4.5$. The unrestricted price $.57l-1$ alone establishes (14) in each of the following cases.

| Sibling and ancestry | Sufficient $\lvert z\rvert$ |
|---|---:|
| Terminal sibling, any ancestry | $\ge6.6$ |
| Terminal sibling, consecutive or no older wall | $\ge6.4$ |
| Internal sibling | $\ge5.1$ |

Indeed $F$ must cover at most $1+.256\cdot48+4.5c$ where $c=23/48,9.2/48,23/80$ respectively. Use (13) with $a\ge48$ or $a\ge80$ as above. More generally, one can charge the right sides of (14) **jointly at siblings** whenever both children are good terminals. The sum of their conditional expectations is evaluated at the same pin. Any loss relative to individual prices has to be covered there, before integrating over the pin.

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the two allocations and aggregate implication in `Gate.parent_pair`, `Gate.parent_single` and `Gate.parent_gate`. The assignment of histories and the stochastic bounds remain outside Lean. The [rational checks](../sim/cart/gate/test_cut_pressure.py) include the three noise cutoffs.


**Simulation.** [Seventy selected states](../sim/cart/gate/README.md#more-distant-cuts) cleared their individual targets on a mesh with the eight-step signed score. The smallest margin was near length 24. There is no bound here on the bias of this calculation, the cutoff or the states between the probes.

### A payment without a winning density

**Paper.** The local average and both trial continuation prices can be tested by ordinary upper crossing probabilities alone. Here is a lower estimate which becomes exact at a fixed incoming law in the limit of small changes. The price can depend on both location and height. The argument awaits independent AI review. No human has read this.

Use the [duration-four coordinates](cart-walls.md#the-two-exterior-quarters) $Y=2W/\sqrt l$, $u=4x/l$, $h=\sqrt{1-(u-2)^2/4}$ and $A=l^{3/2}/4$. On $1\le u\le3$ write $z=Y/h$ and $s=z-A(1-h)$. The signed winner $X$ maximizes $s$, with the original height shifted down by $A$. Given that pin suppose the conditional mean of the score is at least $c+q(X,z(X))$, for a constant $c$ and a bounded continuous $q\ge0$. One can minorize a discontinuous price. Take $\epsilon>0$ so that $z-\epsilon q(u,z)$ is strictly increasing in $z$. Define
$$
 T=\max s,\qquad T'=\max(s-\epsilon q),\qquad
 F(t)=\Pr(T\le t),\quad G(t)=\Pr(T'\le t).
$$
These use the same incoming law. Both cumulative events are tests by upper curves. In particular $G$ uses the inverse of $z\mapsto z-\epsilon q(u,z)$ at $t+A(1-h)$, multiplied by $h$.

At the **original** winner, $T'\ge T-\epsilon q(X,z(X))$. Consequently
$$
 E\,{\rm score}\ \ge\ c+\frac1\epsilon
                     \int_{\mathbb R}(G(t)-F(t))\,dt .             \tag{15}
$$
This uses Tonelli on the interval $[T',T)$ and does not require sampling a winner. The expectation of $q$ itself is recovered as $\epsilon$ decreases to zero by compactness, uniqueness of the original winner and bounded convergence. Every perturbed maximizer converges to the original one and its payment is at most $(T-T')/\epsilon$. The special case of (15) with just a fractional band of heights retained remains valid by nonnegativity.

Take incoming tests $V_-\le U\le V_+$ with the same normalization convention as in [(105)](cart-walls.md#a-band-that-pays-for-favorable-locations). At any $a\le t$,
$$
 G_U(t)-F_U(t)\ \ge\
 \frac{F_+(a)}{F_-(a)}[G_-(t)-F_-(t)].                             \tag{16}
$$
Indeed conditional on passing the looser search test for $G$, the probability of passing the $F$ test increases on tightening the incoming tests. Thus $G_U/F_U\ge G_-/F_-$. Also $F_U(t)/F_-(t)$ is nondecreasing in $t$ since the tighter incoming tests pass less often given higher caps. At $a$ this ratio is at least $F_+(a)/F_-(a)$. Both statements follow from association on the restricted bridge, first with positive contact gaps, then in the entrance limit. Use positive denominators. The same ratio rule works for a discontinuous change whenever its upper events are measurable and nested and the inequality at the winner holds. The gain and the subtraction in brackets now use **one** law even if the incoming tests are uncertain.

### A continuous calculation near length 24

**Computer-assisted.** For $29.39\le A\le29.40$ suppose the inward ceiling at each end reaches the first quarter and in duration-four units satisfies
$$
 .58u+3.48u^2\le U(u)\le .65u+3.72u^2\quad (0\le u\le1).
$$
For $u\ge1$ on any continuation require $U(u)\ge3.8u$. These are the two incident tests measured from their own ends. In particular the opposite continuation cannot lower the ceiling on either exterior quarter. The calculation gives
$$
                   E\min(9,z(X)^2)>.8105 .                        \tag{17}
$$
This is a raw **single split** expectation including the possible switching debit via the [signed inequality](cart-signed.md#1-follow-the-signed-winner-even-when-cart-disagrees), since $l^3/96>9$. The estimate does not include either child's residual. It has not had independent AI review. No human has read this.

This family includes the weakest consecutive example in the [mesh test](../sim/cart/gate/README.md#more-distant-cuts), $(l,e,j,e',j')=(24,0,1,1,0)$. Indeed the creating lengths are 48 and 98. The physical slopes from (7) are $.25$ and between $.255$ and $.256$. On $0\le v\le6$ the quadratic remainder coefficient from the [tangent formula](#steep-incoming-walls-already-pass) lies between $.238$ and $.25$, and on the entire test it is at least $.226$. For the first curve use $h(v)\ge.968$ or $.866$ respectively. For the other use $h(0)>.9997$, $X=1/49$, $Y\le1/7$ or $1/2$ and $h(v)\ge.989$ or $.866$ respectively in that formula. Multiply the slope by $\sqrt6$ and the coefficient by $6\sqrt6$. The older charge is zero and $F>.4818$ in (13). Thus at this example a sufficient remaining condition for (14) is
$$
       E\left[\frac{3.001 l}{L}-K_{\rm left}-K_{\rm right}\right]
                             \le 1.292                              \tag{18}
$$
on the **signed** children. Keep their actual inherited tests including the new split. The expectation in (18) includes the parent pin. Neither (18) nor the full range of (14) is verified.

#### Curves for the computation

Drop both continuations beyond $u=1$ in their inward coordinates. By association this costs at most $9\cdot4\bar\Phi(3.8\sqrt{4/3})<9\cdot.000025$ in (17). Indeed $Y(u)/u$ has Brownian motion covariance at $1/u-1/4$. Use reflection from each end and the full range of the payment. Keep the first quarters throughout.

Take $n=64$, $q_0=40$ and interpolate on the grid of step $1/n$. For the tighter exterior reference use knots $.58u+3.48(u^2-1/n^2)$ after the initial zero. The first segment is tangent and subsequent segments lie below the lower parabola. For the looser reference use the upper parabola's chords. Each reference is symmetric.

Apply (15)–(16) with $\epsilon=1/12$, $c=0$, $q=\min(9,z^2)$, using only $-4\le t\le3$. The inverse needed in $G$ is
$$
 w(y)=\begin{cases}
  2y/(1+\sqrt{1-y/3}) & -3.75\le y\le2.25,\\
  y+.75 &\text{otherwise}.
 \end{cases}
$$
Use the following bounding polygons on the search. The passage masses include the exterior reference.

* Upper $F_-$ by the chords of $h[t+A(1-h)]$ with $A=29.40$. For lower $F_+$ use $29.39$ and lower these latter chords by $(A-t)/(32n^2)$. Indeed $0\le A/2-(A+t)/(4h^3)\le(A-t)/4$ on the range used, including $t=-4-1/q_0$.
* Lower $G_-$ at the height grid by interpolating $h w(t+A(1-h))$ with $A=29.39$, subtracting at each knot
$$
   K/(8n^2)+1/(6q_0^2).
$$
For that knot put $x=\min(1,|u-2|+1/n)$, $g=\sqrt{1-x^2/4}$, $r=t+A(1-g)$, $d=1/\sqrt{\max(.25,1-r/3)}$. Use
$$
 K=\frac{5+30\max(1,d)}{4g^3}
              +\left(\frac{30x}{4g}\right)^2 d^3/6 .
$$
Indeed $w\ge-5$, $0<w'\le\max(1,d)$ and $w''\le d^3/6$ on the smooth parts of the adjacent segments. The second spatial derivative is $h''(w-Ahw')-2A(h')^2w'+h A^2(h')^2 w''$. All slope jumps are downward. This proves the spatial bound. The extra subtraction permits interpolation between adjacent **height** knots as well since $h w''\le4/3$.

Both polygonal comparisons for $F$ are log concave in height by Gaussian log concavity for affine tests, first on finite grids then by continuity and taking contact limits. For the interpolation of the two lower $G$ polygons apply the same argument inside each height band. In particular only the polygonal probabilities need log concavity.

Use (16) on each band, with a lower numerator and upper denominator at the left edge. For lower $G_-$ bounds $s,t$ at successive knots its band average is at least
$$
 (s+t)/2-(t-s)^2/(6\min(s,t))
$$
when both are positive. Indeed geometric interpolation dominates harmonic interpolation and the difference between the arithmetic and harmonic curves at fraction $v$ is $(t-s)^2v(1-v)/((1-v)t+vs)$. Otherwise take zero. For the upper polygon for $F_-$ let $a,b$ be consecutive **upper** bounds and $f,g$ **lower** bounds for that same polygon at the preceding and following exterior knots. Its band average is at most
$$
              \min\{b,(a+a^2/f)/2,(b+b^2/g)/2\} .
$$
Omit terms with missing or zero denominators. Use monotonicity for the first and extrapolate the log secant from either neighboring band for the others, then integrate a chord above the exponential. The [rational pass](../sim/cart/gate/contrast.py) keeps the positive part of the resulting difference and rounds each weighted band down. Before restoring the interior restrictions the lower payment is above .8108.

#### Error allowances for the passage masses

The [C++ calculation](../sim/cart/gate/contrast.cpp) uses raw Brownian transition densities and a contact derivative at each end. On a segment of duration $d$ multiply $\phi_d(y-x)$ by $1-e^{-2ab/d}$ for the two gaps. On a contact segment replace this factor by $2b/d$ with $b$ the other gap. Use the smaller endpoint at any junction and retain separate gaps on the two sides. For normalization join the two exterior pieces by a free transition of duration two. In the other integrals use symmetry to square at the middle knot. See [reproduction](../sim/cart/gate/README.md#a-continuous-split-payment).

Here are details for the additive allowance $10^{-6}$ on each directed mass.

* Truncate below $-8.5$. Under the free duration-four bridge the omitted probability at the inner knots is at most $256e^{-8.5^2/2}$. While the first and last inner ordinates have absolute value at most two, the two entrance factors multiply to at most $4n^2(2.02)^2$. Multiply by $\phi_4(0)<.2$. The larger ordinates cost less than $10^{-18}$ by Cauchy–Schwarz since their exceptional probability is at most $4e^{-128}$ and the fourth moment of either first gap is less than one.
* Use the [22-point ellipse estimate](cart-walls.md#enclosures-for-the-height-calculation) in units of one step deviation. The total density then has an outside factor $n^{3/2}=512$. Each range has width below 140. For each panel of width $w$ and either adjacent rise $D$ in these units require $.40w^2+.90w|D|<5.005$, checked with slack. Thus on the ellipse of parameter 3.5 an ordinary kernel is bounded by $4\phi(0)e^{5.005}<240$. The free duration-two kernel obeys the same bound. For an entrance kernel include a further factor 300 since the gap modulus is below 150.
* Replace one integration at a time from the left. Preceding quadrature mass and remaining exact density are each bounded by two. Indeed the first entrance has scaled mass at most $2(.1+\phi(0))$, its density is below one and subsequent ordinary steps have mass at most one. The single-kernel quadrature error for these prefix mass estimates is at most $140\cdot240\cdot300\,C$ per unit incoming mass, $C=4\cdot3.5^{-44}/(1-1/3.5)$, so the bound two holds by induction. For each replacement use the two incident kernels and integrate over the knot and its next neighbor. Including both entrances the total quadrature error is below
$$
   512\cdot4\cdot140^2\cdot240^2\cdot C(256+2\cdot300)<2\cdot10^{-8}.
$$
* Use the [same binary64 assumptions](cart-walls.md#enclosures-for-the-height-calculation) with the checked Gauss coefficients. Hold each computed panel count fixed in the exact calculation. Roof, ordinate and gap errors before scaling are below $10^{-12}$ each. Indeed $n$ is a power of two, the radius lies in $[.866,1]$ and its argument is dyadic. The error in $t+A(1-h)$ is below $10^{-14}$ using $A\le30$ and $|t|\le4.025$. In the radical branch the square root argument is at least $.25$ up to that rounding and both inverse branches have first derivative bounded by 2. A branch change within the error uses continuity. In $K$ the clipped inverse radical has error below $10^{-13}$ and the two summands are below 110 each. Even $10^{-9}$ error there contributes less than $4\cdot10^{-14}$ to the roof. The roof errors remain below $3\cdot10^{-13}$. A panel node interpolates from $-8.5$ with weight in $[0,1]$ and position error below $10^{-13}$ for a fixed roof. Use the same bound for the minimum at the first quarter.
* In particular the reflection exponent changes by less than $10^{-8}$ with room for the $3\cdot10^{-12}$ error of `falloff`. Both gaps are below 17 and the coefficient is 128. For a normal factor with exponent at most 41 the step displacement is below 10 in scaled units. Its exponential changes by less than $10^{-10}$ including `falloff` since the derivative of $e^{-x^2/2}$ has absolute value below one and the displacement changes by less than $2\cdot10^{-11}$. Above 41 both exponentials are below $10^{-16}$ before approximation. The program pads each factor separately and clips below at zero. It pads the first gap by $10^{-9}$. Positive dot products have at most 1536 terms. Relative allowances $10^{-10}$ on weights and ordinary transitions and $10^{-9}$ on final sums cover the remaining rounding, including the $10^{-12}$ relative weight error. Underflows at $10^{-300}$ per operation are immaterial since the unscaled propagation has step mass below two even with padding and there are only 128 steps per half. The additive allowance also covers printing.

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the original-winner inequality, comparison of the two differences, harmonic minorant and terminal addition in `Gate.lower_contrast`, `Gate.contrast_ratio`, `Gate.harmonic_floor` and `Gate.tilt_children`. The law comparisons, passage calculations and quadrature allowances are external. The [rational tests](../sim/cart/gate/test_cut_pressure.py) include the tail, ellipse and example constants.

### Paying for the displacement in the child test

**Computer-assisted, conditional.** On the family of (17), another sufficient test for (14) increases the joint allowance near the midpoint, shortens the two child histories and bounds the required noises. Only the average **at the parent** is computed here. The child inequalities below remain open. This calculation awaits independent AI review. No human has read this.

First use only the two exterior quarters of the incoming curves, replacing the law of the **whole** terminal problem. At its signed winner put $d=6|u-2|$ and $z=Y(u)/h$. At length 24 this $d$ is exactly the physical displacement. With the exterior tests only,
$$
                 E[\min(4,z^2)+d^2/5]>1.0374 .                    \tag{19}
$$
For a pin $(u,z)$ let $D$ be $3.001l/L$ minus the conditional mean of the sum of the two **true** child residuals under this exterior law. It suffices to prove
$$
                D\le 1.49-d^2/5+(\min(36,z^2)-4)_+                 \tag{20}
$$
for almost every such pin with $|z|<4.23$. The child lengths lie between 5.99 and 18.01. Each child needs exactly the inherited test through the first $l/4$ from its old end and the new test from there to the pin, with the chord change on each. The two domains meet at a single point. The same $(u,z)$ gives both children's tests. Further splits within a child still impose all their restrictions.

Indeed the unrestricted price $.57s-1$ at each child length $s$ gives $D\le8.15$ since $l<24.01$. This proves (20) for the larger noises. On all pins the parent payment above the child costs is at least $\min(36,z^2)$. Using (20) and then (19), the exterior mean of $K$ is at least
$$
                  3.001l/L+1.0374-1.49 .
$$
Restoring the two interior restrictions costs at most $1153\cdot.000025$ by the same passage estimate as for (17), using $K\le4A^2/3<1153$. This suffices for (14).

To check the last assertion for the whole family, $23.997<l<24.01$ implies $e\ge-.003$, $y<48$ in (13), hence $F>.4817$. Also $Q=0$. The older creating length is at least $80$. Its physical tangent $p$ is at least $.58/\sqrt{l/4}>.23$. To bound the remainder over the **entire** arm use the [tangent argument](#steep-incoming-walls-already-pass) with $t=80/a'$ and the older displacement $e'$. We have $h(0)\ge1-.021t$ and $M'\le1+.1t$. For $e'\ge0$ use $G\ge1.866-.119t$ and $v\le20/t$. For $e'\le0$ use $G\ge1.866-.019t$ and $v\le28/t$ since when both coordinates are negative $G\ge2-.08t^2$. The two affine denominator bounds give convex upper bounds for $M'/(2h(0)G)$, initially below .30 and finally below .322 and .305 respectively. Thus $r\ge p-.44>-.30$.

For (19), in (15) keep $\epsilon=1/12$ and take $q=\min(4,z^2)+7.2(u-2)^2$. In the lower $G$ calculation add $.6(u-2)^2$ to $y$ before inverting and replace the two outside branches by $y+1/3$ for $y\le-7/3$ or $y\ge5/3$. Now $r=t+A(1-g)+.6x^2$ in the curvature estimate, with $d_0=1/\sqrt{\max(4/9,1-r/3)}$. Use
$$
 K=\frac{5+30\max(1,d_0)}{4g^3}
        +1.2\max(1,d_0)+\left(\frac{30x}{4g}+1.2x\right)^2 d_0^3/6 .
$$
Indeed the extra first and second derivatives of the inverse argument have magnitudes at most $1.2x$ and $1.2$, and its first derivative still has opposite sign to $h'$. The remaining spatial, height and numerical allowances are unchanged. The [same command](../sim/cart/gate/README.md#a-continuous-split-payment) evaluates both prices. For (19) only the exterior bridges are used.

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the local subtraction, tail and final implication in `Gate.displacement_payment`, `Gate.displacement_tail` and `Gate.displacement_transfer`. The numerical, law and child hypotheses are external.

**Simulation.** [Fixed pin probes](../sim/cart/gate/README.md#two-children-of-the-length-24-example) at the specified consecutive history cleared (20) on the meshes. The largest adjusted deficit in 45 coarse runs was 1.1874 against 1.49. This does not bound either conditional child mean in the continuum.

### Changing the payment again near length 12

**Computer-assisted, conditional.** For the family of (17) one can use the following alternative to (20). It gives a larger allowance at a central noiseless pin. It leads to another deterministic computation on both children for a neighborhood of such pins. The remaining child and grandchild inequalities are open. The argument awaits independent AI review. No human has read this.

Use $D$ from (20) under the exterior law, $d=6|u-2|$ and set
$$
 q_{24}(d,z)= .39d^2+1.14\min\{4,(z-.05-.06d^2)^2\}.
$$
The sufficient inequality is
$$
                 D+q_{24}(d,z)-\min(36,z^2)\ \le\ 1.81 .           \tag{21}
$$
Indeed in place of (19) the computation gives $E q_{24}>1.35714$. This suffices since $1.35714+.4817-1153\cdot.000025>1.81$. For $|z|\ge5$ use $q_{24}\le18.60$ and $D\le8.15$. For the rest one can still average at the pin. The conditional $D$ is the sum of the two child deficits.

Here is the result for $d\le.01$ and $|z|\le.10$. In **each child**, with its own duration-four coordinate $u'$ at its own signed winner, write $b=3|u'-2|$ and let $w$ be that winner's standardized noise. Under the true child law of this exterior problem,
$$
 \begin{aligned}
 q_{12}(b,w)&=.25 b^2+1.14\min\{6.25,(w-.03-.07 b^2)^2\},\\
                         E q_{12}&>.959 .                           \tag{22}
 \end{aligned}
$$
For that child of length $s$ put $D'$ equal to $3.001s/L$ less the conditional expected sum of its two child residuals at the new pin. A sufficient test here is
$$
                  D'+q_{12}(b,w)-\min(16,w^2)\ \le\ 1.85 .         \tag{23}
$$
In fact $s^3/96>16$, so (22)–(23) imply a deficit at most $.891$ for that child. Two such deficits and $q_{24}\le.026$ in this neighborhood prove (21). For $|w|\ge3.56$ use $s<12.02$, $D'\le5.08$ from the unrestricted price, and $q_{12}\le9.375$. Keep all applicable tests on the grandchildren. In particular an inherited curve may still be active from the opposite end.

#### Which tests reach the child?

Put $\rho=s/l=1/2\pm d/24$ with the actual sign. Then $.4995\le\rho\le.5005$, $10.37\le A_s=A\rho^{3/2}\le10.42$. The old and new tests meet at $u'=1/\rho$ measured from the old end, within $1/64$ of 2. The following rows bound each curve on its own domain between $D_-t+B_-t^2$ and $D_+t+B_+t^2$, in child duration-four units with $t$ measured inward from that curve's end.

| End | $D_-$ | $B_-$ | $D_+$ | $B_+$ |
|---|---:|---:|---:|---:|
| Old | .37 | 1.22 | .50 | 1.32 |
| New | −.046 | 1.19 | .046 | 1.31 |

On the old end, multiply the coefficients in (17)'s hypotheses by $\sqrt\rho,\rho^{3/2}$ respectively and subtract $z\sqrt{1-\rho}/2$ from the linear coefficient. On the new end write $r=l/2-s$. The inward physical tangent is $r/2+z/(\sqrt l\,h(0))$ in the notation of (7). Multiply by $\sqrt{s}/2$. For the quadratic remainder use the [tangent formula](#steep-incoming-walls-already-pass) with $|2r/l|\le1/1200$, $h(0)>.999999$, $G>1.8655$ and $.9965<M<1.0035$. Multiply the remainder coefficient by $A_s/2$. This gives the displayed bounds. At the junction itself impose both curves.

#### Computing the two expectations

For each changed payment in (21)–(22) use (15)–(16) with $\epsilon=1/12$ and the same grids as in (17). With $x=|u-2|$ on the interval being tested, the inverse in $G$ is
$$
       m(x)+v(y),\quad y=t+A(1-h)-m(x)+c x^2,\qquad
 v(y)=\begin{cases}
  2y/(1+\sqrt{1-.38y}) & -k-.095k^2\le y\le k-.095k^2,\\
  y+.095 k^2 & \text{otherwise}.
 \end{cases}
$$

| Charge | $m(x)$ | $c$ | $k$ | $A$ in lower $G$ | Upper $A$ for curvature $H$ |
|---|---:|---:|---:|---:|---:|
| $q_{24}$ | $.05+2.16x^2$ | 1.17 | 2 | 29.39 | 30 |
| $q_{12}$ | $.03+.63x^2$ | .1875 | 2.5 | 10.37 | 11 |

In both cases $y$ increases with $x$. For the two incident segments use $x$ at the larger search radius as in (17), $g=\sqrt{1-x^2/4}$ and $j=1/\sqrt{\max((1-.19k)^2,1-.38y)}$ evaluated there. The upper curvature in the spatial correction is now
$$
      K=\frac{5+H\max(1,j)}{4g^3}+m''+.19(Hx/(4g))^2j^3 .
$$
Indeed $y'\le Hx/(4g)$, $y''\le H/(4g^3)$ in this radial variable, and the first derivative of $m+v$ has opposite sign to $h'$. Also $v''\le.19j^3<4/3$ on the smooth parts, and the jumps of $v'$ are downward. The height correction is unchanged.

For the child computation take the two exterior references from the displayed contact bounds, constructed with the same interpolation and lowering rule as in (17), extending each to $2-1/n$. On the middle gap of width $2/n$ use a constant 4 for the tight reference and 7 for the loose one. Both parabolas from either side are between these numbers there. Allow jumps at the ends of this gap. These two references bracket the whole incoming law. **No test is omitted on the child.**

Use the actual $F$ under the tighter reference with signal 10.42 for the log-concave extrapolation, computing an upper and a lower enclosure for it. For the looser reference use 10.37 and enclose $F$ below. The curvature bound for the original search is still valid since $2\cdot10.37\cdot.649>10.37+3$. For lower masses on a segment where both a search polygon and incoming line apply, interpolate the minimum at the two ends, which is below both. For the upper mass impose both at the knots and keep just one line on each segment, choosing the smaller sum of endpoint values. No concavity in height of that last choice is needed. At the middle knot integrate the **product** of the two different forward densities. For normalizers do the same with just the incoming tests. The [passage error bounds](#error-allowances-for-the-passage-masses) still apply. The code checks widths, rises and common final quadrature nodes. The inverse arguments now include two extra terms of magnitude at most 2.21, the square root arguments on the active branches are at least .275625 up to rounding and the derivative bound two still holds.

The [two commands](../sim/cart/gate/README.md#a-continuous-split-payment) give 1.35715069 and .95948369 rounded down. These are expectations of the **changed prices**, with the subtractions in (21) and (23) still required.

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the subtraction, two tails and two transfers in `Gate.centered_step`, `Gate.centered_exceptions`, `Gate.junction_exceptions`, `Gate.junction_pair` and `Gate.centered_transfer`. The [rational tests](../sim/cart/gate/test_cut_pressure.py) include the contact bounds. The probability and numerical arguments are outside Lean.

**Simulation.** [Selected pins](../sim/cart/gate/README.md#grandchildren-of-the-length-24-example) suggest a problem with reusing exactly the displacement charge from (20) at the next generation. Even the centered noiseless case had estimated grandchild deficit above 1.74, against 1.548 from that particular calculation. The adjusted deficits for the new tests cleared both thresholds on these meshes. Neither the failed diagnostic nor the favorable ones settle the continuum inequalities.

### A pointwise obstruction at length 6

**Computer-assisted.** There is a limit to repeating (23) with the same formula. On a balanced central history the **sum of four true deficits at length 3 exceeds 3.210**. The computed payments at length 6 allow less than 3.191 even pooling both branches in the particular pointwise test below. This rules out that test. It leaves open the average over the two winners at length 6, improvements to the payment estimates and (23) itself. This calculation awaits independent AI review. No human has read this.

Start from the length-24 example of (18) under the exterior law, and consider only the child retaining the original contact created at length 48. Fix the midpoint with zero winning noise at lengths 24 and 12. In the resulting two intervals of length 6 use $q_6$ defined by the formula for $q_{12}$ with $b=1.5|u-2|$, now the physical displacement. The [calculation](../sim/cart/gate/README.md#checking-the-pointwise-obstruction) gives the following lower bounds on its mean, ordered by which older contact is retained.
$$
              c_{48}=.6647,\qquad c_{24}=.6755.                    \tag{24}
$$
A pointwise sufficient condition at this particular input to (23) would require, at every pair of signed pins at length 6, that
$$
 \sum_{\rm four} (3.001s/L-E K_s)+
 \sum_{\rm two}(q_6-\text{local payment})
 \le 1.85-q_{12}(0,0)+c_{48}+c_{24}.                               \tag{25}
$$
Use the conditional residual means below these pins, and for (25) use the common payment $\min(s_{\rm parent}^3/96,z^2)$ or another price which vanishes there. A price crediting a conditional probability of a switch needs a separate test.

At two such pins $s=3$ throughout. The four contact pairs, in creating lengths, are $(48,6),(12,6),(24,6),(12,6)$. At each halving the new curve reaches exactly the child midpoint in that child. The old curve retained from its far end reaches at least through that midpoint. When it continues beyond it, it lies above the new curve there. Indeed both increase away from their own ends. At the same physical distance $v$ a centered cut with zero noise has remainder coefficient $.5-1/(2(1+h(v)))$, larger for the older, longer creator. The initial contact from length 48 has positive slope .25 and remainder coefficient above .238 at the relevant midpoints, whereas a new zero-noise cut at the end of its search has coefficient below .233. A restriction ending at the lost endpoint with positive slack is immaterial. The assertions apply to the continuous pin laws, with the endpoint slack convention at each split.

For (24) the older curve in duration-four coordinates on its half is between $D_-u+B_-u^2$ and $D_+u+B_+u^2$ with coefficients
$$
 (.305,.437,.314,.46)\quad\text{or}\quad(0,.449,0,.46)
$$
respectively in the order $D_-,B_-,D_+,B_+$. The opposite end uses $(0,.425,0,.46)$. Indeed use (7) through physical distance 3, multiplying the tangent by $\sqrt6/2$ and the remainder coefficient by $6^{3/2}/8$. For the older length 24 use $h(3)>.968$ and for the newest length 12 use $h(3)>.866$. Take the same lower and upper polygons as for (22), meeting exactly at the midpoint. Use $3.6742<A<3.6743$, $m(x)=.03+.1575x^2$, $c=.046875$, $k=2.5$ and $H=4$ in that computation. The inverse argument still increases with radius. For the original caps allow either sign of curvature, using $2.1/(8n^2)$ on each side of the chord since $|A/2-(A+t)/(4h^3)|<2.1$. The denominators exceed .21. Use the same absolute error allowance.

#### One split gives an upper bound on the residual

For length 3, write $S=A h$, $A=3\sqrt3/4$, and let $m=S+z$ denote a candidate contrast. The saving from keeping a positive absolute winner and stopping on both children, with the option to stop at the parent, is
$$
                  g=(S^2-z^2)_+=(2Sm-m^2)_+.
$$
At a negative winner it is zero. Put $T=\max |m|$ and $T'=\max\{m-.05g,-m\}$ where both searches range over the whole middle half. By the same original-winner inequality as in (15),
$$
 E K_3\le 2.25-20\int_{.75}^{2.25}\Pr(T'\le t<T)\,dt.                \tag{26}
$$
This direction of comparison uses an **available pruning**. The lower tube edge for both tests is $B=-h(t+S)$. The upper edges are $C=h(t-S)$ and $C'=h(p-S)$ with
$$
        p=\frac{2t}{1-.1S+\sqrt{(1-.1S)^2+.2t}} .
$$
Indeed $t\le2S$ on the integration range and $m-.05g$ is strictly increasing. Thus $p$ solves $p-.05(2Sp-p^2)=t$. In particular $p$ is concave in $t$. Both tube probabilities are log concave in $t$ by Gaussian log concavity.

For the four lengths of creation the lower savings are as follows, using the second row twice.

| Older creator | Lower saving |
|---:|---:|
| 48 | .6303 |
| 12 | .5568 |
| 24 | .5573 |

Consequently the first sum in (25) alone exceeds $12\cdot3.001/3.634242-9+2(.5568)+.5573+.6303>3.210$. The same calculation using the available prunings is continuous under small changes of the last two pins. Indeed their inherited tests converge on the fixed contact collars with two derivatives, with strict slack under the other tests at those contacts. The remaining domain endpoints converge and the tests converge inside their domains. At an edge disappearing into an endpoint the slack is positive. Apply the [entrance kernel argument](cart-walls.md#the-measure-at-the-winning-cut) on the collars and ordinary coupled bridges between them. Equality at the interior domain edges has probability zero. The tube events at almost every height are continuity events. Bounded convergence in (26) suffices. Thus for the common payment this failure also occurs on neighborhoods of the last two pins, of positive mass given the specified length-6 inputs. No claim on the frequency of those inputs on a long tree is needed for this obstruction.

#### Numerical details for the two tubes

Use raw Brownian densities as in [the passage calculation](#error-allowances-for-the-passage-masses) with $n=64$. On each half of the incoming law the exact curve from creator $a$ is
$$
 D u+\frac{3\sqrt3}{8}u^2
     \left(\frac12-\frac{M}{2(1+\sqrt{1-(1.5u/a)^2})}\right).
$$
For $a=48$ use $D=\sqrt3/8$ and $M=49/48$, otherwise $D=0$ and $M=1$. Curvature is in $[0,.326]$ by (7). For the numerator impose the **same tighter** incoming polygon on both tube events, lowering all noninitial knots by $.163/n^2$. This undercounts the unnormalized difference since the original difference is a single event. For the upper normalizer use chords.

Use height step .01 and the same integration rules as for (17). Enclose the probability under the original tube in both directions for log extrapolation through the two adjacent exterior height knots. For upper mass raise $C$ by $.30/(8n^2)$ and lower $B$ by $1.6/(8n^2)$ at the knots. For lower mass subtract $1.2/(8n^2)$ from either upper edge and use chords on $B$. These bounds follow from $|h'|\le.289$, $|h''|\le.386$, $h''<0$, $C''=A/2-t/(4h^3)$, $B''=A/2+t/(4h^3)$ and $0\le p_S\le.4$, $p_{SS}\le.1$ by the implicit equation. For $C'$ differentiate $hp-Ah^2$ to bound its second derivative above by $A/2+2A(.289)^2(.4)+A^2(.289)^2(.1)<1.2$. Only the interior height knots are needed for this last lower bound. Combine incident upper tests as in (22).

For both directions multiply the two individual passage factors at each step. This overestimates joint passage by negative correlation of opposite events. The overestimate is at most the product of the two crossing probabilities by the union bound. The two gaps to each line sum across the strip to at least 1.15 at both ends, checked, and absolute line rises are below .12. Clip the lower gaps to $[0,1.15]$, writing $v$ for their absolute difference. The sum of the products of the respective gaps is at least $(1.15^2-v^2)/2$. The absolute path increment is at least $(v-.12)_+$. Thus the erroneous kernel is at most
$$
      4\exp(-n(1.15-.12)^2/2).
$$
Integrating over the two adjoining pieces with one entrance each costs factors below eight each, by dropping all restrictions after the first step. The first scaled rise is below .1. Summing over 128 steps costs less than $10^{-9}$.

The same ellipse bound holds for the product. Expand into four terms. At any real overshoot at most one gap can be negative, so the other exponential factor has modulus at most one. For the active factor use the same one-line estimate. The additional lower gap uses the same directed exponential and node padding. The strip endpoints are in $[-4,2]$, the inverse radical is bounded away from zero and the closer contacts use $a\ge6$. These formulas have absolute errors below $10^{-12}$ under the same assumptions. Keep the $10^{-6}$ absolute mass allowance including the strip error. The [rational pass](../sim/cart/gate/contrast.py) rounds weighted sums down.

**Lean, conditional.** [CartGate.lean](../lean/HaarRisk/CartGate.lean) checks the saving identity, the squared distance comparison for the strip and the final obstruction in `Gate.positive_saving`, `Gate.strip_separation` and `Gate.six_obstruction`. The analytic and numerical inputs remain external.

### Upper-bounding the savings through all later cuts

**Paper.** To attack the average in (23), (26) has a converse with a separate correction for descendants. It uses a two-sided tube and a signed cap, and can use trial prices of the two children **conditioned only on the signed pin**. This bound has yet to be evaluated. It awaits independent AI review. No human has read this.

On any interval with inherited upper tests let $B=l^3/12$, $S=Ah$ and $a=A\sqrt{.75}$. Use $m=S+z$ for the contrast at a candidate. Write $X$ for the signed winner, $M=\max m$, $T=\max |m|$. At the signed pin the total child bias is $B_*=B-S_X^2>0$. Let $H(X,M)$ bound the conditional mean of the sum $J$ of the two signed children's savings, each measured from its own bias. One can always use $B_*$ minus the two lower prices. Define
$$
 x=2Sm-m^2,\quad g=x_+,\qquad
 f(v)=(B-(a+v_+)^2)_+,\qquad
 \gamma=\left(1-\frac{(-x)_+}{B-S^2}\right)_+ .
$$
Use any bounded measurable majorant $h_1$ of $\gamma H$ as a function of the pin for which the maxima below are measurable, for example a continuous upper bound. For $\epsilon>0$ define two raised searches by
$$
   T^+=\sup\{m+\epsilon g,-m+\epsilon f(-m)\},\qquad
   M^+=\sup(m+\epsilon h_1).
$$
Then
$$
         E K_l\ge B-\frac{E(T^+-T)+E(M^+-M)}{\epsilon}.            \tag{27}
$$
Indeed on a positive win the exact saving is $(x_X+J)_+$. It is at most $g_X+\gamma_X J$ by interpolating the convex function between $J=0$ and $J=B_*$. On a negative win at magnitude $v$ the local noise costs at least $(a+v)^2$ on splitting, so the saving is at most $f(v)$. In both cases the first increase of the maximum divided by $\epsilon$ covers the immediate term. Add $\gamma_X J$ on **all** paths and condition just on the signed pin. The second increase covers its resulting upper price by evaluation at the original signed winner. This avoids transferring any negative search restriction into the child law.

Both expectations of differences are integrals of differences of cumulative masses, now original minus raised. When the raised candidate functions are increasing in their respective contrasts these are ordinary passage calculations after bounding the inverse curves. For $g$ and $f$ alone it suffices to take $2\epsilon\sqrt B<1$. For the signed uplift use the same step if it preserves monotonicity, or a separate positive step with its own divisor in (27). For a trial at length 3, first bound $H$ using the [short price](cart-signed.md#7-a-short-terminal-price-from-the-absolute-maximum) and the location table on longer children. Compare the two terms separately with the [necessary saving from one split](#one-split-gives-an-upper-bound-on-the-residual) before refining the descendant correction.

## Checks and scope

[CartGate.lean](../lean/HaarRisk/CartGate.lean) proves the finite-tree budget bound, two pruning steps, the short-loss sum, the midpoint and wall algebra, a separation inequality, the horizon, the large-window sum, and the weighted expectation and final numerical implications under their hypotheses. It does not construct the random trees or prove the Brownian estimates or (5). [bounds.py](../sim/cart/gate/bounds.py) checks the scale and probability constants by rational arithmetic, using integer square roots and positive terms of the exponential series.

From the repository root run

```sh
python3 oracle/sim/cart/gate/bounds.py
python3 -B -m unittest oracle.sim.cart.gate.test_cut_pressure
lake build HaarRisk.CartGate HaarRisk.CartSigned HaarRisk.CartWedge HaarRisk.CartMidpoint HaarRisk.CartLayers HaarRisk.CartParent HaarRisk.CartRanges HaarRisk.CartWallStep
lake env lean oracle/lean/CartCheck.lean
```
