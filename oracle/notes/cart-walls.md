# How much of a signed CART history do we need?

*Research proposals and mesh diagnostics. The uniform expectation bound is open.*

The target is [middle-half CART with perfect pruning from one long root](cart-long.md). The [current computer-assisted draft](cart-propagation.md#8-one-long-root) gives a normalized lower bound of 1.09418 against the equal-bin benchmark 3. A different sufficient test is to clear **3.001 in every terminal contact state** with an eight-cut score. That would give [more than 3.0005 above length 96](cart-gate.md), subject to the reductions in those notes.

## 1. Keep two endpoint constraints and one other constraint

A signed winner fixes a ceiling on the path over the search interval. At a descendant, several such ceilings may overlap. Keep the lower envelope of the ceilings, restricted to their actual domains. Whenever a retained function equals that envelope only where another one gives the same bound, the redundant function can be discarded. Remove redundant functions one at a time.

At the start there are at most [two walls touching the endpoints](cart-contact.md#1-state-and-score). After a signed cut, each new interval inherits a wall at the new endpoint and possibly one at its other endpoint. Among the remaining walls there can now be the constraint at the endpoint just lost and one previously retained extra constraint. Apply the following rule separately to each child.

* Keep the endpoint constraints. Omit all parts of the other constraints already implied by them.
* If a single other wall suffices everywhere else, keep it. If two are needed, credit **zero on this child**. Keep the parent payment and the other child. At a forced tip pay the known bias without any wall test.
* As a cheaper alternative, discard the child's payment as soon as even one extra wall is needed.

The decision uses the ancestor locations, heights and endpoint data only. It uses no test of the unobserved child path. Removing a redundant wall leaves the conditional law unchanged. The zero option is valid by nonnegativity. Once a wall has been proved redundant, restricting all the remaining tests to a subinterval preserves the implication.

For a signed winner of height $m$ on $[a,b]$ the upper wall on its middle half is
$$
 U(x)=P_{a,b}(x)-\tfrac12(x-a)(b-x)+m\sqrt{(x-a)(b-x)/(b-a)},
$$
where $P$ interpolates the noise endpoints. Put $U=+\infty$ elsewhere. Every active wall has the same quadratic term $x^2/2$, including the initial contact walls after expanding their radii. On any common domain, pairwise intersections thus reduce to
$$
 f(x)+c\sqrt{Q(x)}+d\sqrt{R(x)}=0
$$
with $f$ affine and $Q,R$ quadratic. The candidate roots satisfy $(f^2-c^2Q-d^2R)^2-4c^2d^2QR=0$. This gives a practical **continuum geometry test** by isolating quartic roots, checking the unsquared signs, and treating domain edges separately. Coincidences and parameter boxes where the test is inconclusive need separate treatment or a conservative loss. The pilot checks only mesh sites. It assigns ties between the two extra candidates to the departing endpoint wall. This can discard a child unnecessarily if the other candidate alone would suffice.

## 2. Stop at a nonpositive signed maximum

Use the [two-test payment](cart-signed.md#6-a-sharper-integral-using-the-height-of-the-negative-peak) $q_2$. Write $b=l^3/12$, $a=\sqrt{9b/16}$, $G$ for the bias gain, $m=\max D$, $v=-\min D$ and $z$ for noise at the signed winner. Here $a$ is the smallest signal in the search. Put $\tau=\sqrt b-a$.

For $m>0$ pay
$$
 \min(G,z^2)1_{v<m}+G1_{v>\max(m,\tau)}
$$
and descend at the signed winner. For $m\le0$ **end this branch** and pay $b$ if $v>\tau$, otherwise $a^2$. Indeed the actual winning noise has magnitude at least $a+v$ and the actual full-budget prefix score at this split pays at least $\min(b,(a+v)^2)$. This is at least the old two-test contribution including descendants. On a crossing the old sum was at most $b$. Otherwise the old local payment was zero and its children could cost at most $b-G\le7b/16$. As usual, check the short cutoff first and pay zero at an unfinished depth limit. Every propagated wall now has positive signed height.

[CartSigned.lean](../lean/HaarRisk/CartSigned.lean) checks the payment sandwich in `nonpositive_stop` under the displayed noise and gain assumptions. The proof uses the actual absolute winner to justify the payment. Its location does not become a conditioning variable for subsequent searches.

## 3. The calculation to try next

On a **fixed finite grid**, let $D$ denote the probability that an ordinary pinned bridge passes the inherited tests. Let $N$ denote the expectation of the new score times that indicator, in unscaled cost units. The required mean is $N/D$ when $D>0$. At a forced tip set $N=bD$, and at an unfinished depth limit set $N=0$.

Sum over possible signed winning sites $t$ and integrate the standardized noise $z$ there against its ordinary normal density. At the prescribed ordinate check all inherited tests at $t$. Conditional on this ordinate the two interior bridges are independent. On each side impose all inherited upper tests plus the new signed ceiling $D_{\rm contrast}(x)\le m$ on the current search. Write $D_l,D_r$ for these masses and $P=D_lD_r$. Define $P_y$ by also imposing $D_{\rm contrast}(x)\ge-y$ throughout the current search, including the prescribed site. The child terms use only upper tests. The integrand for the score numerator, before the normal weight, is
$$
 \begin{cases}
 bP-(b-a^2)P_\tau,&m\le0,\\[2pt]
 \min(G,z^2)P_m+G(P-P_{\max(m,\tau)})+
 N_lD_r+D_lN_r,&m>0.
 \end{cases}
$$
For a discarded child set only its $N$ to zero. Its $D$ still uses **all** the tests needed to identify the parent winner. Ties have probability zero on the finite Gaussian grid. A check on the implementation is that summing over sites and integrating $P$ against the normal density recovers the incoming $D$. For a deterministic lower sum, the difference $P-P_{\max(m,\tau)}$ requires either a direct lower crossing estimate or an upper bound on the subtracted mass.

In the continuum a prescribed site has zero winning probability. The proposed replacement uses the [two contact derivatives and the factor $r(t)/2$](cart-signed.md#inserting-4-into-a-prefix-integral) with raw transition kernels and $dt\,dz$. Do not substitute the finite-grid normal measure there. A proof needs a consistent lower integration rule for all terms, including positive crossing masses. Subtracting two lower approximations to passage probabilities is unsafe. The recursion also needs coverage of all reachable wall shapes, including arbitrarily close contacts.

**Pilot results.** The [last two cuts on four incoming states](cart-integral.md) now have a finite-grid integration check, a small integer enclosure and a comparison with contact monitoring. A coarse dominance check can miss a discard. Even with the geometry refined, an ordinary finite-grid bridge can give a different stopping probability.

**Pilot before a full calculation.** At the last one and two cuts, test the mass identity and score on actual incoming wall configurations from length 33, state 9. Compare with direct draws on the same small grid. Then enclose the conditional mean using adjacent wall bounds. Track the lost payment per terminal interval, including discarded mass and the width of the integration intervals. If this already consumes the observed margin of about 0.1, a full eight-cut enumeration at that resolution is unlikely to work.

## 4. Mesh evidence

Each row has 2,048 draws. The last column is the paired mean difference from the signed score with the new stopping rule. For the endpoint-only and three-wall columns we zero the child when the indicated representation fails on the mesh.

| Length | State | Sites per unit | Actual eight-cut | Signed with stop | Endpoints only | One extra allowed | Loss with extra |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 9 | 256 | 3.12280 | 3.11785 | 3.04764 | 3.11781 | 0.0000398 |
| 33 | 9 | 1024 | 3.18395 | 3.18053 | 3.10346 | 3.18045 | 0.0000844 |
| 33 | 12 | 256 | 3.14585 | 3.13961 | 3.06374 | 3.13954 | 0.0000673 |
| 48 | 3 | 256 | 3.14244 | 3.13842 | 3.05365 | 3.13836 | 0.0000592 |
| 48 | 9 | 256 | 3.17371 | 3.16811 | 3.08388 | 3.16802 | 0.0000946 |
| 96 | 4 | 256 | 3.34601 | 3.32606 | 3.22100 | 3.32593 | 0.0001248 |
| 96 | 10 | 256 | 3.22415 | 3.20398 | 3.11762 | 3.20389 | 0.0000951 |

See [the rows with paired standard errors](../sim/cart/gate/walls.csv) and [sampling and reproduction details](../sim/cart/gate/README.md#how-many-ancestor-walls-matter). The seven rows were selected as diagnostics. States 3 and 4 are stress tests from an enlarged family. The finer run changes the wall approximation as well as the search mesh. At length 33 the roughly 0.06 shift in the mean is far larger than the loss from retaining just one extra wall. The experiment gives no deterministic error bar or guarantee over the continuum of incoming states.

A separate exploratory check illustrates the danger of arbitrary upper restrictions. In a scratch run on 512 free length-48 paths at mesh 128 (C++ mt19937_64, seed 4792), follow the signed tree down to 0.67, paying the full gain on every negative switch, even the small ones. This generous score averaged 3.219. At the first length at most 6 on each branch replace the subtree by an independent bridge of the same length. The mean was 3.264 for fresh draws, but only 2.443 if we accepted a draw only when its signed maximum was at most $l^{3/2}/4+0.75$. There is only one redraw stage along a branch. These artificial laws need not occur in CART. They are a warning against optimizing uniformly over all upper tests whenever history is forgotten. This scratch score gives no lower bound on the real cost. The reproducible experiments in the table use the original path throughout.

## 5. Other approaches and how to decide between them

### Charge the cost of omitting a wall

If three-wall integration is too expensive, retain just the two contacts and bound the chance of violating the extra wall. Suppose a child score lies in $[0,b]$ and its expected value under retained constraints $U$ is at least $d$. Let $E$ mean that the departing constraint passes and $r=\Pr(E^c\mid U)\le\epsilon<1$. Then
$$
 E[S\mid U,E]\ge\max\{0,(d-b\epsilon)/(1-\epsilon)\}.
$$
Indeed the discarded mass costs at most $br$ before division. [Lean](../lean/HaarRisk/CartSigned.lean) checks the algebra in `omitted_wall`. On a grid the failure test need only examine sites where the departing wall improves the retained envelope. Crossing there is increasing, so [association](cart-signed.md#2-an-upper-restriction-and-an-increasing-event) gives an upper bound by the free crossing probability. The contact limit needs justification. Try this first on the children actually discarded by the two-wall rule. For long children $b$ can make the estimate worthless even when $r$ is small.

### Bound whole families of winning-height laws

Bracket nearby upper constraints by two ordered envelopes $U_-\le U\le U_+$. At a fixed winning grid site $t$, let $f_U(t,m)$ be the joint density of that winner and its height, including survival under $U$ and without normalization. The proposed comparison on common positive support is
$$
 f_U/f_{U_+}\ \text{nonincreasing in }m,\qquad
 f_U/f_{U_-}\ \text{nondecreasing in }m.
$$
For the first ratio pin the winning ordinate and impose all other contrasts $\le m$ as well as $U_+$. Increasing $m$ raises both the pin and the caps. Monotonicity of the resulting truncated Gaussian bridge would make the additional upper tests less likely to pass. Reverse the roles and invert for the second ratio. This needs a proof with contact limits and support edges.

A practical use would be to bound the integral of the **local charge plus both child values minus the proposed parent value**. Use the lower density where this difference is positive, the upper density where negative, and constrain the ratios across height bins. One must enclose the competing negative peak separately. In particular for $0<m<\tau$ the two-test charge can fall to zero as $v$ rises past $m$. Compare the resulting bounds with simple pointwise density bounds on the same wall boxes before building a large optimization.

### Transfer credit between generations

Use the signed chord area $A(I)=\int_I(W-P_I)$ in a trial value $v(|I|)-k(|I|)A(I)$. At a split with signed noise $z$ an exact triangle-area identity gives
$$
 A(I)=A(J)+A(H)+\sqrt G\,z .
$$
Indeed the new polygon differs from the old chord by a triangle of height $z\sqrt{lp(1-p)}$. Its signed area is $l/2$ times that height. The transfer telescopes even when the selected children are dependent. For a free root the expected area is zero. At a finite horizon one must price the terminal terms, for instance by setting the area coefficient to zero there.

Test a linear program with Bellman inequalities over **reachable** endpoint configurations and both child areas. Compare with adding indicators for child maxima. This is a way to diagnose whether a rare cheap continuation can repeatedly occur along one branch. Tests on simulated rows alone give no uniform guarantee. The chief risk is that a few such moments miss the dependence on the inherited shape. The three-wall approach measures the cost of forgetting that shape directly, so it is the first one to try.
