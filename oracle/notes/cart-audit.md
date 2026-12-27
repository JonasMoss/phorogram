# A smaller doubling loss for one CART root

*Brownian model, proof draft. The coupling and the Gaussian tilt argument are on paper. The starting inequality has randomized evidence. A deterministic proof of the risk gap remains open.*

Let $L=2\sqrt[3]6$, $C(R)$ be the expected optimal pruning cost per length in the [single tree](cart-long.md#1-statement-and-consequence-for-equal-bins), and $B(R)$ the mean [capped charge at a uniform location](cart-local.md#2-a-bounded-quantity-along-one-branch). Equal bins have cost 3 per $L$. The comparison below applies to every real $R\ge 2^{20}$, including lengths between tested slab boundaries.

**Conditional result.** If $B\ge3.08$ throughout $[2^{20},2^{21}]$ and the one-step estimate (1) below holds, then
$$
 LC(R)\ \ge\ B(R)\ \ge\ 3.08-\frac{41820}{1048576}
 =3.040117340087890625\qquad(R\ge2^{20}).
$$
This would put even perfectly pruned middle-half CART more than **1.33%** above equal bins. The previous [alignment estimate](cart-align.md) allowed 0.062 of total loss. The two improvements are to control the remaining noise by a conditional second moment and to keep the dyadic rounding in the length of the last comparison.

## 1. From a point to the cost of every pruning

For a fixed grown tree, let $K(I)$ include the common noise and let $K_I=K(I)-(\Delta_I W)^2/|I|$ as in the local calculation. At a split with lengths $a,b$ and increments $x,y$ the added noise is
$$
 \frac{x^2}{a}+\frac{y^2}{b}-\frac{(x+y)^2}{a+b}
 =\frac{(x-a(x+y)/(a+b))^2}{ab/(a+b)}.
$$
This is the squared standardized chord residual. The [charge inequality](cart-local.md#1-what-each-node-can-charge) bounds any sum of selected charges by the cost of every finite pruning with the common noise removed.

Select $q_1(I)$ only for lengths in $[L/16,16L]$. For fixed $R$, a finite depth suffices for the entire band since $(3/4)^dR<L/16$ eventually. Integrating the point contribution $Lq_1(I)/|I|$ over a uniform location multiplies it by $|I|/R$. Endpoints are null. Capping the sum at 8 can only lower its integral. Take the pruning infimum on this same path, restore the nonnegative common noise and take the Brownian expectation. This gives $B(R)\le LC(R)$ without any distributional claim about selected nodes.

## 2. One doubling and the information used

Use the [alignment geometry](cart-align.md#2-shorter-terminal-intervals)
$$
 h=\log_2 R,\quad u=h^{1/3},\quad r=8u,\quad w=1.01r,\quad
 n=\lfloor\log_2(R/(64u))\rfloor,\quad T=2^{-n}R\in[64u,128u).
$$
The proposed bound is
$$
 B(R)-B(2R)\ \le\
 \frac{10(31n+42u+5.86T)}{R}+\frac{40}{R^6}. \tag{1}
$$

Fix the initial half and all $n$ subsequent turns. Couple A, a single root of length $2R$, to the forest of two independent $R$ roots. Use the [common initial window and exterior totals](cart-cancel.md#3-common-increments-and-totals). In A take the extra cut in the window around $R$. In the forest the boundary is $R$. Record their distance $d_0$ and absolute increment discrepancy $E_0$. While the checks pass, each marginal has two observed end strips and a gap with known total $D$. The windows are centered except for the forest's last shift. Its direction is determined by the retained side.

**The history matters.** Include all exposed paths, totals, coupling randomness and observable checks up to entry at step $j$. To generate the next window, the marginal law conditional on that history is specified by the two Gaussian exterior densities divided by the density of the gap total, with respect to a free Brownian window and Lebesgue measure on one exterior total. See [the density formula](cart-cancel.md#matching-the-exposed-data). Couple the two densities by their common minimum, sampling from the residuals on failure. This is a measurable kernel by integration of the densities on the common window space. Branches of zero probability can be filled arbitrarily.

In each marginal, conditional on these new observations the remaining pieces are bridges with the specified totals. One can defer sampling them. The side to retain was fixed before drawing, and the winning **window** coordinate uses only observed data. On failure complete each path with its correct residual law. On agreement repeat with the retained piece. At an exact match use a common final bridge. Induction gives the Brownian law in each marginal for each fixed address. In particular the forest is the restriction of an ordinary Brownian path to its deterministic halves. This construction does not disclose whether the global oscillation event $G$ holds. That event ensures window winners are true winners and costs at most $R^{-6}$ in joint exceptions by [the localization argument](cart-align.md#2-shorter-terminal-intervals).

## 3. The surviving gap

At step $j<n$ let $s=2^{-j}R$ and let $S_j$ denote survival through the entering checks. On $S_j$, write $l$ for A's length and $b,c$ for its retained and opposite incoming strip widths. The old gap length $g$ and the exterior length $a$ to be retained are known before the draw. In A,
$$
 g=l-b-c,\qquad a=l/2-w-b,\qquad
 2a-g=c-b-2w\le2.01r-2.02r<0 .
$$
Both exterior lengths are positive. In particular $p=a/g\le1/2$. Let $U_j=D/\sqrt g$. For total $P$ on that exterior piece, set $V=P/\sqrt a$. Gaussian conditioning in **A's marginal before the agreement test** gives
$$
 P\mid\text{history}\ \sim\ N(pD,a(1-p)),\qquad
 E[V^2\mid\text{history}]=1-p+pU_j^2 .
$$
For example, subtract $p$ times the whole increment from the exterior increment. The residual has zero covariance with the whole increment, hence is independent in the Gaussian law. Extend $V$ by zero off $S_j$.

On $S_{j+1}\subseteq S_j$, the new unobserved gap is exactly this exterior piece. Where defined, $U_{j+1}=V$ there. Its square is nonnegative even on histories discarded by the comparison. Thus
$$
 m_{j+1}:=E[1_{S_{j+1}}U_{j+1}^2]
 \le E[1_{S_j}V^2]\le1+\tfrac12 m_j.
$$
Initially $m_0\le1$ by dropping the indicator from the square of a standardized Gaussian on the fixed gap of length $R-w$. Consequently $m_j\le2$. Since $g\le1.125s$, this proves
$$
 \left\|1_{S_j}D/\sqrt s\right\|_2\le1.5 .
$$
The equality for the conditional moment would generally be unjustified **after** checking agreement. The indicator argument only needs it before the check.

## 4. Average the comparisons

Let $J_j$ indicate that the first $j$ turns kept the original differing endpoint. At fixed bits this is a constant. Its average over all addresses is $2^{-j}=s/R$, without conditioning on survival. On $S_j$ the length discrepancy is $d=d_0s/R$ and the strip discrepancies are $d_0J_j$ and $E_0J_j$. The [extra cut estimates](cart-align.md#the-extra-cut) give
$\|1_{S_j}d_0\|_2\le1.9$ and $E[1_{S_j}E_0]\le2.5$ at each fixed address.

The [density derivative](cart-align.md#failed-draws) bounds the draw failure contribution by
$$
 E\left[1_{S_j}\left(0.8+1.15|D|/\sqrt s\right)d_0\right]
 \left(\frac1R+\frac{J_j}{s}\right).
$$
Cauchy–Schwarz bounds the expectation by $1.9(0.8+1.15\cdot1.5)$. Average the bits only now. Summing and multiplying probabilities by $R$ gives a draw charge of at most $9.595n$.

For cut disagreements the [slope bracket](cart-align.md#4-charge-the-shift-in-its-actual-direction) is fixed given the entering history. Though the observed heights are random, the bracket uses the deterministic upper error bounds on the checks. The event of common draws, passing checks and different winners is contained in the event of different tilted winners in A. Apply the [tilt lemma](cart-tilt.md) in A's marginal, without restricting its law to common draws. In (4) of the alignment note use the last shift $|e|=d_0 T/R$, $\sum_s s^{-1/2}\le0.3025/\sqrt u$ and $r^2\sum_s s^{-1}\le u$. With the same order of averaging, the scaled cut charge is at most
$$
 4.45\left(0.574\cdot1.9T + 1.85\cdot2.5 n
 +13.3\cdot1.9\cdot0.3025u+0.92\cdot1.9u\right)
 \le 4.86T+21n+42u .
$$
Finally $J_n=1$ costs at most $T$ in these units. With no failures and $J_n=0$, the last shift matches lengths, both exposed strips and the remaining total agree and the completed trees coincide up to translation. Thus the average probability of failure **on** $G$ is bounded by
$$
 P_*=(31n+42u+5.86T)/R .
$$

## 5. Addresses and locations

For each marginal separately, work first on one full path with all its addresses. The true path statistic is the spatial mean of the capped score, averaged over the two roots for the forest. It lies in $[0,8]$. At each of the $2^{n+1}$ addresses integrate the capped score down from the terminal node over that interval, divide by $T$ and set the result to zero off the marginal's own good event.

On this good event no ancestor contributes, since each has length at least $112u>16L$. The terminal intervals partition the domain and $2^{n+1}T=2R$, so their **uniform address average** is the spatial mean. Each contribution lies in $[0,10]$ because terminal lengths are at most $T+2r\le1.25T$. This normalization accounts for the unequal lengths of the leaves.

Now compare the two expectations at each fixed address using its own coupling. The two zeroed quantities agree on $G$ and successful matching. Their difference is bounded by 10 otherwise. Averaging costs at most $10(P_*+R^{-6})$. Restoring the omitted forest statistic costs at most $8R^{-6}$ in the direction $B(R)-B(2R)$. Restoring A can only decrease this difference. This proves (1) with room in the exceptional term. It requires no joint coupling of all addresses and no full-risk moment estimate.

## 6. Keep the terminal length in the sum

At doubling $k\ge0$ set $D_k=1048576\cdot2^k$, so $D_k\le R\le2D_k$. Then $20\le u^3\le21+k$ and
$$
 n\le k+13,\qquad u\le2.76+k/20,\qquad
 D_k T\le(256+6.4k)R .
$$
Indeed $T\ge64u>128$ gives the first inequality. Cube the upper bound on $u$ for the second. For the third, if $n\ge k+12$ then $D_kT/R=D_k2^{-n}\le256$. Otherwise $T\ge512$, so $u>4$ and $k\ge44$. In that range $(2+k/20)^3\ge21+k$ by expansion about 44. Hence $T<128u\le256+6.4k$.

Absorb $40/R^6$ into $1/R$. The resulting upper bound in (1) is
$$
 \frac{20200+710k}{D_k}=A_k-A_{k+1},\qquad
 A_k=\frac{41820+1420k}{D_k}.
$$
Write each target length as $2^k$ times a starting length in $[2^{20},2^{21}]$. Telescoping the finite sum loses at most $A_0<0.040$ uniformly. The calculation only needs the one-sided drops. No limiting phase or continuity assertion enters.

## 7. Scope and reproducibility

[CartAudit.lean](../lean/HaarRisk/CartAudit.lean) verifies the split-noise identity, integration over the location on a fixed tree and the comparison with any finite pruning. It checks the retained fraction, the survival step **given the conditional second moment**, the moment recursion and draw estimate, and the arithmetic combining the comparison bounds. It also checks the finite address average and exceptional-event inequalities given the pathwise identities, the dyadic estimates, the conditional gap and its statistical implication. [Build and inspect the axioms](cart-status.md#what-to-verify-next) with the rest of the CART files.

The Gaussian construction, localization, density comparison, tilt argument and the derivation and summation of the failure probabilities still need mathematical review. In particular `Audit.branch_gap` takes the one-step bound and cost domination as inputs. It has no axiom asserting that Brownian CART satisfies them.

The [archived test](cart-peaks.md#5-outcome) used the same threshold 3.08 throughout. Rechecking the integer products gave 128 of 128 above 10,000 and 3968 of 3968 above 20,000. The respective smallest product floors were 5,895,541,055 and 24,477,464. The change in the deterministic implication uses no new data or choice of stake. A failure of a uniform gap above 3.040 with positive slack implies a bad starting length under (1) and cost domination. Then `Audit.gap_test` gives the same level 0.0001 bound on passing, given the per-look bounds at that length.

The [arithmetic checks and guarded fixtures](../sim/cart/branch/README.md#checks-without-drawing-new-paths) can be run separately. The rational union bound for a path's bridge bands and tail replacements is below $5.535\cdot10^{-6}$. This checks the allowance used in the mean test given the [sampling argument](cart-anchor.md#2-coupling-the-input-bits). The replay checks the decision from stored scores. The random words were not recorded, and neither these checks nor Lean verify all floating-point paths or the random-input model. A deterministic starting-mean bound and transfer to a growing sample tree remain open.
