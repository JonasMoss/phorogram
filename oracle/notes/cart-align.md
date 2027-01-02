# Delaying the last alignment of a CART branch

*Brownian model. Paper proof awaiting review. The sign of the long-root comparison remains open.*

In [the one-pass coupling](cart-cancel.md) the length discrepancy halves on every centered agreement. To finish, move one last search window by the remaining half-discrepancy so the retained intervals coincide. The previous estimate charged $1080 A_{2T}T/R$ for this shift alone, with $A_s=1.1+55u^2/\sqrt s$. Here we charge **$4.86T/R$** and can take three more centered steps. The direction of the shift is known. We bound the effect of a one-sided tilt directly under the conditional bridge law using [Gaussian integration by parts](cart-tilt.md).

## 1. Bounds

Use the [single-root conventions](cart-long.md#1-statement-and-consequence-for-equal-bins), $L=2\sqrt[3]6$, $C(R)$ the expected optimal pruning cost per length including root noise and $B(R)$ the expected [capped branch score](cart-local.md#2-a-bounded-quantity-along-one-branch), so $B(R)\le LC(R)$. Put
$$
 h=\log_2 R\ge20,\qquad u=h^{1/3},\qquad
 P(R)=\frac{35h+800u}{R}.
$$
We claim that the probability of failing to match a fair address on the simultaneous good event is at most $P(R)$ and
$$
 |B(2R)-B(R)|\le10P(R)+40R^{-6},\qquad
 L|C(2R)-C(R)|\le37u^2P(R)+10^4R^{-3}. \tag{1}
$$

The following are upper bounds on total absolute change over **all subsequent doublings**. Lengths are physical.

| Mean | From length | Total change below |
|---|---:|---:|
| $B$ | $2^{20}$ | 0.062 |
| $B$ | $2^{28}$ | 0.0003 |
| $LC$ | $2^{26}$ | 0.036 |
| $LC$ | $2^{31}$ | 0.002 |

Thus a uniform continuum lower bound of **3.08** for $B$ on $[2^{20},2^{21}]$ would imply a gap above 3 of at least 0.018 at all larger lengths. That lower bound is a hypothesis.

The [surviving-gap calculation](cart-audit.md) sharpens the first row to less than 0.040. It uses the same comparison with a smaller draw charge and keeps the actual terminal length when summing. The original estimates below also cover the full risk.

## 2. Shorter terminal intervals

Set
$$
 r=8u,\quad w=1.01r,\quad n=\lfloor\log_2(R/(64u))\rfloor,\quad
 T=2^{-n}R\in[64u,128u).
$$
Use [the same exposure and coupling](cart-cancel.md#3-common-increments-and-totals) with these parameters. The nominal parent length $s=R2^{-j}$ at step $0\le j<n$ satisfies $s\ge2T\ge16r$. Since $n\ge12$, the final signed displacement $e$ of B's window relative to its midpoint satisfies $|e|=2^{-n}d_0\le0.01r$ when the extra root cut is within $r$ of its midpoint. All earlier shifts vanish.

On each marginal path require the [oscillation bound](cart-cancel.md#2-the-scale-of-the-last-comparison)
$$
 |W(x)-W(y)|\le 3.5\sqrt h(\sqrt{|x-y|}+3/8).
$$
The joint event $G$ still has failure probability at most $R^{-6}$. Indeed there are at most $129R$ grid points per path at spacing $1/64$. The Gaussian pair tests on both paths and cell excursion bounds together cost at most $2^{16}R^2 e^{-6.125h}\le R^{-6}$ for $h\ge20$. We use $G$ to justify local checks and bound exceptions, never to condition the next draw.

At length $l$ with $|l-s|\le2r$ we have $l\ge112u$. The following estimates apply also at the extra cut of length $2R$. On $G$ the absolute increment is at most $3.6\sqrt{hl}$. For a cut at fraction $p$ the absolute chord residual is at most $(3.7\sqrt p+3.6p)\sqrt{hl}$ for $p\ge1/4$. Indeed $\sqrt l\ge17$ and $\sqrt{pl}\ge8.5$, so the additive $3/8$ costs slightly more on the partial increment. On the middle half the scaled score
$$
 S=(l^2/8)v+B_I/v,\qquad v=\sqrt{1-4x^2/l^2}
$$
at displacement $x$ is positive. Its winning height $H$ obeys $|H-l^2/8|\le7\sqrt{hl}$ and $k=4H/l^2\in[0.476,0.524]$. Multiply the comparison with $H$ by $v$ as in [the height transformation](cart-long.md#2-two-facts-about-large-nodes). At a winner we get
$$
 (1/2-k/(1+v))x^2\le3.6\sqrt{h/l}\,|x|+3.5\sqrt h(\sqrt{|x|}+3/8).
$$
The coefficient on the left exceeds 0.215 using $v\ge\sqrt3/2$. At $|x|=r$ the right side divided by $u^2$ is less than 13.43, versus $0.215\cdot64=13.76$. The ratios of the right-hand terms to $x^2$ decrease. Thus both windows contain their true winners, and the child length errors remain within $2r$ by induction.

Recall the paired state. Each interval carries two exposed end strips and the total $D$ on its intervening gap. Sample the central window increments together with both exterior gap totals by maximal coupling. Use only window winners and observable checks, stopping the comparison at the first failed check, failed draw or disagreement of winning coordinates. Fill unused pieces by the correct conditional laws. The same induction as in the one-pass proof gives the correct marginal path at each fixed address. The initial mismatch comes from the extra cut at $\hat x$ in the $2R$ tree versus the deterministic boundary $R$ of the forest. Write $d_0=|\hat x-R|$, $E_0=|W(\hat x)-W(R)|$. On entering step $j$ after centered successes,
$$
 d=|l_1-l_2|=2^{-j}d_0,\quad
 \text{strip width discrepancy}=d_0J_j,\quad
 \text{strip increment discrepancy}=E=E_0J_j. \tag{2}
$$
These are sums of absolute discrepancies. The bit indicator $J_j$ requires $j$ specified turns to keep the original differing endpoint, with probability $2^{-j}$. Both unexamined gaps have the same total $D$. At the last turn place B's window at the same distance as A's from the endpoint being retained. A successful turn then matches lengths. If $J_n=0$, both exposed strips and gap totals agree, so fill the remaining gap identically.

Incoming strip widths are at most $2.01r$ since previous cuts were centered. Thus each exterior gap length is at least $s/2-4.03r\ge0.2475s$, and the whole gap length satisfies
$$
 0.6225s\le s-6.02r\le g\le l\le1.125s.
$$
Check these bounds, the incoming length and displacement bounds, positivity, the increment, height and residual bounds on the window, and $|D|\le3.6\sqrt{hg}$. At the two gap endpoints also check that the chord residual is bounded by $7.2\sqrt{hl}$, using the absolute bounds on increments of length at most $l$. All checks use exposed data and pass on $G$.

## 3. A tilt bound under the actual conditional law

Fix an incoming history and turn before drawing the window. In A, with $z$ the coordinate from its midpoint, the conditional signed score on $[-w,w]$ has the form
$$
 S_1(z)=m(z)+N(z),\qquad
 m=l^2v/8+c(z)F(z),\quad N(z)=c(z)U(z),\quad c=1/v.
$$
Here $U$ is the centered bridge on the full gap restricted to the window, and $F$ interpolates the two exposed chord residuals. In particular $|F|\le7.2\sqrt{hl}$ and $|F'|\le9\sqrt{h/l}$ by subtracting gap and whole-interval slopes. The window stays strictly inside the gap. At any fixed tilt the maximizer is almost surely unique. Indeed in the Gaussian bridge one may project onto the Cameron–Martin direction equal to $zv(z)$ in the window and linearly extended to zero at the gap endpoints. Explicitly for this function $\psi$, the Gaussian $\int\psi'\,dW$ in a free Brownian representation of the bridge has covariance $\psi$ with the bridge and variance $\int|\psi'|^2>0$. Conditioning on the independent residual leaves an independent nondegenerate normal slope multiplying $z$ in $S_1$. A convex function of slope given by the maximum has at most countably many nondifferentiability points, including all slopes with distinct winners.

Throughout either window $|x|/l\le1.02/14$, so $v\ge0.989$, $l|c'|\le0.302$, $l^2|c''|\le4.5$ by differentiation. Thus
$$
 m''\le -1/(2v^3)+(2\cdot9\cdot0.302+7.2\cdot4.5)\sqrt h/l^{3/2}
 \le-0.46.
$$
For two sites distance $b$ apart with exterior lengths $a,d'$ in the gap, set $c_1,c_2$ to their two reciprocal factors. The bridge covariance gives
$$
 \operatorname{Var}(N_2-N_1)=
 \frac{ab c_1^2+bd' c_2^2+ad'(c_1-c_2)^2}{g},\quad g=a+b+d'.
$$
After division by $b>0$ the lower bound is $1-2w/g\ge0.79$. The upper bound is $0.989^{-2}+(g/4)(0.302/l)^2\,2w\le1.03$. Therefore the [Gaussian tilt lemma](cart-tilt.md#1-statement) bounds the conditional probability of different winners of $S_1(z)+tz$ at any two prescribed tilts by **4.4 times their separation**. This applies to A's marginal, before testing agreement of the draws.

## 4. Charge the shift in its actual direction

On common draws write $x_1=z$, $x_2=z+e$, $p_i=1/2+x_i/l_i$, and use $v_i,k_i,H_i$ as above. The whole increments $T_i$ are known before the draw. At height $H_i$, the transformed objective $v_i(S_i-H_i)$ has maximum zero, with the same winners. Its rough term is common, and its smooth part has derivative
$$
 G_i'=-T_i/l_i-x_i+K_i x_i,\qquad K_i=k_i/v_i.
$$
Hence
$$
 G_2'-G_1'=\Delta-(1-K_2)e+(K_2-K_1)z,\qquad
 \Delta=T_1/l_1-T_2/l_2 .
$$
Since $0\le1-K_2\le0.524$, the shift term lies between zero and $-0.524e$ in either order. If $|(K_2-K_1)z|\le M$, the slope difference is in a known interval containing zero of width
$$
 W=|\Delta|+0.524|e|+2M. \tag{3}
$$
Take the sum of the interval between 0 and $\Delta$, the interval between 0 and $-0.524e$, and $[-M,M]$.

For an interval $[a,b]$ so obtained use tilts $a/0.989-\epsilon$ and $b/0.989+\epsilon$ on the **original signed score** $S_1$. If both choose $x$, it also wins at zero. At another site $y>x$, $S_1(y)-H_1\le-(b/0.989+\epsilon)(y-x)$. Multiplying by $v_1(y)$ gives a deficit strictly larger than $b(y-x)$, which the change of smooth part cannot overcome. For $y<x$ use the lower tilt. Thus different window winners on common draws passing the checks require different tilted winners. Letting $\epsilon\downarrow0$, the joint conditional error is at most $4.45W$ by §3. No conditioning on a successful coupling is involved.

Here are explicit bounds on (3). Normalize lengths by $s$ and increments by $s^2$ in this paragraph. Put
$$
 \rho=r/s,\quad D_l=d/s,\quad e_* = |e|/s,\quad E_*=E/s^2,\quad
 y=\sqrt h/s^{3/2}\le1/1448 .
$$
Write $P=1.15 e_*+1.33\rho D_l$. From $l_i/s\ge0.875$, $\rho\le1/16$, and differentiation in $p$, we get
$$
 |p_1-p_2|\le P,\quad |v_1-v_2|\le0.296P,\quad
 |1/v_1-1/v_2|\le0.302P .
$$
The increments satisfy $|T_i|/s^2\le3.82y$ and the residuals $|B_i|/s^2\le5.2y$ since $p_i\le0.573$. Subtracting the two chords costs at most $E_*+3.82yP$ in normalized residual. Put $j_i=s^2/(l_i^2v_i)$. Then $j_i\le1.33$, $|j_1-j_2|\le3.03D_l+0.4P$. Compare maxima of $v_i/2+4j_i B_i/s^2$ as in [the shared-window estimate](cart-window.md#2-coordinates-and-hypotheses). This gives
$$
 \begin{aligned}
 |k_1-k_2|&\le0.17P+5.4E_*+64yD_l,\\
 |K_1-K_2|&\le0.34P+5.5E_*+65yD_l,\\
 |\Delta|/s&\le1.15E_*+5yD_l .
 \end{aligned}
$$
Take $M$ equal to $1.01r$ times the second upper bound. In original units, (3) becomes
$$
 W\le 0.574|e|+1.85E/s+13.3\sqrt h\,d/s^{3/2}+0.92r^2d/s^2. \tag{4}
$$

## 5. Average over histories

Include the indicator of the observable checks and survival so far when bounding moments at a fixed address. The estimates below apply without conditioning a marginal path on that survival.

### The extra cut

We use $\|d_0 1_{\rm valid}\|_2\le1.9$ and $E[E_0 1_{\rm valid}]\le2.5$. To prove these bounds, let $V(x)=W(R+x)-W(R)$ on $[-w,w]$ and $M_a=\max_x(V(x)-a x^2)$ there. At the extra root the transformed score, up to an additive constant, is
$$
 V(x)-x^2/4+\epsilon(x),\quad
 \epsilon(x)=-x\Delta W/(2R)+x^2(k/(1+v)-1/4).
$$
On the initial checks $|\Delta W|/(2R)\le0.012$ and $|k/(1+v)-1/4|\le0.0001$ on this window by the height and length bounds at $2R$. Therefore $|\epsilon(x)|\le0.005x^2+0.008$. At the winner $x=\hat x-R$ this yields
$$
 V(x)-0.245x^2\ge M_{0.255}-0.016,\qquad
 0.045d_0^2\le M_{0.20}-M_{0.255}+0.016.
$$
The right side of the second bound is always nonnegative. Brownian scaling gives
$E M_{0.20}\le(0.255/0.20)^{1/3}E M_{0.255}\le1.085 E M_{0.255}$,
since the scaled window at the smaller curvature is a subset of the other one. The tangent-line bound of [the tilt proof](cart-tilt.md#3-bounding-the-noise-at-the-winner) gives $E M_{0.255}\le0.725^2/(4\cdot0.255)+3/(4\cdot0.725)<1.55$. Thus the second moment of the displacement with indicator is at most 3.3. Also $V(x)\ge-0.016$ and $|V(x)|\le M_{0.255}+0.255d_0^2+0.032$, giving the asserted first moment. For a nearby root of length $R+\delta$, $0\le\delta\le1$, the initial extra strip gives these moment bounds immediately.

### Failed draws

Use the [joint gap density](cart-cancel.md#matching-the-exposed-data). For an exterior length $a$, write $\sigma^2=1/a-1/g$. The conditional Gaussian log derivative with respect to $a$ is $\sigma^2(Z^2-1)/2+\sigma ZD/g$ with standard normal $Z$. Because $E|Z^2-1|=4\phi_1(1)<1$ and $E|Z|<0.8$, half its expected absolute value is at most
$$
 \tfrac14\sigma^2+0.4\sigma|D|/g
 \le(0.8+1.15|D|/\sqrt s)/s .
$$
The same holds for the other exterior length and along the segment interpolating between the two geometries. The sum of absolute changes in the two exterior lengths is at most $d+d_0J_j$. Indeed the signed half-length change plus and minus the shift have absolute values summing to $d$ since $2|e|\le d$. Integrate the density derivative to bound total variation.

The [fixed-address gap bound](cart-cancel.md#5-summing-over-histories) still gives $\|D1_{\rm valid}\|_2\le\sqrt s+20u^2$. The endpoints lie within $(j+5)r$ of the nominal ones and $2\sqrt{8(j+5)r}\le20u^2$ for $h\ge20$. Apply Cauchy–Schwarz at fixed bits and then average (2). Multiplying probabilities by $R$, the total draw charge over the branch is at most
$$
 3.8\sum_s (1.95+23u^2/\sqrt s)
 \le3.8(1.95h+23\cdot0.3025\sqrt h)\le14h.
$$
Here $s=2^k T$, $1\le k\le n$, and $\sum_s s^{-1/2}\le2.42/\sqrt T\le0.3025/\sqrt u$.

### Failed cuts and the surviving endpoint

For a surviving address $d=d_0s/R$ and $E=E_0J_j$ with $\mathbb E_{\rm bits}J_j=s/R$ before restricting to survival. The last shift alone satisfies $|e|=d_0 T/R$. Applying (4) with the indicator included and multiplying by $R$, the total cut charge is at most
$$
 \begin{aligned}
 &4.45\left(0.574\cdot1.9T+1.85\cdot2.5h+
 13.3\cdot1.9\cdot0.3025u+0.92\cdot1.9u\right)\\
 &\qquad\le 4.86T+21h+42u ,
 \end{aligned}
$$
where $r^2\sum_s s^{-1}\le r^2/T\le u$. Finally charge the surviving original endpoint $J_n=1$ at its whole probability $T/R$. The union bound on $G$, multiplied by $R$, is therefore
$$
 14h+21h+42u+5.86T\le35h+800u.
$$
The shift now costs $O((\log R)^{1/3}/R)$. The $O((\log R)/R)$ terms still include the sum of comparisons at the earlier levels.

## 6. From matches to mean bounds

On $G$ stop a pruning at the first width at most $8.7u$. The leaf lengths are $tu$ with $2.175\le t\le8.7$. The cost per length divided by $u^2$ is bounded by
$$
 t^2/12+(3.5^2/t)(1+0.375/\sqrt{tu})^2\le8 .
$$
This is convex in $t$ by expansion, so check the two endpoints using $u\ge2.7$. All ancestors above the terminal level have length at least $112u$, forcing splits by the stopping bias and placing them outside the charged length range. Terminal lengths are at most $T+2r\le1.25T$.

As in [the address average](cart-cancel.md#6-from-addresses-to-profiles), divide the capped-score integral or optimal cost including root noise on a terminal interval by $T$. Clip at 10 or $10u^2$, respectively. These clips are inactive on $G$, and the address averages there give the desired path statistics. Exact matches give identical clipped observables. For exceptions use the same uniform $L^2$ cost bound and Cauchy–Schwarz as before. With $L<3.7$ this gives (1).

Both right-hand sides of (1) decrease with $R$ for $h\ge20$. On doubling, the main terms contract by a factor at most $(21/20)^{5/3}/2<0.55$, and the exceptions contract even faster. Divide the initial bounds by $1-0.55$ to obtain the table in §1. For example at $h=20,28,26,31$ one can bound $u$ above by $2.72,3.04,2.97,3.15$ respectively.

## 7. Verification scope

[CartTilt.lean](../lean/HaarRisk/CartTilt.lean) and [CartAlign.lean](../lean/HaarRisk/CartAlign.lean) check finite inequalities, the bridge variance formula, the deterministic tilt comparison, the error budget and the conditional gap implication. See the [build and audit commands](cart-status.md#what-to-verify-next). The Gaussian and Brownian probability arguments and the derivation of the moment and survival estimates remain on paper. The [mesh trials](../sim/cart/README.md#one-pass-with-shared-totals) used different window and terminal lengths and supply no certified bounds here.
