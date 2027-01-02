# A finite band of Brownian modes suffices

Conditional paper reduction using [the finite count and variance estimates](response-interlace.md).
The threshold in [the price criterion](response-profile.md#the-exact-obstruction)
can be tested by changing only finitely many independent Gaussian
coordinates. There is no regularity assumption on the slope of the pressure.

## Experiment

Fix $p\to\infty$, $m=\lceil p\log p\rceil$ and a bin penalty $t$
uniform on $[1-1/(2p),1]$, independent of everything else. Use
the homogeneous experiment with noise path $V$ in place of $\tau W$.
More precisely, minimise the sum of
$$
 t-\frac{(Y(b)-Y(a))^2}{b-a},\qquad Y(x)=\sqrt6\, x^2/2+V(x)
$$
on $[0,m]$ at widths in $[1/2,2]$. Write $C(V,t)$ for the count.
At every fixed path the unnormalised value is the minimum of finitely
many affine functions of $t$ and the count is its derivative except
at finitely many points. This observation permits an accurate transfer
even when optimisers change abruptly.

Set $a=p^{-1/2}$, $b=(p+2)^{-1/2}$. Let $W_0,W_1$ interpolate
the same Brownian motion $W$ linearly on nested regular grids of
steps comparable to
$$
 h_0=p^{-1/3}(\log p)^2,\qquad
 h_1=p^{-1}(\log p)^{-2}
$$
respectively (round down to dyadic steps). The paths $W_0$,
$W_1-W_0$, $W-W_1$ are independent by Gaussian projection.

**Claim.** The universal offset criterion is equivalent to
$$
 \mathbb E[C(V_0,t)-C(V_1,t)]=o(\log p),                        \tag{1}
$$
where
$$
 V_0=bW_0+a(W-W_0),\qquad V_1=bW_1+a(W-W_1).
$$
Thus only the amplitude on the middle band changes. The other
coordinates are still present as a common environment. In particular
the residual bridges cannot simply be removed from both optimisations.

## Price averaging preserves the obstruction

First compare $aW$ and $bW$ at the same $t$. For $r=p,p+2$,
dilating time by $d=t^{1/3}$ and dividing costs by $t$ yields
unit penalty, horizon $m/d$, amplitude $(rt)^{-1/2}$, and allowed
spacings $[1/(2d),2/d]$. The spacings may be restored to $[1/2,2]$
with exponentially small count error. Indeed, optimise in the common
relaxation $[1/4,4]$. A chain containing any spacing outside
$[3/4,5/4]$ admits a fixed positive deterministic improvement on
a fixed sufficiently large run containing it by replacement by
equally spaced intervals with nearest integer count. This argument
works at the very ends by using a one-sided run. The unit-cell
oscillation test in the interlacing proof therefore puts every
relaxed optimum inside both original classes except with probability
$O(m e^{-c p})$. On success the optimal chains agree as sets. Their
counts agree almost surely by fitted-height uniqueness and strictly
increasing adjacent chord slopes on the good event, decreasing the
oscillation cap if necessary.

By the count transfer and dilation identity, uniformly in $t$,
$$
 m^{-1}\mathbb E_W C(r^{-1/2}W,t)
 =d^{-1}\left[\tfrac23 F((rt)^{-1/2})-
     \tfrac12(rt)^{-1/2}j(rt)\right]+O(m^{-1}).
$$
Hence the difference for $p$ minus $p+2$, multiplied by $p/m$ before
taking expectations of counts, equals
$$
 \tfrac12\sqrt p\,[j((p+2)t)-j(pt)]+o(1)
$$
using bounded slopes. This remains valid after averaging in $t$.
The bracket lies between $j(p+1)-j(p)$ and
$j(p+2)-j(p-1)$ by monotonicity. The upper one telescopes over
three unit increments. This proves equivalence for the full paths.
The additional unit of amplitude parameter provides room for the
price average.

## Coarse part

For $aW$ the same dilation gives count variance $O(m/k)$,
$k=p^{1/3}/\log p$, uniformly in $t$. The proof of (2) of
[the count estimate](response-interlace.md#removing-coarse-noise-from-the-comparison)
is unchanged for horizon $m/d\asymp p\log p$.
Scaling just $W_0$ to amplitude $b$ instead of $a$ changes
$D_0\asymp m/h_0$ Gaussian coordinates. The likelihood ratio has
variance $[1-(2/(p+2))^2]^{-D_0/2}-1=O(D_0/p^2)$.
Cauchy–Schwarz bounds the count change in expectation by
$O(m/(p\sqrt{k h_0}))=o(\log p)$, uniformly in $t$.

## Fine part

For $V_1$ versus $bW$ the perturbation is $(a-b)(W-W_1)$.
Let $H$ be its supremum absolute value. Reflection on the grid
intervals and a union bound give
$$
 \|H\|_2=O(p^{-3/2}\sqrt{h_1\log p})=o(p^{-2}).
$$
The parabolic drift in the raw score is unbounded with the horizon,
so first subtract the common linear cross term. For
$D=V_1-bW$ this term in the score difference is
$-2\sqrt6\int_0^m x\,dD(x)$, defined by integration by parts.
Indeed on each edge $[u,v]$ the drift contribution is
$-2\sqrt6\,(u+v)(D(v)-D(u))/2$; replacing the midpoint by
the integration variable costs $O(H)$ per edge by integration
by parts. The remaining squared noise terms differ by at most
$C H(H+b\,\mathrm{osc}_{[u,v]}W)$ per edge. There are at most
three starts per unit cell and the Brownian oscillation on its
triple enlargement has bounded second moment. Thus after subtracting
the common term the supremum absolute difference over all partitions
has expectation $o(m/p^2)$ by Cauchy–Schwarz. The same estimate
holds for the two minima at either endpoint penalty. Subtracting the
two endpoint comparisons cancels the common term. Division by the
penalty window length $1/(2p)$ gives
$$
 |\mathbb E[C(V_1,t)-C(bW,t)]|=o(m/p)=o(\log p),
$$
by the derivative identity. This proves the claim. This reduction isolates the middle band.
The [cut-tube draft](response-tubes.md) proposes a direct proof
for all bands together, bypassing the penalty average.
