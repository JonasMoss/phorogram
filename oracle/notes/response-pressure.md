# Removing short bins from the pressure comparison

Conditional paper reduction using [geometry](critical-geometry.md),
[exterior shifts](rare-exterior.md) and [long risk](critical-long.md).
Write $P=L+(11/3)l$, $l=\log L$, $\lambda=P+s$, $s=o(L)$,
$x=2l+s\to\infty$, $\rho=e^{-x/2}$ and
$A_\alpha=\int_{\rm slopes}f^\alpha/(3\sqrt{2\pi})$.

## Two perturbations

Maximise the original score minus $vQ+yM$, with
$$
 Q=\sum_{\rm slope\ longs} f(x_i)^\gamma
       \min(z_i,Z_{\max})^3/2,\qquad
 M=\sum_{\rm shorts} f(x_i)^\alpha,
$$
where $x_i$ is the left end and $z_i=|I_i|/(hr(x_i))$.
Take $Z_{\max}$ fixed above the entire regular range.
Write $V(s,v,y)$ for the expected supremum divided by $d$,
$U(s,v)$ for the same with all widths strictly above $u=hL^{-6}$.
These functions are finite convex at fixed $n$. Use completed laws
and measurable approximate selectors by selection on Borel score
superlevels over the finite union of partition spaces (round the
supremum down on a fine countable mesh).
At $v=y=0$ the selected $\mathbb E Q/d$ equals $3T/2-J$ up to
$o(1/L)$ by the discarded cubic estimate in the long risk draft.

**Claim.** Uniformly for bounded $v$,
$$
 V(s,v,0)-U(s,v)=2A_\alpha\rho+o(\rho+L^{-1}).                  \tag{1}
$$
The leading term does not depend on $v$.

For any one-unit selector put $m(y)=\mathbb E M/d$. For fixed
$K$ and $0\le y\le Kl$ we use
$$
 m(y)\le C\rho e^{-y/2}+O(L^{-3}),\qquad
 m(y)=A_\alpha\rho e^{-y/2}+o(\rho)
 \quad(y=O(1),\ s\text{ bounded above}).                         \tag{2}
$$
Here are the changes to the paper estimates.

* The bounded long tilt costs $O(1)$ per term. The nonnegative
  short surcharge cannot spoil the count bound under merging
  into a long. When the merged interval is short, possible extra
  cost $O(l)$ per tile is absorbed. The local shape proof still
  works, and deletion of an isolated short implies
  $Z^2\ge\lambda+y-O(1)$, since the surcharge weight differs from
  the local reference by $o(1/l)$. Thus if $s+y>C_0l$ for a sufficiently
  large constant there are no regular slope marks on good tiles.
  Bad slope tiles and boundary strips cost $O(L^{-6}+1/d)$
  in normalised count by taking large confidence exponents and
  surplus powers. All flats together cost $O(L^{-3}+1/d)$.
* Otherwise include the exterior perturbations exactly, leaving
  the two interior long tilts as bounded terms in the proxy.
  They depend on anchors and cut, not the shifted motion. On
  moving a regular cut within a core or adding a short, their
  change is $o(1)$ by Hölder continuity and Lipschitz clipping.
  Thus the two shifts and local score differences are unchanged
  to the requisite precision. The local threshold becomes $x+y$.
  Use the [conditional scan](critical-rare.md) at this threshold,
  still $o(L)$, retaining the additive $O(L^{-6})$ tile failure
  in the upper bound. The slack cost after aggregation is $O(1/d)$
  at fixed tolerance. Phase averaging gives (2). Only the second
  statement needs relative error and there $\rho e^{-y/2}\gtrsim L^{-1}$.

## Terminal comparison

First fix the confidence exponent and scan cap. The constants
in the regular-length tests can be fixed independently of any
fixed $K$ since $K l=o(L)$ and the local surcharge weight error
is $O(Klh)$. Thus the cap gives a common $C_0$ before choosing
$K>C_0+3$. At $y=Kl$ the expected total number $B$ of
shorts is $O(d/L^3)$ by the first bullet. We show
$0\le V(s,v,Kl)-U(s,v)=O(L^{-2})$.
Work on the global good event, paying negligible polynomial tails.
The sum of $Z_i^2$ over any $O(B)$ distinct selected bins of
width $\le hL^3$ is $O(LB+R)$ by the simultaneous surplus bound
with $\mathbb E R=O(dL^{-6})$.

We also use $\mathbb E n\int(g-f)^2=O(dL)$ for the perturbed
empirical fit $g$. Indeed §2 of geometry gives $O(d)$ expected
bin count by summing over all tiles. Hence the expected sum of
$Z^2$ is $O(dL)$ using the surplus bound and the dyadic estimate
of the long draft for bins beyond $hL^3$. For projection error
the long draft's fixed-point slope length moments still apply:
splitting off two deterministic long chunks costs only $O(L)$
in extra penalties even when a remainder is short. Integrate
the second length moment over slopes, use the endpoint estimate
at junctions and zero bias on flats.

Within each run of shorts form consecutive groups just exceeding
$u$ (hence at most $2u$), leaving a tail of width at most $u$.
If a group exists append its tail to the last group. Otherwise
attach the whole run to a neighbouring original long, allowing
attachments on both sides. This yields a long-only competitor.
Penalty and tilt changes cost $O(LB)$. In the empirical convex
score the merge loss is bounded by a constant times
$n\sum |I_i|(g_i-c)^2$ per merged group for any common reference
$c$ in the compact positive range, by Taylor and Jensen.
For all-short groups use the density at the start, costing
$O(LB+R)$ in total by Lipschitz continuity and $nu^3=o(1)$.

For attachments use the original long height as reference. Besides
the same short noise and variation cost one needs at most
$Cnu(g_{\rm long}-f(e))^2$ per touched endpoint $e$. For a long
shorter than $a=hL^{-3}$ this is $O(Z_{\rm long}^2+nua^2)$,
absorbed by the same surplus estimate. Otherwise averaging over
length $a$ inward bounds it by
$$
 C(u/a)n\int_{\rm long}(g-f)^2+C nua^2 .
$$
Sum with multiplicity at most two and use $u/a=L^{-3}$.
The total expected cost is $O(d/L^2)$ as claimed.

## Integration and the remaining long-only target

For $y'<Kl$ or $y'=Kl$, $0\le y<y'$, the drop of $V$ lies between
$(y'-y)m(y')-1/d$ and $(y'-y)m(y)+1/d$ by testing both fits.
Use a fixed mesh up to a large fixed cutoff and unit steps thereafter.
By (2) the latter sum after cutoff $B_0$ costs
$O(\rho e^{-B_0/2}+lL^{-3}+l/d)$. Let mesh size tend to zero
after the large-sample limit and then send $B_0$ to infinity.
This proves (1) along subsequences with $s$ bounded above. For
$s\to+\infty$ the upper sum alone is $o(1/L)$, which suffices.

For $a>0$ put $D_a^\pm(s)=[U(s,\pm a)-U(s,0)]/(\pm a)$.
The scaled long risk therefore satisfies
$$
 -D_a^+(s)+T/L-o(\rho+1/L)
 \le H_n(P+s)\le -D_a^-(s)+T/L+o(\rho+1/L)
$$
for fixed $a$, by the same testing argument at $v=0$ and the
long expansion. No differentiation of an empirical optimum is needed.
One sufficient long-only target for the argmin theorem is, for both signs,
$$
 D_a^\pm(s)=c_n-bs/L+O(a/L)+o((1+|s|)/L)
$$
with $c_n$ independent of sign and offset and uniform big-O
constant for small $a$. At bounded offsets send $a$ to zero.
On positive diverging offsets the short pressure error is negligible.
On negative diverging offsets the weaker $o(\rho)$ error suffices
because the short risk itself is asymptotic to $A_\gamma\rho$
and dominates $(1+|s|)/L$. This last argument proves exclusion
of those offsets, without requiring an error linear in the absolute offset. The
long-only target remains an additional estimate.
