# When equal heights change the leading count on a quadratic grid

**Reviewed paper argument.** This extends [the phase argument](grid-phase.md)
(GP), conditional on its crossing, word and transfer estimates. See the
[phase report](../reviews/grid-ratio-upper-referee.md) and the
[subdivision report](../reviews/grid-subdivisions-referee.md) from two
independent AI reviewers. The extension remains on paper. The [Lean order
theorem](grid-quadratic.md) alone cannot distinguish the two constants.

## The two counts

Let $f(x)=1+s(x-1/2)$ with $0<s<2$, $G/n^2\to d\in(0,\infty)$
deterministically. Write $m_G^-,m_G^+$ for the least and greatest occupied
counts of exact grid minimizers. For a fit $H$, write $v(H)$ for the number
of its maximal constant positive pieces, and $r(H)$ for the greatest occupied
count obtainable by subdividing these pieces without changing $H$.
We may insert all grid points on each piece where the empirical cumulative
count equals the fitted one. Each such interior point strictly separates
integer counts, and inserting any subset leaves the other points feasible.

All pointwise statements about $q_\pm$ use irrational resolutions. Values
at rational resolutions can be set to zero in the spatial integrals, since
each occurs at most once. This convention makes no claim about a pinned
endpoint at a rational resolution.

**Claim.** With $z(x)=ds/f(x)^3$, define
$$
J_\pm(d)=\kappa\int_0^1 (sf(x))^{1/3}q_\pm(z(x))\,dx.
$$
Here $q_-=q_{\rm lin}$ from GP §4. Define $q_+$ by the same rule, maximizing
the count only at the **last** comparison. Then
$$
\mathbb E\sup_{H\ \mathrm{optimal}}\left(
 |v(H)/n^{2/3}-J_-(d)|+|r(H)/n^{2/3}-J_+(d)|\right)\longrightarrow0.
\tag{1}
$$
In particular $m_G^\pm/n^{2/3}\to J_\pm(d)$ in $L^1$, and
$m_G^+/m_G^-\to_P J_+(d)/J_-(d)$. The denominator is positive by the
forced gaps. For $d_*=(1+s/2)^3/s$,
$$
J_+(d)>J_-(d)\quad(0<d<d_*),\qquad
J_+(d)=J_-(d)=\kappa\int_0^1(sf)^{1/3}\quad(d\ge d_*).
\tag{2}
$$
Thus even a positive affine density has a leading count gap. At this scale
the whole leading gap can be realized by subdividing **any one** optimum.

## Why the last comparison suffices

Use the rank paths of GP. An edge of length $k$ and displacement $m$ has
slope $a=m/k$ in displacement coordinates. Optimize the primary cost, then
use the GP moment comparisons, before making any count choice. For irrational
$z$ and fixed total, any two remaining paths have the same measure
$$
\sum_{\mathrm{edges}} k\,\delta_a .
$$
Indeed the zeroth and first moments are the prescribed rank length and
displacement. Primary equality separates the rational constant and the
coefficient of $z$, giving the second moment. The secondary comparisons give
all higher moments. Polynomial interpolation on the finite union of the two
supports now identifies each mass.

The adjacent merge inequality of [RF §1](renewal-fifth.md) gives
$0\le a-a'\le z(k+k')$ before ties are broken. Hence slopes are in decreasing
order, allowing equality. The measure recovers the entire piecewise linear
path. Merging equal slopes preserves the primary cost, every moment and the
endpoints. Its inverse at a return with integer interpolated displacement
does too. The least count is the number of runs of this common path, and
the greatest inserts every such return. In physical coordinates the width
per observation is $B+a$ cells, so these subdivisions are **exact** ties
for every admissible $B$. The reduced maximum used in [pilot-second](pilot-second.md)
excludes these subdivisions and answers a different question.

## Transfer of both rewards

Here are the changes to GP that justify (1).

1. In the free cycle problem use either reward of the common path above.
   After fixing the short word, only finitely many phases tie distinct totals.
   Elsewhere both rewards are piecewise constant and bounded by the number of
   gaps. Include one edge for the forcing gap. Define $q_\pm$ as the expected
   cycle rewards divided by the expected cycle size, averaging over uniform
   phase. The ordinary marked averaging of GP §1 applies to both rewards.
2. In GP §2 the largest-gap correction bounds the excess in **primary** cost
   for every endpoint. Except on the discarded runs, the free total is forced.
   At the correct total, a better secondary choice on a run improves the whole
   path by replacement, since the moment comparisons add in lexicographic
   order. Thus either extremal count at that total agrees with its free
   reward. A forcing boundary cannot be erased by an equal-slope merge,
   since the resulting path would skip a forced return. The uniform endpoint
   conclusion, including the trimmed version, follows for both rewards.
3. Apply GP §§5–7 to a chosen optimal fit, first collapsing it, then refining
   it fully. These are still exact minimizers, with identical cumulative curve
   and crossing set. On each retained finite word the endpoints are forced.
   GP §7 realizes all bounded candidates, including each added return, and
   rules out unbounded minimizing increments. For any sequence of positions
   tending to an irrational resolution the physical minimizers eventually
   have the same primary and secondary data as the corresponding model
   minimizers, by the finite comparison in GP (2). Thus they have the same
   reduced path at those endpoints. A cut retained in a collapsed fit
   separates different slopes. A fully refined fit misses no realizable
   equal-slope cut. Cutting at the outer endpoints of a word may affect the
   run count by at most two, harmless after division by the word size.
4. For each reward bound its count on the word by the extrema over endpoint
   residues, allowing the two boundary errors and the trimmed gaps. GP §8
   applies verbatim to those bounded functions, first truncating the words
   at fixed size $M$, then sending $M$ to infinity. Rational resolutions
   have zero spatial measure. Uniform integrability follows from the same
   crossing bound as for GP (3), since fully refined bins still end at
   crossings. To obtain the supremum in (1) select a maximizing optimal
   partition on each sample with deterministic tie breaking. There are
   finitely many grid partitions and all bounds used by GP apply to such
   a selection.

## An isolated pair gives a strict gap everywhere below saturation

Fix irrational $0<z<1$ and let $p=\Pr(K>1/z)$ for a Borel gap $K$.
A cycle consisting of two unit gaps and then a forcing gap has probability
$e^{-2}p$ and the expected cycle length in gaps is $1/p$. In the short
run, let $t$ be the mean of the two preferred increments modulo one,
centered at zero. They are $t+z/2,t-z/2$ after an integer translation.
For
$$
 |t|<\min\{1/4,(1-z)/2\}
$$
both round uniquely to zero and the best merged increment is also zero.
These are the only two partitions of this run, with the same cost and all
moments equal. They differ by one edge. All other cycle differences are
nonnegative. Consequently
$$
q_+(z)-q_-(z)\ \ge\ e^{-2}p^2\min\{1/2,1-z\}>0. \tag{3}
$$
For $z>1$ the split test forces every return. The set where $z(x)<1$
has positive length exactly for $d<d_*$. This proves (2).

## The upper branch and a numerical example

For $z>1/2$ any skipped return with distances $u,v$ must have $uv=1$.
On a pair of unit gaps an odd total strictly improves by splitting, an
even total splits at identical slope. Thus $q_+=1$ there. By [the pair
calculation](poisson-transition.md#3-the-large-endpoint-is-explicit),
$q_-=1-e^{-2}(1-z)_+$ almost everywhere on this branch. In particular
$J_+$ reaches its free value at $d_*/2$. Below that threshold, whenever
$0<z<1/2$, the same isolated pair with $t$ close to $1/2$ has uniquely
optimal merged odd increment. The best split costs $1/2-z$ more there,
so $q_+<1$ and the threshold is sharp.

For the ramp $f=1/2+x$, $d_*/2=27/16$ and $d_*=27/8$. At $G=2n^2$,
$$
\frac{J_+(2)}{J_-(2)}
=\frac{I}{I-e^{-2}\int_{\sqrt[3]2}^{3/2} a^{1/3}(1-2/a^3)\,da}
=1.008442468257\ldots,\qquad I=\int_{1/2}^{3/2} a^{1/3}\,da .
$$
[Exact finite checks](../sim/transition/tie_check.py) exercise the two
rewards and the local comparisons. They do not verify the probabilistic
transfer. The proof takes $n\to\infty$ at fixed $d$. It gives no uniform
error bound as $d$ tends to zero.

## The iterated limit

The new [subdivision estimate](grid-subdivisions.md), if correct, has a
consequence even though its proof uses no phase averaging. Fix $0<d<1$
and apply (6) there to $G=\lfloor d n^2\rfloor$. With $h=d^{-1/5}$,
(1) here gives
$$
 0<h(J_+(d)-J_-(d))\lesssim_f
 (1+\log h)^{-1}+h^{-1/4}\log^2(2+h).
$$
Indeed the maximum subdivision count has precisely the limiting coefficient
$J_+-J_-$ by (1). Since $J_-(d)\gtrsim_f1/h$ by [RF](renewal-fifth.md),
$J_+(d)/J_-(d)\to1$ as $d\downarrow0$. The strict inequality applies
below saturation, as here since $d_* > 1$. This concerns the spatial
averages. A [joint limit](grid-ratio-upper.md) needs more work.
