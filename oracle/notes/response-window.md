# A price window outside a sparse exceptional set

The [sharp price](critical-optimum.md) holds for every admissible
sequence by [SlopeSumOptimal.sharp](../lean/Penalised/FastSlopeSumOptimal.lean)
(**Lean**). No human has read this proof.

The alternative argument below is conditional on the [short pressure transfer](response-pressure.md),
[long risk calculation](critical-long.md), [homogeneous pressure estimates](response-dilation.md)
and first-order localisation in [the optimum problem](critical-optimum.md).

**Claim.** There is a deterministic exceptional set of real $L$ of
Lebesgue measure $o(\sqrt M)$ in $[M,2M]$. Along sequences with $L$ outside
this set the proposed optimal price is
$$
 P+2\log(A/(2b))+o(1),\qquad P=L+\tfrac{11}3\log L .
$$
Here optimality has the $o(1/L)$ scaled risk meaning in the optimum
problem. For arbitrary admissible width sequences the
[one-sided result](#one-sided-conclusion-for-every-sequence)
still gives $\liminf(\lambda-P)\ge 2\log(A/(2b))$.
The [Lean module](../lean/Penalised/FastResponseSecant.lean)
checks abstract secant inequalities, a conditional convergence
lemma and the ordering of the tilted slopes. The stochastic
pressure approximations are paper arguments.

A [further reduction](response-profile.md) gives a scalar minimum
at exceptional scales too. It proves necessity of a local slope
condition for the universal offset and narrows the upper window.

## Comparing the long-only score to Brownian pressure

Use the doubled empirical score and subtract the additive random
baseline obtained by using the tangent at the true density pointwise,
i.e. integrate $n(\phi(f)-f\phi'(f))$ against length and
$\phi'(f)$ against the counting measure. Its expectation divided by
$d$ is denoted by $K_n$. Let $U(s,v)$ be the expected **uncentred**
supremum divided by $d$ with only longs allowed, price $\lambda=P+s$,
and score tilt $-v f^\gamma\min(z,Z_{\max})^3/2$ on each bin wholly
on a slope, as in the short pressure transfer. Take fixed bounded
$v$, $s=o(L)$, $\lambda\ge L$. Set
$$
 k=f^{\gamma-\alpha},\quad c=L+vk,\quad
 t_v=(\lambda/c)^{1/3},\quad
 \tau_v=\sqrt{L/(c\lambda)},\quad q_v=1/\lambda.
$$

Write $F(\tau)$ for the infimal mean cost per length in normalised
Brownian units with spacings $[1/2,2]$ and costs
$z^3/2+1-\tau X-\tau^2 Q$ as in the homogeneous calculation.
We claim
$$
 K_n-U(s,v)=
 \int_{\rm slopes}\frac{f^\alpha}{r}\frac{\lambda}{t_v}
 [F(\tau_v)+\tau_v^2-q_v]+o(1/L).                              \tag{1}
$$
The term $\tau_v^2-q_v$ matters at this precision.

Tile slopes by deterministic intervals of local length between
$L^4$ and $2L^4$, in units $h$. On each interior tile use the local
long geometry with failure probability $O(L^{-30})$ by a union
bound on unit intervals. For a one-unit near optimiser restricted
to longs the split, merge and fixed-number comparisons work
unchanged: new chunks exceed $u$, merges preserve this constraint,
and the tilt costs $O(1)$ per bin. Thus all lengths there are
within a fixed small tolerance of $r$ in local units. For a lower
bound on the maximum use arbitrary tiled chains of lengths
$rt_v[1/2,2]$ with coefficients frozen at tile left. For an upper
bound on good tiles keep complete bins from the near optimiser,
discarding enough at either edge to leave between $2rt_v$ and
$5rt_v$ for regular replacements. The lost or added bounded number
of bins costs $O(L)$ in centred units by local empirical oscillation
bounds. Total normalised boundary cost is $O(L^{-3})$.

Here are bounds justifying discards at this finer precision. Work
on the global event of [§1 of geometry](critical-geometry.md)
and pay its polynomial tail separately. For an interval $I$ put
$D_I=\sup_{J\subset I}|N_J-nP(J)|/\sqrt{n|I|}$ over subintervals.
The centred score on a slope is bounded above by $C(1+D_I^2)$.
Indeed expand the empirical tangent score around the true bin
average. The constant-height estimation gain is $O(Z_I^2)$.
The population gap from the pointwise tangent is at most
$-c n|I|^3$ by the slope bound. The centred linear fluctuation
is at most $C |I|\sqrt{n|I|}D_I$ by integration by parts.
Use Young's inequality. On a flat the latter terms vanish and
the upper bound sharpens to $C Z_I^2$ without a tilt. For a
junction bin split only the unpenalised fixed-height tangent
comparison at piece boundaries. Drop the original nonpositive
penalty, bound any original tilt by a constant and impose no
minimum width on the artificial fragments. Fragments of length at least $(\log n)^2/n$ have
bounded positive empirical heights and $D_I=O(\sqrt{\log n})$ by
KMT and dyadic reflection. Maximising the tangent separately gives
the preceding bound there. Shorter fragments contain at most
$O((\log n)^2)$ observations by enlargement and cost this order
at the original bounded positive height. Thus junction contributions
from above are negligible after division by $d$.

On slopes with lengths in $[u,hL^3]$ the sum of the above positive
bounds on discarded tiles is negligible. Indeed the count of bins
of length at least $u$ meeting a given tile is $O(L^{10})$ and
the supremum of $D_I^2$ for those lengths meeting the tile has
second moment $O((1+\log L)^2)$ on the global event by KMT and
reflection on polynomially many dyadic boxes (the endpoint
correction has bounded moments). Cauchy–Schwarz with failure
$O(L^{-30})$ suffices. The finitely many end tiles with no
local geometry cost only a polynomial in $L$ before division
by $d$. For longer bins sum dyadically as in the long risk proof,
now using the oscillation on each triple enlargement to bound
$D_I$ as well. This costs $O(d/L^3)$ before normalisation.
Flats have the same $O(d/L^2+L)$ upper cost as in the long risk
proof for summed $Z_I^2$ (merge complete bins in $hL^3$ tiles).
For a lower comparison one long per flat costs at most $O(L)$
in expectation. Extreme global failures cost arbitrarily small
polynomial tails by bounded powers and the minimum width, using
the original score for zero counts. On failed tiles the Brownian
tiled optima below can also be restored at negligible cost by
Cauchy–Schwarz and the unit-cell oscillation estimates.

On failed tiles use an equally spaced comparator for the lower
bound. On regular lengths the absolute centred cost is bounded
by $C(L+D_I^2)$ by the same expansion, so these losses are
negligible too. On good tiles use the uniform long coupling of
[the score calculation](critical-long.md#score-comparison).
The larger tile length costs only polynomial factors in $L$.
On regular intervals its error per bin is $o(L^{-2})$: the KMT
path error is $O(\log n/\sqrt{nh})$ in local units and the drift,
clock and penalty errors are bounded by positive powers of $h$
times polynomials in $L$. To include the pointwise baseline,
expand the tangent difference about the bin average. Its random
linear term integrates the centred count process against a
$C^1$ test function with derivative proportional to $f'$.
After subtracting the frozen linear trend its variation is
$O(h^{1+\eta} L^C)$, so integration by parts against the centred count increment
from the left endpoint of this bin gives the same precision.
Use strict-left prefixes at both ends, also for selected cuts. The deterministic term is the integrated tangent gap,
with leading coefficient $f_0^{\alpha-1}$. Consequently in units
$hr$ the negative centred score divided by $f_0^\alpha$ on
each such interval is
$$
 c z^3/2+\lambda-\sqrt L X_I-Q_I + o(L^{-2}),
$$
using the homogeneous notation at that scale and absorbing the
slope sign into the motion. Take $Z_{\max}>4$. Dilation by $t_v$
and Brownian scaling turn this into $\lambda$ times the unit
cost with coefficients $\tau_v,q_v$. This calculation compares
suprema under a simultaneous coupling, with no conditioning on
which partition wins.

The finite-horizon error after normalisation is $O(L/L^4)$ by
the homogeneous repair bound (unchanged for $q_v$). Since
$|q_v-\tau_v^2|=O(L^{-2})$, testing the optimisers at the two
coefficients in each other's objectives replaces the minimal
unit cost by $F(\tau_v)+\tau_v^2-q_v+o(L^{-2})$. Both choices
have mean $Q$ per length tending to one by the homogeneous noise
lemma. Summing and unfreezing the coefficients proves (1):
Hölder variation times any polynomial in $L$ is negligible
on these tiles and $F$ is Lipschitz.

## Secants in the tilt

Take $p$ any supergradient at $\tau_*=P^{-1/2}$.
The [curvature lemma](response-curvature.md) gives a single
exceptional set $E$ with $\int_E L^{-1/2}dL<\infty$. Outside it,
all slopes between $\tau_0=\lambda^{-1/2}$ and $\tau_v$ are
$p+o((1+|s|)/\sqrt L)$, for each fixed bounded tilt.
For $0<|v|\le1$ the integrand in (1) without $f^\alpha/r$ has
difference quotient from zero
$$
 k(\lambda/L)^{2/3}
 \left[F(\tau_0)/3-\tau_0 p/2-1/\lambda\right]
 +O(|v|/L)+o((1+|s|)/L).                                         \tag{2}
$$
Indeed $\lambda/t_v=\lambda^{2/3}(L+vk)^{1/3}$, and
$\tau_v=\tau_0(1+vk/L)^{-1/2}$. Use Taylor's formula for these
powers and the exact secant for $F$. The $-1/\lambda$ term
comes from differentiating the correction $\tau_v^2-q_v$.
The remainder of (1) divided by a fixed nonzero $v$ is still
$o(1/L)$.

Replace $\tau_0,\lambda$ inside the brackets by $\tau_*,P$
at cost $O(|s|L^{-3/2})$ by Lipschitz continuity. The new bracket
tends to $1/2$. The change in the prefactor from $s=0$ therefore
contributes $ks/(3L)+o(|s|/L)$ after multiplication by the bracket.
Integrating (2) gives the negative of the two supremum secants
in the short pressure transfer as
$$
 c_n+bs/L+O(|v|/L)+o((1+|s|)/L),
$$
where $c_n$ is independent of sign and offset, and $b=T/3$.
The constant in the big-O bound is uniform for small fixed tilts.

## Returning to the selected loss

Use the two bounding secants in the short pressure transfer at
$v=\pm a$, first at the desired offset and then at zero. For
bounded offsets send $a\downarrow0$ after taking limits. With
$R_n$ denoting scaled risk, the short risk formula gives
$$
 L[R_n(P+s)-R_n(P)]=bs+A(e^{-s/2}-1)+o(1).
$$
For $s\to+\infty$, $s=o(L)$, the long increment is asymptotic
to $bs/L$ and the short loss is nonnegative. For $s\to-\infty$,
$2\log L+s\to\infty$, the long increment is $O((1+|s|)/L)+
o(e^{-s/2}/L)$ by the transfer with fixed $a$. The positive
short loss is asymptotic to $A e^{-s/2}/L$ and dominates it.
Thus first-order localisation forces all $o(1/L)$ near minimisers
into bounded offsets, and the strictly minimal limiting offset
gives the claim by the [argmin proof](critical-optimum.md).

For $w=K n^{-\beta}$ with $1/3<\beta<1$ this argument covers
sample sizes of logarithmic density one after using the thickened
exceptional set in the curvature lemma. The exceptional-set step
is the only place here that excludes sequences. Removing it
requires further regularity specific to the Brownian pressure
or another way to control the secants. The subsequent
[fine-noise draft](response-tubes.md) proposes this regularity
through a bound on the response of the normalised bin count.

## One-sided conclusion for every sequence

There is also a conclusion **without any exceptional set**, under
the same paper inputs. Put $s_*=2\log(A/(2b))$. Every sequence
of $o(1/L)$ near minimisers satisfies
$$
 \boxed{\liminf(\lambda-P)\ge s_*,\qquad
        (\lambda-P)/\sqrt L\to0.}                                \tag{3}
$$
In particular the logarithmic coefficient cannot fall below $11/3$.

To prove this, retain in (2) the actual secant slope
$p_{s,v}$ between $\tau_0$ and $\tau_v$ at each point of the
slope pieces. With that substitution (2) follows directly by
Taylor expansion, with no curvature assumption. Compare a lower
price $P+s$ with $P+s_*$ along $s\le s_*-\delta$, $\delta>0$.
For a lower bound on the risk difference use $v=a$ at the lower
price and $v=-a$ at the higher price, with $a>0$ fixed sufficiently
small depending on $\delta$ and $\sup k$. Then
$$
 (L+ak)(P+s)<(L-ak)(P+s_*)
$$
uniformly, so the entire first secant interval lies to the right
of the second. Concavity gives $p_{s,a}\le p_{s_*,-a}$. Since
the coefficient of $p$ is negative, we may replace both by the
latter for a lower bound. Changes in the coefficient times this
bounded slope cost $O((1+|s|)L^{-3/2})$. Thus
$$
 L[H_n(P+s)-H_n(P+s_*)]\ge
 b(s-s_*)-O(a)-o(1+|s|+e^{-s/2}).
$$
For $s\to-\infty$ the short term dominates. For bounded $s$
take subsequences, let $a\downarrow0$ and use strict minimality
of $G$ at $s_*$. Both cases exclude near minimisers.

Finally $p_{s,v}=o(1)$ uniformly for $s=o(L)$ by the homogeneous
noise lemma: all active slopes tend to zero, so the right
derivative at zero vanishes and concavity bounds every secant.
Thus for positive diverging $s$ the scaled risk difference from
$P$ multiplied by $L$ is bounded below by
$bs+o(s)-O(1)-o(\sqrt L)$, using nonnegativity for the new short
risk. This excludes $s\gtrsim\sqrt L$ and proves (3).
