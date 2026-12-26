# Ratio one down to local resolution 1/6

[AI referee report](../reviews/ratio-intermediate.md)

**Computer-assisted paper argument.** Conditional on
[pilot-second](pilot-second.md) Theorem 2 and its cited inputs.
No Lean formalization.

For irrational $z>1/6$ the primary least count, the reduced maximum
and the linear secondary count have identical free fractions
$$
q(z)=q_{\rm red}(z)=q_{\rm lin}(z).
$$
Consequently, for $f(x)=1+s(x-1/2)$, $0<s<2$, deterministic grids,
and a same-sample pilot obeying (1) of that note,
$$
G/n^2\to d\ge (1+s/2)^3/(6s)
\quad\Longrightarrow\quad m_g^-/m_f^-\to_P1.
$$
Indeed apply the two envelopes to both fits. At finite $d$ the threshold
and rational exceptions are spatially null, and the limiting integral is
positive. The case $d=\infty$ is already covered there. For slope one
the lower threshold is $9/16$. This includes the reflected Gaussian
with [dyadic cross-validation](linear-cv-grid.md). The equality of
leading counts for $G=o(n^2)$ remains open.

## Reduction to matching

By the [previous branch](return-branch.md) we need only $1/6<z<1/3$.
Fix a finite word of elementary gaps and use the free tilt $U$. In
any optimum split edges as long as a skipped return can be inserted
without changing slope. Call this the refined path. Suppose one of
its edges has length $k$, increment $m$, and skips a return at distance
$r$. By refinement, $rm/k$ is nonintegral. By the
[split test](renewal-fifth.md) (3),
$$
r(k-r)/6 < z r(k-r) \le \lceil rm/k\rceil-rm/k\le (k-1)/k .
$$
Thus $k\le5$, since $r(k-r)\ge k-1$. Only $r=1,k-1$ are possible.
Indeed for $k=5$ the other products are six, and for $k=4,r=2$
the fractional distance would be $1/2<4z$. For $k\ge3$ both outer
positions cannot be skipped, because their distances sum to one
and each is at least $z(k-1)$. For $k=3$ use also that the smaller
distance is $1/3<2z$.

So every refined composite joins exactly two gaps $(1,l)$ or $(l,1)$,
$1\le l\le4$. In a free optimum each increment is separately rounded.
Exclude the finitely many rounding ties in a word. Give each possible
pair its gain, the two separate costs less the joined cost. A refined
composite has strictly positive gain. Indeed at zero gain the two costs
must agree identically as affine functions of $(z,U)$, apart from
a finite set of phases at fixed irrational $z$. Equality of the $U$
coefficients gives the same total, and equality of the constants then
forces identical slopes by weighted Cauchy–Schwarz. This contradicts
refinement. Negative gains contradict optimality.

The refined problem is therefore maximum weight matching on a path
with the strictly positive gains. A maximizing matching attains the
global optimum because some refinement attains it and every matching
is feasible. The symmetric difference of two distinct maximizing
matchings has an alternating path component. Its alternating sum of gains
must vanish, since either matching could take the other's component.

## Exact finite check

[Run the certificate](../sim/transition/dimer_check.py) with Python 3.
It checks every chain of consecutive positive gains, starting at rank
zero by translating $U$ modulo one. On the open rectangle
$1/6<z<1/3$, $0<U<1$, store the closure of each nonempty region.
For a length $k$ starting at $i$, write $a=2i+k$. The integer $m$
is determined by
$$
-1<2kU-zka-2m<1,
\qquad C=(m^2/k,ma,-2m).
$$
Here $C$ lists the constant, $z$ and $U$ coefficients of the
[phase cost](grid-phase.md) (1). The extrema of $kU-zka/2+1/2$
occur at vertices, hence their floors bound all candidates. Clip by
the two strict inequalities. To append a gap, enumerate both its
rounding and the pair rounding and clip by strict positivity of
$C_{\rm old}+C_{\rm new}-C_{\rm pair}$. Each clip uses rational line
intersections and rejects a half-plane with no strictly positive vertex.
This preserves the closure invariant by convexity.

| Number of consecutive gains | Nonempty rounding regions across all gap strings |
|---:|---:|
| 1 | 26 |
| 2 | 71 |
| 3 | 18 |
| 4 | 0 |

No surviving chain has identically zero alternating coefficient vector.
Thus for fixed irrational $z$ its alternating sum vanishes at most at
one phase per region. This proves uniqueness of the refined optimum
almost everywhere. Every reduced optimum is recovered from that same
refinement by merging maximal constant-slope runs. This proves the
claimed equalities after averaging over the free cycles. Fixed endpoints
are handled by the existing envelope theorem, without any assertion
of finite fixed-end uniqueness.

A finite formula for $q$ is consequently available even without
simplifying it into branches. At an interior boundary between gaps
retain it exactly if unmatched across that boundary and the two
incident matched or single pieces have different slopes. To decide
these three possible matching edges one needs at most two more
positive edges on either side, by the chain bound. Take four gaps
on each side, independently with the Borel law, replacing gaps
$\ge6$ by a separator (no composite can use them even before
refinement, by $zr(k-r)>1$). Average the indicator over the eight
gaps and a uniform phase at the boundary. This is the fraction per
gap since endpoint errors are bounded. Translating phase past any
separator preserves uniformity.
