# Uniform error budget for the risk triangles

Use $h=1/64$, $K=10$, $T=128$, $z=0.45$, $q=0.65$,
$1.6\le t\le 2.5$, $0\le s\le0.625$. The
[direct risk comparison](fractional-gap.md) uses
$G_q=(1-q)N/t-(1+q)tB-2X-sm$.
Write $\tau=(1+q)t\ge2.64$. All allowances below are in raw score
per unit floor length, before division by $q$.

## Off-grid cuts and long edges

Use the phase argument and [two-state construction](knot-tilt.md).
The reciprocal term is convex in length, the end-ordinate quadratic
is convex, and phase rounding preserves the floor. The cubic allowance
is **$\tau h^2/12$**. Use the true cell extrema for the long-edge
argument and the coupled extrema only in the final finite blocks.

Split a length $l>K$ at its lattice midpoint into $a+b=l$ with
$|a-b|\le h$, keeping its exterior ordinates and using the middle
cell minimum. The squared noise gain is nonnegative. The cubic gain
is $\tau abl/4$. The [exponential midpoint bound](homogeneous-gap.md)
therefore gives the following bound on the expected positive loss,
valid simultaneously for either state at each end:
$$
 8\exp\{s/4-(\tau-1)abl/16+h(a^2+b^2)/16\}
 \le8\exp\{0.625/4-l^3/40\}.
$$
Indeed
$1.64(1-640^{-2})/64-(1+640^{-2})/(640\cdot32)>1/40$.
Every possible lattice edge is split at most once. Summing over
starts and lengths per unit length gives at most
$$
 \frac8h\frac{\exp(0.625/4-10^3/40)}
 {1-\exp(-300h/40)} < 7.6\cdot10^{-8} <10^{-7}.
$$
The strict estimate also follows by bounding the numerator exponential
by the reciprocal of the order-60 positive Taylor sum at $25-0.625/4$
and the denominator by $u-u^2/2+u^3/6-u^4/24$ at $u=300h/40$.

## Triangle entries

For a feasible lower traceback $P_i$ at vertex $x_i=(t_i,s_i)$ let
$A_i$ be its block score per length using the common grid trapezoid,
and $g_i=(-N_i/t_i^2-B_i,-m_i)/T$. At $x_j$ its tangent value
$A_i+g_i\cdot(x_j-x_i)$ uses noise coefficient $(2t_i-t_j)/t_i^2$
in $[0,0.625]$. Set
$$
 d_i=A_i+z-U_i-\tau_i h^2/12-10^{-7}-q r_* t_i^{-1/3},
 \qquad
 M_{ij}=\tfrac12[d_i+d_j-(g_i-g_j)\cdot(x_i-x_j)] .
$$
The lower envelope argument only needs feasible traced paths:
the exact block maximum dominates every tangent at the parameter
of interest, hence their barycentric average there. Apply the
upper chord bound to $U$ and to the regular target separately.
This gives $w^\top M w$ as a lower bound. For an exact rational
upper enclosure of the target at a vertex check $c_i^3\ge9q^3/(16t_i)$,
$c_i>0$.

## Binary64 assumptions

Use the [point sampler audit](knot-test.md) and
[triangle arithmetic assumptions](knot-triangle.md), including
independent uniform input bits, round-to-nearest binary64, correctly
rounded square root, gradual underflow, no fast math, the same
level and endpoint checks, and no replacement of failed draws.
The smaller block retains the old bounds on errors of the grid
and low levels ($2\cdot10^{-8}$), either upper state
($2.5\cdot10^{-7}$), each area ($3\cdot10^{-5}$), and a traced
length ($3\cdot10^{-12}$). True lattice edges of length exactly one
are feasible. For off-grid edges retain the $10^{-10}$ feasibility
guard.

The sliding multiplier satisfies $\beta_l<1.085$ and
$\beta_l(1-q)/t<0.238$. Thus each upper edge has error at most
$$
 0.238(513)(5\cdot10^{-7})+1.085(10)(5\cdot10^{-7})
 +1.085(6\cdot10^{-5})+10^{-6}<0.00014 .
$$
For lower lengths at most $10+h$, each rescored tangent edge has
error at most
$$
 0.625(513)(4\cdot10^{-8})+10.02(4\cdot10^{-8})
 +42000(3\cdot10^{-12})+10^{-6}<0.000015 .
$$
The length derivative is bounded by
$0.625(256.01)^2+2.5(10.02)^2/4+256.01<42000$.
The $10^{-6}$ arithmetic allowances cover the operations in the point
audit, including formation of a tangent by scoring and differentiation
on the same traced path. With absolute level guard 128, all edge
terms have absolute sum below $4\cdot10^5$ even before cancellation.
Using up to 100 operations with these bounded terms and at most
four additions involving a previous total below $3\cdot10^8$
fits within this budget. Taking the maximum and dividing by $T$
preserves the uniform edge error bound. Averaging the two directed
tangents also preserves it. Even including the common lower area,
coefficient rounding at exact rational inputs and 12-place decimal
reporting, **$0.0005$** per raw entry suffices. This is a hand audit
under the stated assumptions.
