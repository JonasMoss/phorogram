# Error budget for the full-tilt meshes

This is a paper audit of [global.cpp](../sim/homogeneous/global.cpp),
using the sampler from the [point test](knot-test.md) and the
[triangle error analysis](knot-triangle.md). Assume independent uniform
input bits, binary64 round-to-nearest with gradual underflow, correctly
rounded input conversions, elementary arithmetic and square root, and
the compiler options in [global.sh](../sim/homogeneous/global.sh).
No fast math or contraction is enabled. The checker takes the input
decimals as exact, including the shifts, which need no power-function
accuracy assumption. Abort means no rejection. This audit does not
formally verify the executable.

## Exact programs

For block length 128, $h=1/64$, put $w_i=W(ih)$ and let $v_i$ be
the minimum on cell $i$ (include one extra cell). Let $S_j$ be the
cumulative grid trapezoid for **twice** the path integral. A lower
edge with actual ordinates $u,v$ and length $l$ scores
$$
 (v-u)^2/(tl)-tl^3/12-l(u+v)-s.
$$
Use the grid and true minima inside the block and add $S_{8192}$
once. The interleaved index difference ranges from 128 to 640,
so $l\le5+h$. Edges between grid points respect the floor exactly.
The guard $l>1+10^{-10}$ for all other edges dominates the length
error below. Traceback enforces the guard again and recomputes
$N,B,m$ and the common and endpoint terms. Only feasibility and
the rescored path matter. The assertion against the optimised value
is a consistency check. The reported derivatives come from this same
path. There is no need to separate exact and near ties.

The upper program uses edges of lengths $h,2h,\ldots,14$ in the
relaxed case and $1,1+h,\ldots,14$ otherwise. Its edge scores are
$$
 \beta_l[S_j-S_i-l(v_i+v_j)-tl^3/6-s+zl],\qquad
 \beta_l=128/(128-l+h).
$$
Initial and terminal sites lie in the first and last 14 units.
The program retains every eligible predecessor, using one state
since the noise square has cancelled. Every site has a feasible
start or predecessor. The two programs are divided by 128.
The output gap includes $+z-th^2/6-10^{-7}$ but omits the regular
target, which is handled in the integer checker.

## Length-dependent error control

By the sampler audit the grid levels and minima have error at most
$2\cdot10^{-8}$, stored times at most $10^{-12}$, traced lengths at most
$3\cdot10^{-12}$, and each cumulative area at most $3\cdot10^{-5}$.
The original level guard is 128. The unused high ordinate is still
generated and checked. The short block uses only 8193 independent
cells. The point-test estimates also allow gradual underflow of the
tiny series terms as in the triangle audit.

In the relaxed program there can be **8192** edges. A uniform bound
on absolute cumulative-area error applied twice per edge would
waste accuracy. Instead expand the area recurrence from $i$ to $j$.
Each increment's input error is at most $4h\cdot10^{-8}$.
Its arithmetic error including accumulation is below $2\cdot10^{-11}$
because cumulative magnitudes are at most $2(128)(129)$.
Consequently
$$
 |\mathrm{error}(S_j-S_i)|\le
 l(4\cdot10^{-8}+64\cdot2\cdot10^{-11})+10^{-11}.
$$
This includes the final subtraction. Add another $4l\cdot10^{-8}$
for the endpoint perturbations and multiply by at most 1.123.
The sum of lengths is at most 128.

For either program the binary64 arithmetic on the stored inputs,
including coefficient rounding, costs less than $10^{-6}$ per edge.
Indeed before cancellation the sums of absolute edge terms are below
$4\cdot10^5$ (including the two cumulative areas). There are fewer
than 100 elementary rounding factors per term. The grid lengths and
$h$ are exact. All variable denominators, apart from powers of the
fixed parameters, are bounded below by one, including on the relaxed
upper path which has no division by $l$. A running total on a feasible
path is bounded by $3\cdot10^8$: the lower path has at most 128 terms
and the upper path has at most 8192 terms of magnitude below 12000
using the local area bound $258l$, $l\le14$. Fewer than four
accumulating operations per term at this scale fit inside the
$10^{-6}$ allowance. The lower sentinel cannot be selected when
a reachable predecessor exists. Maxima preserve the uniform path
bound. After division, the upper arithmetic costs at most $64\cdot10^{-6}$.

For the lower path evaluated as a tangent from vertex $i$ at $j$,
the noise coefficient $(2t_i-t_j)/t_i^2$ lies in $[0,1]$ on every
mesh edge. Expand the gradient algebraically into the same terms
as the traced score. Their arithmetic obeys the preceding allowance
(the stored $N,B$ and endpoint sums use the same bounds). The
length derivative is at most $66000$ by $|v-u|\le256.01$,
$l\ge1$, $l\le5+h$, $t_j\le5.65$. Thus the per-edge error is at
most
$$
 513(4\cdot10^{-8})+(5+h)(4\cdot10^{-8})
 +66000(3\cdot10^{-12})+10^{-6}<0.000023.
$$
The common area error adds $3\cdot10^{-5}/128$. These bounds leave
room within the stated $0.0005$ for the final scalar arithmetic,
12-place reporting and symmetrising the two directed tangents.

## Rechecking the stored scores

[global-check.py](../sim/homogeneous/global-check.py) uses an upward
integer enclosure of $0.83t^{-1/3}$ from the rational cube, subtracts
the arithmetic allowance from each matrix entry, rounds down in units
of $10^{-12}$ and compares integer products. Floating ratios are for
display only. [global-regression.py](../sim/homogeneous/global-regression.py)
separately compares the batched implementation to a scalar long-double
recurrence on 21 representative inputs with deterministic test bits.
It shares the sampler and therefore does not independently check the
random law. All scores and derivatives agreed at 12 places.
