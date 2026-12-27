# Excess noise across a neighbourhood of (1.58, 0.24)

[The 60-triangle risk test](tessellation.md) addresses the entire low-penalty focus region in one statistical comparison.

We extend the [single-point comparison](knot-test.md) to two entire
parameter triangles. The statement concerns the unrestricted
[unit-slope Brownian fitting problem](homogeneous-gap.md). On $[0,L]$
observe $Y(x)=x^2/2+W(x)$ and maximise
$\sum_I (\Delta Y_I)^2/l_I-\lambda m$ over all partitions of minimum
width $\delta$. Here $m$ is the number of bins and $l_I$ their lengths.
For the winning partition set
$$
 N=\sum_I(\Delta W_I)^2/l_I,\qquad B_0=\sum_I l_I^3/12,\qquad
 K_*(\delta,\lambda)=\liminf_{L\to\infty} E(N-m)/L.
$$
A fresh, independent sample refitting heights on the same cuts has
conditional mean noise $m$. Thus $K_*$ measures the cost of reusing
noise when both count and positions are selected. The expected risk
per original length has liminf at least $r_*+K_*$ because
$B_0+m\ge Lr_*$ pathwise, with $r_*=3/(2\sqrt[3]6)$.

## Region and simultaneous statistical conclusion

Use transformed coordinates
$$
 t=\delta^{3/2},\quad s=\lambda/t,\quad
 \mathcal D=[1.94,2.03]\times[0.09,0.15].
$$
In the original coordinates this means
$1.94^{2/3}\le\delta\le2.03^{2/3}$ and
$0.09\delta^{3/2}\le\lambda\le0.15\delta^{3/2}$.
In particular it covers every pair in
$[1.556,1.603]\times[0.183,0.291]$.

**Result.** Under the stated independent-bit and numerical assumptions,
the 1,536-block experiment gives the following simultaneous 99% lower
confidence bounds for every parameter in this region.
$$
 \boxed{K_*\ge0.01208,\qquad
 \liminf_{L\to\infty} E(B_0+N)/L\ge0.83756.}
$$
The [four scores per block](../sim/homogeneous/knot-triangle.txt)
come from a fresh run with no replacements. The products in the
table test zero excess. Each must exceed 100 for the stated level.

| Corner | $t$ | $s$ | Mean raw score | Final product |
|:--|--:|--:|--:|--:|
| A | 1.94 | 0.09 | 0.022158 | 556997.19 |
| B | 2.03 | 0.09 | 0.013858 | 3525.27 |
| C | 2.03 | 0.15 | 0.010220 | 381.29 |
| D | 1.94 | 0.15 | 0.018458 | 58401.07 |

Inversion gives a raw lower bound of 0.00217931 rounded down.
Corner C limits the certificate. This need not identify the minimum
of the actual risk.

![Two triangles and the four products](../sim/homogeneous/knot-triangle.png)

The dashed rectangle lies within the shaded domain. The diagonal is
straight in $(t,s)$ coordinates. On the right, the test uses the
smallest **final** product. The probabilities refer to repeated
validation experiments under the bit and arithmetic assumptions below.
This leaves a deterministic sign proof open. The statement bounds
the infimum of the pointwise liminfs. It does not interchange
optimisation over tuning parameters with the large-horizon limit.

## Why the four corners control the continuum

**Comparison.** Use floor-one coordinates and the
[two-state bound](knot-tilt.md) with $q=0.225$, $z=0.3$,
$T=512$, $h=1/64$ and maximum upper edge length 14.
Write $B=\sum l^3/12$ in floor units and
$X=\sum_I\int_I (x-\mathrm{mid}_I)\,dW$ using integration by parts.
The unperturbed and tilted scores are
$$
 F=N/t-tB-2X-sm,\qquad
 G=((1-q)N+qm)/t-tB-2X-sm .
$$
The selected fit maximises $F$. Testing it in $G$ bounds
$q(N-m)/t$ below by $\max F-\max G$.
As in [the point test](knot-test.md), let $A$ be the exact block
maximum of $F$ per length, replacing the common twice-area integral
by its trapezoid of equal expectation. Let $U$ be the sliding upper
program for $G$ with shift $z$ and coupled cell extrema. Put
$$
 H(x)=A(x)+z-U(x)-th^2/12-10^{-7},\qquad x=(t,s).
$$
Concatenating feasible lower blocks and covering the upper fit by
sliding windows gives, at every fixed $x$,
$$
 K_*(\delta,\lambda)\ge t^{1/3}E H(x)/q .
$$
The shift and tilt are constant throughout the region. The price
$s-q/t$ in the upper program may be negative. The unit floor prevents
edge collapse, and the long-edge estimate only needs $s-q/t\le2$.
The factor on each sliding edge is $T/(T-l+h)$, independent of $x$.

**One feasible fit per draw.** Label the corners in cyclic order
$X_A=(1.94,.09), X_B=(2.03,.09), X_C=(2.03,.15), X_D=(1.94,.15)$.
Split along $X_AX_C$. On a given draw choose a feasible partition
$P$ at the centre tuning $(1.58,0.24)$ in original coordinates. Hold
its floor-unit locations fixed. With $t_c=1.58^{3/2}$ replace $1/t$
in its score by $(2t_c-t)/t_c^2$. The remainder is
$(t-t_c)^2/(tt_c^2)\ge0$. The resulting score per length $a_P(x)$
is affine and below $A(x)$ on **both** triangles. This construction
needs feasibility alone and avoids estimating the derivative of a
random maximum.

For every path and state choice in the upper program the coefficient
of $1/t$ is nonnegative. Taking a maximum preserves convexity, so
$U(x)\le\sum w_i U(x_i)$ for barycentric weights $w_i$ on either
triangle. Let $v_i$ be the reported raw value at corner $i$ and
$e=0.0005$. The numerical requirement is
$$
 v_i-e\le a_P(x_i)+z-U(x_i)-t_i h^2/12-10^{-7}.
$$
Consequently **on the same draw**
$$
 H(x)\ \ge\ \sum_i w_i(v_i-e).
$$
Separate lower maximisers at the vertices would not justify this step.
With the common affine lower bound one can in fact use any convex
combination of the four corners.

## Test theorem

By the [signed endpoint and path count argument](knot-triangle-tail.md),
$E(-c-H(x))_+\le b$ at every fixed $x\in\mathcal D$, with
$c=2.5$ and $b=10^{-5}$. This bound is for the full comparison
variable $H$, which can be greater than the computed lower bound.
It is enough to control the positive part used below.

For $a\ge0$, take independent blocks and form
$$
 P_i(a)=\prod_{r=1}^n \frac{c+v_{ri}-e}{c+b+a}.
$$
Decline rejection on any sampler failure or nonpositive numerator.
If $\inf_{x\in\mathcal D} EH(x)\le a$, then
$$
 \Pr\{\min_i P_i(a)\ge 1/\alpha\}\le\alpha
$$
with the failure rule understood. Indeed the expected comparison is
continuous by compactness and dominated convergence. The unit floor
bounds the number of cuts, and a constant times one plus the squared
Brownian supremum and the squared maximum of the finite surrogate
ordinates dominates both programs on this fixed block. Fix a minimiser
$x$ under the null, including a triangle and weights for it, before
sampling. On each successful draw, the weighted geometric mean of
the four positive factors is at most their weighted arithmetic mean,
hence at most
$$
 (c+H(x))_+/(c+b+a).
$$
The latter has expectation at most one under the null. Across
independent draws its product dominates $\prod_i P_i(a)^{w_i}$ on
success, and this dominates the smallest product. Markov's inequality
proves the claim. No independence between corners and no union bound
over the two triangles is needed. This is one test of a single
region fixed before the fresh draws. Choosing a successful subregion
after the run would require its own justification.

Inverting these nested tests at $\alpha=0.01$ gives a lower bound for
$\inf EH$ and, when positive, a simultaneous noise bound after multiplying
by $1.24719/0.225$ since $1.24719^3<1.94$. The risk comparison follows
on that same event.

## Arithmetic, assumptions and reproduction

The [validation plan](../sim/homogeneous/knot-triangle-plan.txt) fixes
the region, scoring rule, test and sample size. The
[implementation](../sim/homogeneous/knot-triangle.cpp) uses the
[point sampler](../sim/homogeneous/knot-draw.h). It reads the operating
system pseudorandom stream via `/dev/urandom`. The guarantee models
the bits as independent and uniform. The archived data contain scores,
not the random inputs. There is a hand audit of binary64 rounding, with
no machine-checked enclosure of the executable.

Specifically, use the [point-test arithmetic budget](knot-test.md)
with round-to-nearest binary64, gradual underflow, correctly rounded
basic operations and square root, and disabled contraction. For tiny
polynomial terms add an absolute $2^{-1074}$ per underflowing operation.
Even allowing 1000 such errors and a factor $2^{120}$ to convert to
relative error where needed leaves the sampler tolerances unchanged.
The two-state coefficient is now bounded by
$1.029(1-q)/1.94<0.412$. The tangent coefficient is below $0.516$.
The time guard guarantees feasibility of every traced edge. The
predecessor search need not be exact since the selected path is
rescored. Traceback edges have length at most $4+h$.

With the point-test errors for the states, levels, areas and lengths,
a conservative bound on absolute upper edge error is
$$
 0.412(513)(5\cdot10^{-7})+1.029(14)(5\cdot10^{-7})
 +1.029(6\cdot10^{-5})+10^{-6}<0.00018.
$$
For the rescored lower edge the corresponding bound is
$$
 0.516(513)(4\cdot10^{-8})+4.02(4\cdot10^{-8})
 +35000(3\cdot10^{-12})+10^{-6}<0.000013.
$$
Here the length derivative is bounded by
$0.516(256.01)^2+2.03(4.02)^2/4+256.01<35000$.
The arithmetic allowance of $10^{-6}$ per edge includes evaluation
of the tangent coefficient, with the same magnitude and operation
bounds as in the point test. Taking maxima preserves the absolute
error bound, and the number of edges divided by $T$ is at most one.
The common lower area contributes at most $3\cdot10^{-5}/512$.
There is ample room within $e$ for the final scalar arithmetic and
12-place decimal reporting.

From [the experiment directory](../sim/homogeneous/), run

```sh
python3 knot-triangle-check.py knot-triangle.txt
python3 knot-triangle-crosscheck.py
python3 knot-triangle-plot.py
```

The first command uses standard-library rationals to verify constants,
the path envelope at all 833 lengths, the integrated tail budget
and the inner rectangle. It compares products using integers scaled
by $10^{12}$ and inverts on a grid of step $10^{-12}$. The displayed
products use floating point for readability. This checks the numerical
inequalities and stored scores, leaving the probabilistic argument
and sampler analysis to the proofs above. The second command compares
the vectorised code with a separate long-double scalar upper recurrence
on two deterministic regression blocks. All eight outputs matched at
the recorded precision. The third recreates the figure with NumPy and
Matplotlib. For an independent repetition use
`bash knot-triangle.sh > fresh.txt`, then run the first command on
`fresh.txt`. Do not retry failed runs as if they had never occurred.

An [alternative transfer argument](knot-transfer.md) obtains a much
smaller neighbourhood using just the original point test. Its
confidence statement is separate and is not used to select or combine
the four validation products.
