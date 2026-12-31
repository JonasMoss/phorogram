# What can greedy splitting miss inside a bin?

**Status.** Paper proofs, [AI-refereed](../reviews/greedy-starts-referee.md), except for the uniformity in section 4. No human has read this. For finite samples, the main claims of sections 1 to 3 are also proved in Lean:

* the factor two, [`gain_le_two_mul`](../lean/Greedy/StuckLinear.lean), and that it is sharp, [`two_is_sharp`](../lean/Greedy/StuckFactor.lean),
* the stopping rule for monotone targets, [`stuck_of_monotone`](../lean/Greedy/StuckTheorem.lean), and for any menu of cuts, [`stuck_general`](../lean/Greedy/StuckTheorem.lean),
* the example with a peak, [`peak_example`](../lean/Greedy/StuckPeak.lean).

Not in Lean: the statement for Brownian paths, the cases of equality, infinite trees, the certificate, and section 4. This strengthens the [stopping-boundary lemma](greedy-cancellation.md). The experiments below use finite grids. The first three sections are deterministic, including for data-dependent targets and menus of cuts.

## 1. A sharp guarantee for a linear target

On any current bin let $D_*$ be the supremum of loss reduction by a single legal split or no change, and let $G_*$ be the supremum by any finite subdivision using the same legal cuts. Preserve empirical masses. If the fitting target is affine there,
$$
\boxed{D_*\le G_*\le 2D_*.}
$$
The same result holds for every path in the Brownian cost model, with arbitrary candidate positions. In particular if no split improves the loss, neither do two cuts, nor a thousand. This is a statement about arbitrary simultaneous subdivisions. There is no requirement that intermediate steps be profitable.

**Proof.** Use coordinates $0\le t\le l$ on the bin. Let $Q$ be the primitive of the target $g$ minus the chord of the primitive between the endpoints. Let $R$ be the primitive of the empirical measure minus that of $g$, again subtracting its own chord. Write $q=|Q|$. On subdivision $0=t_0<\dots<t_m=l$ put $d_i=t_i-t_{i-1}$, and
$$
E(z)=\sum_{i=1}^m (z_i-z_{i-1})^2/d_i .
$$
Both endpoint values are zero. The gain is exactly
$$
G=E(Q)-E(R).
$$
Indeed the reduction in approximation error is the squared norm of the change in bin averages of $g$, namely $E(Q)$. The increase in error in fitting the empirical masses is $E(R)$ by the same variance decomposition. For the Brownian model take $q(t)=t(l-t)/2$ and $R$ the Brownian bridge residual on this bin. The single-cut gain at $t_i$ is
$$
D_i=\frac{l}{t_i(l-t_i)}(q_i^2-R_i^2).
$$

If $Q$ has one sign and $q_i>0$ at all interior points, define
$$
\mu_i=\frac{q_i-q_{i-1}}{d_i}-\frac{q_{i+1}-q_i}{d_{i+1}}.
$$
Expansion of squares gives the discrete ground state identity
$$
E(R)=\sum_{i=1}^{m-1}\mu_i\frac{R_i^2}{q_i}+
\sum_{i=2}^{m-1}\frac{q_{i-1}q_i}{d_i}
\left(\frac{R_i}{q_i}-\frac{R_{i-1}}{q_{i-1}}\right)^2 .
$$
For instance, on an interior edge subtracting the square on the right from the energy leaves $(q_i-q_{i-1})(R_i^2/q_i-R_{i-1}^2/q_{i-1})/d_i$. The two end edges contribute only diagonal terms. Taking $R=q$ gives $E(Q)=\sum_i\mu_i q_i$.

For slope $b\ne0$, $q(t)=|b|t(l-t)/2$ and $\mu_i=|b|(d_i+d_{i+1})/2$. Thus
$$
\boxed{G=\sum_{i=1}^{m-1}\frac{d_i+d_{i+1}}l D_i
-\sum_{i=2}^{m-1}\frac{q_{i-1}q_i}{d_i}
\left(\frac{R_i}{q_i}-\frac{R_{i-1}}{q_{i-1}}\right)^2.}
$$
The coefficients of the single gains sum to $2-(d_1+d_m)/l\le2$ for $m\ge2$. This proves the claim. For zero slope $G=-E(R)\le0$. The argument also works for consistent one-sided allocations of observations at the cuts.

**Sharpness.** Take $l=1$, $g=\frac12+t$, $q=t(1-t)/2$ and a small $s>0$. Let $R(t)=(1-2s)t/2$ on $[0,s]$, $R=q-s^2/2$ on $[s,1-s]$, and $R(t)=R(1-t)$ on $[1-s,1]$. Then $R$ is continuous and $0\le q-R\le s^2/2$. A single gain is $(q-R)(q+R)/(2q)\le q-R\le s^2/2$. Along finer subdivisions the gain tends to
$$
\int_0^1(q'^2-R'^2)=2\int_0^s\bigl[(\tfrac12-t)^2-(\tfrac12-s)^2\bigr]dt=s^2-\tfrac43s^3 ,
$$
since the energy of linear interpolation tends to the derivative energy. The ratio is at least $2-\frac83s$. This residual is feasible: the data measure has density $g+R'$, which is $1-s+t$ on $[0,s]$, 1 in the middle and $t+s$ on $[1-s,1]$. To get empirical examples first fix $s$ and a sufficiently fine finite witnessing partition, then approximate this measure by equally weighted quantiles. Its empirical CDF converges uniformly. The single gains converge uniformly on compact interior intervals, while near either endpoint the maximum possible gain is at most $t(1-t)/4$. Finally let $s\downarrow0$. One can also approximate each fixed witness by a Brownian bridge with positive probability by full support. Sharpness is a worst-case claim.

**Practical certificate.** If each current bin has an affine target, the most that can be gained by keeping all current cuts is between $\sum_I D_*(I)$ and $2\sum_I D_*(I)$. In particular a small positive numerical tolerance in the splitting test admits a quantitative check. This certificate says nothing about how much one could gain by removing old cuts.

## 2. Every monotone target has an exact stopping rule

If $g$ is monotone on the bin, its primitive is convex or concave, so $Q$ has one sign and $q$ is concave. Either $q$ vanishes identically or it is strictly positive inside. Thus $\mu_i\ge0$. Exactly the same identity now gives
$$
G\le\sum_{i=1}^{m-1}\frac{\mu_i t_i(l-t_i)}{l q_i}\,D_i .
$$
This proves the stopping assertion. The linear bound of two used the specific quadratic shape of $q$. For a nonconstant affine target, equality $G=0$ at a stopped bin requires every individual cut to tie and all the ratios $R_i/q_i$ to be identical.

For intuition, let the empirical cumulative mass depart from the target by $R$ after detrending the parent. A profitable single split requires $|R|<q$ somewhere. If the path stays outside this barrier, joining its values at many cuts cannot use less squared slope energy than the concave barrier. The identity proves this even if the path jumps between sides of the barrier.

For a finite greedy partition $H$ write $L_{+}(H)$ for the infimum over refinements retaining every cut and allocation, and $L_*$ for the unrestricted infimum. Then
$$
L(H)-L_* = [L(H)-L_{+}(H)] + [L_{+}(H)-L_*].
$$
When all leaves are stopped and their targets monotone, the first bracket is zero sample by sample. If a strictly better partition exists it must drop or move at least one old boundary. This does not imply that deleting cuts alone suffices. For an infinite Brownian tree interpreted by finite depths, the finite partition certificate applies at every depth. On a fixed root, the remaining refinement gain is at most twice the gain of the next full generation. This tends to zero since the generation gains are summable. Thus there is no hidden positive refinement gap even in that limit.

## 3. A counterexample with a single peak

Take the continuous piecewise linear density on $[0,1]$ with values
$$
\begin{array}{c|ccccc}
x&0&0.50&0.55&0.60&1\\\hline
g(x)&1&1&4.825&0.55&0.55 .
\end{array}
$$
Its mass to the left of 0.6 is 0.78. Take two observations, one in $(0,0.4)$ and one in $(0.4,0.5)$. This has positive probability under $g$. For $0<t\le 0.5$ the primitive equals $t$ and no empirical fraction equals $t$ (including either allocation at an observation). For $0.5<t<1$ the empirical fraction is 1 and $1-F(t)\ge0.55(1-t)$. Thus $|R(t)|>|Q(t)|$ everywhere inside: every single cut strictly worsens the fit.

Cutting at 0.4 and 0.6 together gives empirical heights $1.25,2.5,0$. The new score $\int H^2-2\int Hg$ is
$$
0.4(1.25)^2+0.2(2.5)^2-2(1.25\cdot0.4+2.5\cdot0.38)=-1.025,
$$
compared with $-1$ before splitting. Two cuts save 0.025 in integrated squared error. This example is in $H^1$ and bounded away from zero. The middle bin captures a peak that a single cut cannot isolate.

## 4. For regular turning points the expected refinement gap is small

Here is one extension for the true target $f$. Assume $f$ is continuous and piecewise monotone with finitely many interior turning points $c$. At each such point suppose
$$
f(c+u)=f(c)+a_\pm |u|^\alpha+o(|u|^\alpha)
$$
on the respective sides, with the same $\alpha>0$ locally and both coefficients nonzero and of the same sign. Different turning points may have different exponents. This includes nondegenerate smooth peaks and valleys ($\alpha=2$) and ordinary corners ($\alpha=1$).

For **any** data-dependent finite partition with no improving single split, under iid sampling from $f$,
$$
E[L(H)-L_{+}(H)]=O_f(1/n).
$$
Here splits are unrestricted. On a uniform grid of spacing $h$ (all grid points allowed), the bound becomes $O_f(n^{-1}+\sum_c h^{2\alpha_c+1})$ for the grid refinement problem.

**Proof.** Only bins containing a turning point in their interior can contribute. Charge each such bin to one contained point. For a bin of length $w$ containing $c$, the maximum possible improvement is at most $\int_I(f-\bar f_I)^2\le C w^{2\alpha+1}$. Also its target chord residual has supremum at least $c_0 w^{\alpha+1}$ with $c_0>0$. To see uniformity for small $w$, rescale to unit length and divide the centered density by $w^\alpha$ after subtracting $f(c)$. The limiting shapes as the relative position of $c$ varies over $[0,1]$ form a compact family of nonconstant two-sided powers. Their primitive chord residuals have strictly positive minimum sup norm by continuity. The same lower bound up to constants holds at grid points if $w\ge C_0h$, by uniform approximation or the bound $\|Q'\|_\infty\le Cw^\alpha$. For lengths bounded below use compactness again: no interval of positive length containing $c$, even as an endpoint, is constant. Smaller grid bins already satisfy the claimed extra bound.

For $b\le w<2b$, absence of an improving split forces an empirical error of at least $c_0 b^{\alpha+1}$ in the chord residual. This is bounded above by twice the supremum of centered empirical masses of subintervals of the **fixed** window $[c-2b,c+2b]\cap[0,1]$. That supremum has fourth moment $O_f(b^2/n^2+b/n^3)$ by symmetrization, ordering observations in the window and the fourth-moment maximal inequality for partial sums of independent signs. For $nb\ge1$ the probability of such a stopped bin is therefore at most $C\min(1,(nb^{2\alpha+1})^{-2})$. For $nb<1$ the trivial bound suffices. At any given turning point there is at most one such bin. Summing $Cb^{2\alpha+1}\min(1,(nb^{2\alpha+1})^{-2})$ over dyadic scales gives $O(1/n)$ by geometric summation on either side of $nb^{2\alpha+1}=1$. Sum over the finitely many points.

This estimate is for a fixed true target. It does not control a random pilot with a growing number of modes, and it gives a negligible *fraction* of the greedy gap only if that gap is large compared with $1/n$.

## 5. How much is recovered by changing earlier decisions?

[Full results](../sim/greedy/blocks.csv) · [Reproduction](../sim/greedy/README.md). We start from plain recursive best splitting and measure
$$
\frac{\operatorname{mean}(L_{\rm greedy}-L_{\rm restricted})}
{\operatorname{mean}(L_{\rm greedy}-L_{\rm grid\ optimum})}.
$$
All three fits on a replicate use the same grid, data and target. The alternatives are separate interventions, so the columns are not additive.

* **Add** retains all greedy boundaries and reoptimizes inside every greedy leaf.
* **Delete** optimally retains a subset of greedy boundaries and adds nothing.
* **Redraw $k$** partitions the sequence of greedy bins into groups of at most $k$ consecutive bins, keeping group endpoints and solving the grid problem from scratch inside each group. The grouping itself is optimized by dynamic programming. $k=1$ is Add. $k=2$ can release many mutually nonadjacent cuts. The method can change the number of bins. This is a diagnostic using exact optimization, not a timing comparison.

### Observations from densities on the unit interval

Each row below uses 150 samples of size 10,000 and the **true density** as target on the same fine grid as [the practical study](greedy-bins.md). Entries are percentages of the gap recovered.

| Density | Add | Delete | Redraw 2 | Redraw 4 | Redraw 8 |
|---|---:|---:|---:|---:|---:|
| Linear | 0 | 11.6 | 23.4 | 58.4 | 86.2 |
| Beta(2,2) | 0.003 | 13.8 | 28.3 | 63.2 | 88.2 |
| V-shaped | 0.606 | 13.8 | 26.8 | 59.3 | 87.0 |
| Cosine wave | 0.014 | 14.5 | 31.3 | 69.2 | 92.4 |

For the V-shaped density the Add estimate has a paired Monte Carlo SE of 0.386 percentage points. The Redraw 8 SEs are between 0.45 and 1.12 percentage points. At $n=1{,}000$ the V-shaped example recovered 4.22% by adding alone (SE 2.60 points). At $n=100{,}000$ Add recovered less than 0.17% in each example. The results are specific to these shapes.

Using the same-sample spline pilot of [practical.py](../sim/greedy/practical.py) at $n=10{,}000$, Add recovered between 0 and 0.34% and Redraw 8 between 84.5 and 90.4% of the gap **against that pilot**. These rows quantify optimization error. They do not measure the error from estimating the target, and there is no guarantee that optimizing the pilot improves true loss on a given sample.

### Brownian model

For Brownian paths of length 32 the same calculation gives the following percentages. The score uses the identity $p=\Delta W+\Delta(t^2/2)$, $g=\Delta(t^2/2)$, so $p(p-2g)/w+\int_I t^2dt=(\Delta W)^2/w+w^3/12$. The paths are coupled across meshes wherever replicates overlap.

| Cells/unit | Paths | Add | Delete | Redraw 2 | Redraw 4 | Redraw 8 |
|---:|---:|---:|---:|---:|---:|---:|
|32|500|0|13.1|26.4|61.6|88.1|
|64|500|0|12.4|22.4|55.3|83.8|
|128|300|0|11.4|18.8|48.5|78.8|
|256|100|0|10.8|17.2|40.9|72.7|

As resolution grows, eight adjacent greedy bins cover less physical length on average. The recovery fractions change with resolution, so an eight-bin fraction cannot be extrapolated to free knots. For the free linear problem **the zero in the Add column is exact**. To improve on a fully split greedy fit, revisit earlier choices. A natural approach to investigate is choosing blocks by spatial length rather than by bin count.
