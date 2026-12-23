# Referee report on half-block counts

Reviewed [the working proof](../notes/block-counts.md) at SHA-256
`58295357ac137edd751db4804a7a8358496aa78626ba8867aa17049c4ac6126f`,
including the clarifications in
`e6f800b048d18c687ef94dd002385d3774d0adbe73c4e98165fa52a839070788`,
against [histograms.tex](../note/histograms.tex) at
`12e2748c2d94e0c6be83b4bc95383e9616a0e1d145660557a7e863ab586113ff`.

**Verdict. Accept the claim.** I find no required mathematical repair.
For i.i.d. observations from each fixed density in $H^1[0,1]$, expected
integrated squared error after recounting, multiplied by $n^{2/3}$,
tends to $C\int_0^1(f|f'|)^{2/3}$. This includes zero for the uniform
density. It implies neither uniform convergence on a ball nor a result
on selected bin counts.

The revision resolves the scope points I singled out. The split is
independent, the size bound on the list is deterministic, and all
candidates use training frequencies on coarsenings of the common grid.
Arbitrary fitted heights would invalidate the recount identity. The
paper's whole-line theorem would not apply by zero extension in general.
Its local proof works intrinsically on the interval, including nonzero
endpoint traces.

## Construction and fixed-width comparison

Put $h=m^{-1/3}$. Snapping changes each width by at most $2/G$. For
fixed $T$, $w/h=T+O_T(h)+O(1/\log m)$ uniformly. The minimum unsnapped
spacing in grid units grows like $\log m$, so blocks are eventually
nondegenerate throughout the list. Midpoints are grid edges. Finite
paths, scores and fixed tie conventions give measurable choices.

On each edge the cross term integrates to
$-2p_I[a_B+s_B(\operatorname{mid}(I)-z)]$. The intercept contribution
sums to a constant on the block and the squared line norm is fixed.
This works for random slopes and empty bins. With $H^o$ a training
oracle with the same mandatory knots, $\|H_T-g\|_2\le\|H^o-g\|_2$
pathwise, even with the unknown true block mean as intercept.
No independence between the line and optimized path is needed.

With $r=1_R-1_L$, $\int_B r(x)(x-z)\,dx=w^2/4$. The map
$u\mapsto 4\langle r,u\rangle(x-z)/w^2$ has norm
$4\sqrt{w}\sqrt{w^3/12}/w^2=4/\sqrt{12}$ and kills constants.
The full mean map $Q$ is bounded and reproduces lines. Only its
constant part is an orthogonal projection onto constants. Subtract
$\bar f_B+d_B(x-z)$ before applying $I-Q$ and Poincaré. The squared
error is bounded by a constant times
$(\max w)^2\|f'-\overline{f'}_{\rm blocks}\|_2^2=o_T(h^2)$ by continuous
approximation and contraction. No modulus for the derivative enters.

The slope variance times $w^3/12$ is exactly
$4[P(B)-(P(R)-P(L))^2]/(3mw)$. Sum using $\sum P(B)=1$ and
$\min w/h\to T$. Centering kills the bias cross term. Twice the
resulting root mean square error, after multiplication by $m^{1/3}$,
has limsup at most $4/\sqrt{3T}$. The two triangle inequalities
account for the factor two.

## Oracle dependency on the interval

1. **Localization.** Loss in each realized bin splits into within-bin
   squared deviation and squared centered mass divided by length.
   Cutting at block boundaries decreases the summed deviations. Omitting
   exterior increment charges in each block leaves only intact bin
   charges, even when one bin crosses many blocks. This gives the free
   lower bound. Pinned minima concatenate exactly on the grid.
   For this estimator even free minima on the same grid suffice.
   Unrestricted free minima also work, with interior knots approximated
   from the left to preserve membership. Block independence is unnecessary.

2. **Local process.** At common Lebesgue points of $f'$ and $|f'|^2$,
   set $\rho=w/(hT)$ and let $u$ be the block left endpoint.
   The derivative of $[f(u+h\rho t)-f(u)]/h$ tends in $L^2[0,T]$
   to $f'(x)$, since the block contains $x$ and $\rho\to1$. The value
   at zero is fixed. With $b=f(x)$ and $p=P(B)$, $p/h\to Tb$.
   For $b>0$ the centered rescaled mass process has limiting bridge
   $\sqrt{Tb}\,\mathbb B(t/T)$ plus an independent
   $\sqrt{Tb}\,Zt/T$, with $Z$ standard normal. Conditioning on the
   binomial count justifies independence since the conditional bridge
   law converges along every diverging count. The covariance is
   $b\min(s,t)$. At $b=0$ the sign maximal estimate is
   $O(\sqrt{p/h})=o(1)$. No positive lower bound on $f$ enters.

3. **Optimization.** Multiplying physical loss by $m$ gives the paper's
   piece formula with increment process $m^{2/3}(P_m-P)$ on prefixes.
   The rescaled mesh $1/(Gh\rho)$ vanishes. Uniform convergence under
   coupling allows snapping each fixed finite test partition pathwise.
   Conversely merge adjacent spans totaling at most $\delta$. Weighted
   Cauchy–Schwarz controls charged increments, and a merge touching a
   free end stays free. Every changed final span has length at most
   $\delta$, so total bias increase is bounded by $\rho\delta^2$
   times the rescaled derivative energy, bounded for fixed $x$.
   Disjoint adjacent pairs bound the count after merging. Collapsed
   spans drop out by nonnegativity and surviving charges converge or
   become free. Sending $\delta$ to zero handles arbitrarily short bins.
   The one-piece bound has bounded second moment at each such $x$ by
   the binomial fourth moment and $p=O(h)$.

4. **Integration.** The factor converting summed expected rescaled optima
   to scaled risk is $h$. Integrating each optimum divided by $w/h$
   supplies this factor exactly. A one-piece envelope for the integrands
   is $C_T(\|f\|_\infty+\overline{|f'|^2}_{\rm blocks})$.
   The averages converge in $L^1$, giving uniform integrability even
   for unbounded derivatives. Thus the pinned limit is $J_T$ and the
   free limit uses $D_{a,b}(T)/T$ with $a=|f'(x)|$.

5. **Brownian constant.** Concatenation and cutting give pinned
   subadditivity and free superadditivity. The paper's repair works
   for random gaps. A gap of length $l$ removes at least
   $(l-2)_+^3/12$ in old cubic cost, including when no knot survives.
   Replacements start at integer distances from the respective end
   and have lengths at most two. The expected sum of $(U_j-j)_+$ is
   uniformly bounded by Gaussian maximal tails, without conditioning
   on gap length. The remaining quadratic term minus cubic saving has
   finite supremum. Hence the expected pinned and free optima differ
   by a bounded amount and have the same limiting cost $C$ per unit
   length. Scaling time by $(b/a^2)^{1/3}$ gives $(ab)^{2/3}C$ for
   positive coefficients. One span when $a=0$ or arbitrary refinement
   when $b=0$ gives limit zero. Unit spans and a remainder dominate
   both integrands by $2(a^2/12+b)$ for $T\ge1$.

## Selection and reuse

Conditional on training, each nonzero error's normalized validation
fluctuation has second moment at most $\|f\|_\infty/v$. Zero error
implies equality almost surely on the independent validation sample.
Bounding the squared maximum by the sum gives an $L^2$ bound
$O_f(n^{-5/12}\sqrt{\log n})=o(n^{-1/3})$ on $Z$. Factoring the
difference of squared errors yields $D_*\le D_j+2Z$, with the all-zero
case immediate. Each fixed dyadic $T$ is eventually present. Minkowski
and $m/n\to1$ give $\sqrt{J_T}+4/\sqrt{3T}$ as an upper bound on the
limsup of $n^{1/3}(\mathbb E D_*^2)^{1/2}$. Only now does $T$ increase.
There is no implicit estimate for growing block widths.

The winner depends on validation. Treating its bins as fixed in a
validation variance formula would be unjustified. Instead let $E$
be elementary validation histogram noise. For every selected partition
$V-\Pi f=\Pi E$ pathwise, and
$\mathbb E\|E\|_2^2=(G/v)(1-\sum_i P_i^2)$ for elementary probabilities
$P_i$. The other projection error is bounded by $D_*$ by best
approximation. The exact recount mixture adds at most
$\sqrt{vG}/n=O(n^{-5/12}\sqrt{\log n})$ in root mean square.
The free lower comparison uses all $n$ observations and may use its own
deterministic block boundaries. This closes the two bounds.

## Experiment

I checked the displayed ratios and paired differences against the
stored CSV and inspected the C++ and Python formulas. Signs, scaling,
rounding and the distinction between selected boundaries and selected
bins agree. I did not rerun the Monte Carlo experiment. The warped
family is covered solely as an extra training-based list. Its weight
consistency and any convergence rate remain outside the claim.
