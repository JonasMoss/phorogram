# Full-sample histograms and the cost of stabilization

This note covers earlier stabilization schedules. For the current bounded
default use the [single weight proof](knot-regularization.md) and see the
[audit](histogram-audit.md) for practical limitations.

The [single-weight extension](knot-regularization.md) relaxes the lower
bound on stabilization to a constant times the pilot resolution divided
by the cube root of sample size.

See [Regularizing knot placement](knot-regularization.md) for a vanishing
schedule and a separate risk proof for data-driven selection of the mixing weight.

This is a written proof for the mathematical version of the **full** and
**shrink** columns of [the simulation](../sim/grid.R). Use exact quantiles
(the implementation approximates the endpoint inverse by bisection).
The earlier [split-sample Lean result](histogram-pilot.md) is separate.

## Theorem

Let the observations be iid with a fixed density $f\in H^2(0,1)$.
Use its $C^1$ representative, $g=f'$, $r=n^{1/3}$, and put
$$
a=(g^2/(6f))^{1/3},\qquad A=\int a,\qquad
J(v)=\int_0^1\left(\frac{g^2}{12v^2}+fv\right).
$$
Set $a=0$ on the zero set and use zero for $0/0$ in the cost.
All unmarked integrals are over the unit interval.

Use the entire sample for both stages, with the uniformity screen off.
Let $K=2\max(2,\operatorname{round}(2n^{1/5}))$. At resolutions
$b=K,K/2$, let $F_j=bN_j/n$ and form
$$
S_j=2b(\sqrt{F_{j+1}+3b/(8n)}-\sqrt{F_j+3b/(8n)}).
$$
Average the two adjacent $S_j^2$ (use the single available one at an
endpoint), subtract $2b^3/n$, take the positive part, divide by six and
take the cube root. Average the two resulting step functions to get $U$.
The [pilot](../sim/balanced.R) uses
$$
V=(1-\eta_n)U+\eta_n\max(1,\int U).
$$
Optionally apply the [boundary rule](../sim/boundary.R) below to obtain $W$.
Take $m=\max(1,\operatorname{round}(r\int W))$ bins and use equal-mass
quantiles of
$$
T=(1-\lambda_n)W+\lambda_n\int W
$$
including endpoints 0 and 1. Fill these bins with all $n$ observations.

Suppose $0\le\lambda_n\le1$, $\lambda_n\to0$, and for some $c>0$,
$c/\log(en)\le\eta_n\le1/2$ eventually, with $\eta_n\to\eta$.
Then, with $v=(1-\eta)a+\eta\max(1,A)$,
$$
\boxed{\quad n^{2/3}\mathbb E\|\hat f-f\|_2^2\to J(v),
\qquad m/r\to\int v\quad\text{in }L^1.\quad}
$$
The actual intensity $Q(x)=1/(r|I|)$ on final bins $I$ converges to
$v$ in expected spatial $L^1$. If $\int v>0$, the normalized bin density
$Q/\int Q$ therefore converges in expected $L^1$ to $v/\int v$.

* The earlier $\eta_n=0.15$ gives the optimal rate for nonconstant $f$.
  Its leading constant generally exceeds the [deterministic oracle](optimal-placement.md).
  For the uniform density the limit is 0.15.
* Keeping the extra $\lambda_n=200/(200+n)$ and taking, for example,
  $\eta_n=\min(0.15,1/\log(en))$ gives the sharp constant
  $J(a)=3\int fa/2$ and risk ratio one for nonconstant $f$.
  This schedule is an existence example with a very late transition.
* For positive $v$ the exact excess is
  $J(v)-J(a)=\int f(v-a)^2(2v+a)/(2v^2)$ by factorization.
  For $f=3x^2$, $a=2^{1/3}$ is constant above one, so the fixed
  stabilization happens to preserve the oracle.

## Proof

Constants below may depend on $f$. We work on events with failure
probability $O(n^{-10})$, increasing concentration constants as needed.
All convergence claims on these events are uniform over their outcomes.

### 1. Consistency of the square-root pilot

First $\sqrt f$ is absolutely continuous. Indeed on each component $D$
of $\{g\ne0\}$ having an endpoint with $g=0$, its variation is at most
$\sqrt{|D|\int_D |f''|}$ by monotonicity and the fundamental theorem.
These bounds sum by Cauchy-Schwarz. A component with no such endpoint
can only be the whole interval. Integrating $|g|/(2\sqrt f)$ on those
components by interior approximation thus gives a finite integral
(with zero on $f=0$). Pass to the limit in the fundamental theorem for
$\sqrt{f+\epsilon}$ by dominated convergence.

Write $F^0_j=\mathbb EF_j$. For neighboring cells the difference of
$\sqrt{F^0_j}$ is bounded by the oscillation of $\sqrt f$ on their union,
since a root mean square lies between the minimum and maximum. Hence
the spatial $L^1$ norms of the population square-root slopes are bounded
by a constant times the variation of $\sqrt f$. They tend pointwise to
$g/\sqrt f$ on $f>0$ and to zero almost everywhere on $f=0$, by the
local variation bound and differentiation of the integral of
$|(\sqrt f)'|$. This argument applies to either neighboring slope.

Binomial Bernstein bounds and a union bound give simultaneously
$$
|F_j-F^0_j|\lesssim\sqrt{F^0_j b\log n/n}+b\log n/n.
$$
Taking square roots (split at $F^0_j=b\log n/n$) gives a uniform slope
perturbation $O(\sqrt{K^3\log n/n})=o(1)$, including the pseudocount.
Thus $U\to a$ in $L^1$ by uniform integrability, since $\int U^{3/2}$
is bounded by the slope bounds. In particular $A<\infty$.

We will also need a bias bound where $U$ is small. For either incident
fine-grid difference, $|S_j|^2\lesssim U^3+K^3/n$ on that cell.
Multiplication by the sum of the two square roots recovers twice
the corresponding ordinary height slope. Those roots are bounded.
The ordinary population slope differs from $g(x)$ by $O(K^{-1/2})$
by the half-Hölder continuity of $g$, and its sampling error is
$O(\sqrt{K^3\log n/n})$. Consequently
$$
g^2\lesssim U^3+K^{-1}. \tag{1}
$$

### 2. Geometry and the endpoint correction

In each outer fine cell of width $h=1/K$ use inward coordinate $u$ in
$[0,1]$. The optional rule fits $F(1-d+2du)$ with $d$ equal to
$6(\bar u-1/2)$ clipped to $[-1,1]$. It replaces the cell intensity
only when there are at least two observations, the slope passes the
code's threshold, and the candidate cell average exceeds the old value.
The candidate is
$$
(4FK^2d^2/6)^{1/3}(1-d+2du)^{-1/3}.
$$
Its minimum is at least two thirds of its average (integrate the
inverse cube root of the line, or bound the line below by the ramp
from zero to its maximum). Its average is $O(K^{2/3})$ on our events
since $F$ is bounded there. Thus the total modified mass is
$O(K^{-1/3})$ plus the old endpoint mass, which tends to zero.
In fact $U=O(K^{1/3})$ there and everywhere on the events, since
$|\sqrt s-\sqrt t|\le\sqrt{|s-t|}$ and neighboring population
heights differ by $O(1/K)$. The endpoint mass is $O(K^{-1/3})$.
The one-bin early return is eventually impossible since $r\eta_n\to\infty$.

Hence $T\to v$ in $L^1$, $m=O(r)$, and $T\gtrsim\eta_n$.
Each final bin has $T$-mass $\alpha/r$ with
$\alpha=r\int T/m=1+O(1/(r\eta_n))$. Thus the mesh is
$O(\log n/r)$ and $Q$ equals the bin average of $T$ divided by $\alpha$.
Averaging is an $L^1$ contraction and approximates any fixed $L^1$
function uniformly over partitions of vanishing mesh (use continuous
approximation). This proves the asserted intensity convergence on the events.

Even off the events $F\le K$, $U=O(K)$, and the integral of $T$ on
any interval of length $w\le1/K$ is $O((Kw)^{2/3})$ by integrating the
endpoint envelope $CK\min(u,1-u)^{-1/3}$ and using $Kw\le(Kw)^{2/3}$
for $Kw\le1$.
Hence every bin has width at least $c_0 K^{-1}r^{-3/2}\asymp n^{-7/10}$
for some $c_0>0$, since the target mass is at least $1/(2r)$.
This gives polynomial bounds on all losses, including on exceptional samples.

### 3. Approximation error

Write $P$ for bin averaging. Call bins touching an interior fine-grid
boundary or either outer fine cell exceptional. There are
$O(K+1+rK^{-1/3})$ such bins by the endpoint mass bound. Their union
has length $O(K^{-1}+K\log n/r)$, so its contribution to
$\int g^2/Q^2$ is $o(1)$ since $Q\gtrsim1/\log n$.
Elsewhere $Q=T/\alpha\gtrsim U+\eta_n$. By (1),
$$
g^2/Q^2\lesssim U+K^{-1}\log^2 n.
$$
The right side is uniformly integrable. Where $v>0$ the quotient
converges in measure to $g^2/v^2$, and on $v=0$ the numerator is zero
almost everywhere. Thus the integrals converge.

On each bin subtract the line with slope $g$ at its left endpoint.
The residual has derivative bounded by $O(\sqrt{\mathrm{mesh}})$.
The cellwise Poincaré bound and the exact squared error of a line
give
$$
\left|r\|f-Pf\|_2-\|g/(\sqrt{12}Q)\|_2\right|
\lesssim \sqrt{\mathrm{mesh}}\,\log n=o(1),
$$
including the cost of replacing the endpoint slope by $g$.

### 4. Sampling error without an independence assumption

Let $p_I=\int_I f$, $N_I$ be the observed count, and
$Z_I=(N_I-np_I)^2/(n|I|)$. For every realized partition orthogonality
gives the **pathwise** identity
$$
r^2\|\hat f-f\|_2^2=r^2\|Pf-f\|_2^2+r^{-1}\sum_I Z_I.
$$
Apply the [uniform sampling-error theorem, Corollary 2](uniform-sampling.md)
to the deterministic family with budget $m_0=\lceil Cr\rceil$, minimum
width $c_0 n^{-7/10}$, and at most $C(K+1+rK^{-1/3})$ equal-width
runs. Indeed each fine cell away from the endpoints contains at most
one run of nonexceptional bins. Count each exceptional bin as a singleton.
The run bound times $\log n$ is $o(r)$. Thus on the good pilot events
the selected partition lies in this family, and simultaneously over it
$$
r^{-1}\sum_I Z_I = r^{-1}\sum_I p_I/|I|+o(1)=\int fQ+o(1)
$$
outside an event of probability $O(n^{-10})$. This argument does not
condition on the selected partition.

Finally $\int fQ\to\int fv$ since $f$ is bounded. Combine the two
terms and pass to expectations using the deterministic minimum width
bound, $\|\hat f\|_2^2\le1/\min_I|I|$, and $m\le1/\min_I|I|$.
The normalized density assertion follows by boundedness of the
$L^1$ distance between probability densities. This completes the proof.
