# Global quantile histograms on a growing interval

**Units matter for the historical implementation.** See the [audit](histogram-audit.md)
and [continuous location and scale extension](affine-unbounded.md) before
using the automatic settings on raw data.

[R implementation](../sim/fancy_unbounded.R) and [numerical checks](../sim/fancy_check.R).
This proof uses the [bounded pilot estimates](full-sample.md), the
[single-weight argument](knot-regularization.md) and the quantitative
[uniform sampling bound](uniform-sampling.md). Statements refer to exact
arithmetic. The code rejects tail indices beyond safe numeric precision.

## Rule and theorem

Let $D=\mathbb R$ or $[0,\infty)$, and let $f\in H^2(D)$ be a fixed
density. Start in fixed coordinates. Put $r=n^{1/3}$,
$R=\max(1,\lceil\log(n+1)/4\rceil)$ and take $E=[-R,R)$ or $[0,R)$
respectively. Write $L=|E|$. Use the bounded two-resolution pilot on
$E$ with $K=2\max(2,\mathrm{round}(2n^{1/5}))$ fine cells **per unit**.
Specifically, for $b=K,K/2$ use $F_j=bN_j/n$ and
$$
S_j=2b(\sqrt{F_{j+1}+3b/(8n)}-\sqrt{F_j+3b/(8n)}).
$$
On each cell average the incident squared slopes, subtract $2b^3/n$,
take positive part, divide by six, then take cube root. Average these
two step functions to form $U$. Set
$$
V=(1-\eta)U+\eta\max(1,L^{-1}\int_E U),\qquad \eta=n^{-1/6}.
$$
Use the [existing edge rule](../sim/boundary.R) only at a physical
endpoint (zero on the half-line), giving $T$. With
$m=\max(1,\mathrm{round}(r\int_E T))$, use $m$ equal-$T$-mass cells
across $E$. Outside $E$ extend from the cut points by regular cells of
width $1/r$. Every height uses all observations and denominator $n$
times cell width, including the exterior. There is no tail truncation
or conditioning on being in $E$.

**Theorem.** The resulting histogram satisfies
$$
r^2\|\widehat f-f\|_2^2\ \xrightarrow{L^1}\
C(f)=\frac{3}{2\,6^{1/3}}\int_D |ff'|^{2/3}.
$$
Thus the MISE ratio to the [deterministic oracle](unbounded-support.md)
tends to one. The same conclusion holds after changing coordinates
to $(x-c)/s$ and mapping back, for fixed $s>0$ and fixed $c$ (zero on
the half-line), or with the automatic choices specified below.

## Proof

### Exterior cells

The scaled expected contribution is bounded by
$$
\pi^{-2}\int_{D\setminus E}|f'|^2+\int_{D\setminus E} f=o(1)
$$
by cell Poincaré and the multinomial variance bound for these fixed
cells. Dependence on the interior counts is irrelevant by additivity.

### Pilot bounds on the growing interval

Write $g=f'$, $a=(g^2/(6f))^{1/3}$ where $f>0$, zero otherwise.
Both $f$ and $g$ are bounded, and $g$ is half-Hölder. Use the simultaneous
Bernstein events of the bounded proof over $O(KL)$ cells, allowing
any fixed polynomial failure exponent. All estimates below are uniform
on those events. In particular empirical heights differ from population
heights by $O(\sqrt{K\log n/n})$, and square-root slope noise is
$O(\sqrt{K^3\log n/n})$. Locally $U\to a$ in spatial $L^1$ by the
bounded argument (apply on a slightly enlarged compact interval).
Also $\int_E U=O(L)$. To see the uniform constant, on each interval
of length at most three the variation of $\sqrt f$ is bounded uniformly:
sum $\sqrt{|J|\int_J|f''|}$ over monotone components with a stationary
endpoint and bound any remaining component by $\sqrt{\|f\|_\infty}$.
The square-root slope argument then bounds $\int U^{3/2}$ per unit.

The bounded edge estimates apply without change. On good events the
corrected cell has mass $O(K^{-1/3})$, $T\gtrsim U+\eta$ and
$\|T-U\|_{L^1(E)}=O(\eta L+K^{-1/3})=o(1)$. Write $P$ for interior
cell averaging, $Q=1/(r w)$ for actual intensity on a cell of width
$w$. Then $Q=PT/\alpha$ where $\alpha=r\int_E T/m=1+O(1/(r\eta L))$.
Thus $m=O(rL)$, $w_*\lesssim r^{-1/2}$ for maximum width,
$Q\gtrsim PU+\eta$, and $Q,PU\to a$ locally in $L^1$ by contraction
and the vanishing mesh. Even off the events the edge envelope in the
bounded proof gives minimum width $\gtrsim K^{-1}r^{-3/2}$ since
$U=O(K)$ and the edge mass in a subinterval of length $w\le 1/K$
is $O((Kw)^{2/3})$. Thus all losses have polynomial bounds.

### Weighted tightness in place of finite total knot mass

We claim $fU\to fa$ in $L^1(D)$, extending by zero outside $E$.
For each resolution and direction let $D_b^0$ be the incident population
height slope, and $Z_b^0$ the average of the two population heights.
Use the available direction twice at endpoints. The square-root identity
and $|f-Z_b^0|\lesssim 1/K$ imply
$$
fU\lesssim \sum_{b,\pm}|D_b^0 Z_b^0|^{2/3}
             +K^{-1}U+f(K^3\log n/n)^{1/3}.
$$
Indeed multiply each population square-root slope to power $2/3$
by its own $Z_b^0$ first, using $(\sqrt u+\sqrt v)^2\ge u+v$.
Equivalently one may use the cellwise maximum of the incident
population powers, which is bounded by a constant times $U$ plus
the noise term. Now $D_b^0\to g$ in $L^2$ by triangular averaging,
and $Z_b^0\to f$ in $L^1$ by translation continuity, including the
vanishing exterior tails. The first sum therefore converges in $L^1$
by Hölder. The other terms vanish in integral. This proves the claim
by local convergence and tightness. Moreover
$\|fPU-P(fU)\|_1\lesssim w_* L=o(1)$ by Lipschitz continuity.
Consequently $fPU,fQ\to fa$ in $L^1$, with no assumption on $\int_D a$.

### Scaled approximation error

For a fine incident empirical height slope $D_K$, the root identity
gives $|D_K|^2\lesssim (f+C/K)(U^3+K^3/n)$ since both heights with
pseudocount are at most $f(x)+C/K$ on the surrounding cells.
Triangular averaging and the simultaneous Bernstein bound therefore give
$$
|g|\lesssim (f+C/K)^{1/2}U^{3/2}+e,\qquad
\int_E e^2=O_f(K^{-2}+LK^3\log n/n).
$$
Let $B$ be the oscillation of $g$ on each final cell. For $x,y$ in
one cell, $|g(x)|\le |g(y)|+B(x)$ and $f(y)\le f(x)+Cw_*$.
Raise to power $2/3$, average over $y$, cube and use Jensen to obtain
$$
g^2/Q^2\lesssim (f+C/K+Cw_*)PU+
\eta^{-2}P(e^2)+B^2/Q^2.
$$
The first term tends in $L^1$ to $fa$ and the second has vanishing
integral since $L=O(\log n)$. For the third,
$$
\int_E B^2/Q^2\le\int_E r^2 w(x)^4 |g'(x)|^2\,dx=o(1).
$$
Indeed the multiplier is bounded, and wherever $g\ne0$ in the interior,
the pilot is bounded below on a neighborhood eventually by uniform
consistency of the slopes there. Thus $w(x)=O_x(1/r)$. On the zero set
of $g$, $g'=0$ almost everywhere. Apply dominated convergence.
This proves tightness and uniform integrability of the quotient, whose
local limit in measure is $g^2/a^2$ with $0/0=0$. The cellwise line
approximation of the bounded proof has scaled norm error $O(\|B/Q\|_2)$.
Hence scaled squared bias tends to $\int_D g^2/(12a^2)$.

### Full-sample sampling error

Use the quantitative [sampling lemma](uniform-sampling.md), equation
(1), on the interior cells alone. Its proof works on a subinterval of
length $L$ as written: the Poisson process is on the entire domain,
only interior increments are used, and conditioning is on the global
total. The concentration constants use the density bound, not length.
The net has $O(L/\Delta)$ possible endpoint sites, still polynomial.
For clarity, with $\Delta=n^{-4/5}$, minimum width $c n^{-7/10}$
and budget $M=O(rL)$, the relative rounding error is $O(n^{-1/10})$.
There are $O(KL+1+rK^{-1/3})$ equal-width runs by the constant
intensity within fine cells and the true endpoint mass estimate.
The log net size plus $\log n$ is therefore
$H=O((KL+1+rK^{-1/3})\log n)$ by the run counting argument. Thus
$$
\sqrt{MH}+H+(M+H)n^{-1/20}=o(r).
$$
The scaled sampling term differs from $\int_E fQ$ by $o(1)$ on
simultaneous good events. Polynomial loss bounds handle their complements.
Orthogonality, the bias limit and the exterior estimate yield the
claimed $L^1$ convergence.

### Units and origin

For a fixed transformation, both scaled loss and the oracle constant
in transformed coordinates are multiplied by $s$ relative to original
coordinates. The code uses $s$ obtained by rounding $4\,\mathrm{IQR}$
to a dyadic scale after clipping to $[1/n,n]$ (fallback one for zero
IQR). On the line use $c=s\,\mathrm{round}(\mathrm{median}/s)$ with
the argument of rounding clipped to $[-n,n]$. By the quantile argument
in the [regular proof](regular-unbounded.md), except with exponentially
small probability these choices belong to a fixed finite set. For this
set the maximum absolute scaled loss deviation is bounded by the sum
of the deviations for fixed choices, tending to zero in expectation.
Since $1/s\le2n$, polynomial bounds still handle the exceptional event.
No independence of the selected coordinate system is needed.
