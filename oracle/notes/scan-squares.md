# Sharp endpoint squares for the Brownian scan

These estimates use the Wiener law in the Lean project. They address
the compact scan input to [the price argument](critical-optimum.md).
Write $\psi(u)=e^{-u^2/2}/(u\sqrt{2\pi})$.

## What is proved

Fix a common core $[a,a+r]$, with $r>0$, and extend either end by any
amount in $[0,q]$, with $0<q\le a$. Let $E$ mean that some resulting
**positive** standardised Brownian increment exceeds $u>0$. Put
$T=u^2q/r$. The parameters, including the core, can all vary with $n$.
As $u\to\infty$,

* for fixed $T>0$, $P(E)/\psi(u)\to F(T)^2$,
* for $T\to\infty$ and $T/u\to0$, $P(E)/(T^2\psi(u))\to 1/4$.

See [box_limit](../lean/Penalised/FastScanSquareLaw.lean) and
[wiener_growing_box](../lean/Penalised/FastScanGrowing.lean). The growing
case allows endpoint squares wider than the excursion scale $r/u^2$.
All limits here are for a single square, before summing over a compact region.

### The factor for one endpoint

Let $M_c(t)=\max_{0\le x\le t}(W_x+cx)$ and $F(t)=E e^{M_{-1/2}(t)}$.
The exact identity is
$$
 F(t)=1+E M_{1/2}(t).
$$
Indeed, on a deterministic grid ending at $t$, with $M=M_{-1/2}$, form
$$
 \sum_i e^{W_{t_i}-t_i/2}(M(t_i)-M(t_{i-1})).
$$
At every strict increase the path touches the new record within that grid
cell. Uniform continuity therefore makes this sum converge pathwise to
$e^{M(t)}-1$. Reflection gives an integrable dominating variable.
The exponential weight on each summand translates the Brownian path by
$x\mapsto\min(x,t_i)$ on nonnegative times, as follows from the Gaussian
endpoint density and independent bridge. Hence the expectation telescopes
to $E M_{1/2}(t)$ on **every** grid. Comparison with the terminal value
and with $M_0(t)+t/2$ gives
$$
 1+t/2\le F(t)\le 1+t/2+2 e^{1/2}\sqrt t .
$$
Lean proofs are in [Tilt](../lean/Penalised/FastScanTilt.lean),
[Records](../lean/Penalised/FastScanRecords.lean) and
[Pickands](../lean/Penalised/FastScanPickands.lean).

### The curved threshold

The backwards and forwards strips and the core give independent Brownian
motions $X,Y$ and a standard normal $G$. In units $r/u^2$ of length the
event is exactly
$$
 \exists x,y\in[0,T],\quad uG+X_x+Y_y > u\sqrt{u^2+x+y}.
$$
The difference between the tangent $u^2+(x+y)/2$ and the right side
lies in $[0,(T/u)^2]$. Thus the random shift in the normal tail is
sandwiched between $V=M^X_{-1/2}(T)+M^Y_{-1/2}(T)$ and $V+(T/u)^2$.
For a deterministic shift $v$, the ratio of the shifted normal tail
to $\psi(u)$ is
$$
 e^v\int_0^\infty e^{-z}e^{-(z-v)^2/(2u^2)}\,dz .
$$
For the lower bound truncate $z,v$ at $4T$. The discarded weighted
tail in $v$ costs at most $e^{-4T} E e^{2V}\le4$. This proves
$$
 (F(T)^2-4)(1-e^{-4T})e^{-8(T/u)^2}
 \le P(E)/\psi(u)\le F(T)^2e^{(T/u)^2}.
$$
For fixed $T$ use dominated convergence instead of truncation.
See [Sharp](../lean/Penalised/FastScanSharp.lean),
[Square](../lean/Penalised/FastScanSquare.lean),
[SquareLaw](../lean/Penalised/FastScanSquareLaw.lean) and
[Growing](../lean/Penalised/FastScanGrowing.lean).

### Simultaneous exceedances

On $[0,H]$ with fixed $H\ge0$, scan durations at least one.
The chance that there are two exceedances with specified signs is
$o(\psi(u))$ if the signs differ or if the sum of absolute endpoint
displacements is at least
$$
 g(H,u)=320H\log(u)/u^2+4/(4u^2)^2 .
$$
The sign condition requires no separation. For the proof round both
intervals inward on a grid of mesh $1/(4u^2)^2$. Except on a strip
oscillation event, this loses at most $4/u$ in the threshold. The
Gaussian bound on each pair gains $e^{-\delta u^2/4}$ when the signed
covariance is at most $1-\delta$. Taking $\delta=80\log(u)/u^2$
pays for all grid quadruples. See [Pair](../lean/Penalised/FastScanPair.lean),
[Grid](../lean/Penalised/FastScanGrid.lean) and
[Collision](../lean/Penalised/FastScanCollision.lean).

## Remaining assembly

For the start-duration rectangle $[0,M^2]\times[1,M]$ use endpoint
squares of side $q=(\log u)^2/u^2$ and trim the lower-bound squares
by $g(M^2+M,u)=o(q)$. Off the simultaneous exceedance event at most
one trimmed square can win. Even charging the global event once per
square costs $o(u^4\psi(u))$. The sum of the local coefficients needs
a uniform estimate for core lengths in a compact subinterval of
$(0,\infty)$ and an endpoint grid sum tending to
$M^2\int_1^M r^{-2}\,dr$. Including both signs gives the desired
$M^2(1-1/M)/(2\sqrt{2\pi})$ in units $u^3e^{-u^2/2}$.
This assembly and the later statistical transfers remain separate steps.
