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

## From squares to a compact scan

For the start-duration rectangle $[0,M^2]\times[1,M]$ use endpoint
squares of side $q=(\log u)^2/u^2$ and trim the lower-bound squares
by $g(M^2+M,u)=o(q)$. Off the simultaneous exceedance event at most
one trimmed square can win. Even charging the global event once per
square costs $o(u^4\psi(u))$. For each square the core has length
$r=jq$, and the start lies in a grid cell ending at $(i+1)q$.
For the full squares $T=u^2/j$ and the leading weight in units of
$u^4\psi(u)$ is $1/(4j^2)$. For the trimmed squares the coefficient
is multiplied by $(1-g/q)^2\to1$.

The uniformity follows by applying the moving-core theorem to minimising
and maximising cells in the finite array. All retained core lengths
are eventually between $1/2$ and $M+1$. For the duration sum use
$$
 \frac1j-\frac1{j+1}\le\frac1{j^2}\le\frac1{j-1}-\frac1j.
$$
Both telescoping bounds multiplied by the start count tend to
$M^2(1-1/M)$. See [Tiling](../lean/Penalised/FastScanTiling.lean),
[Weights](../lean/Penalised/FastScanWeights.lean) and
[Pitch](../lean/Penalised/FastScanPitch.lean).

Symmetry and the opposite-sign collision bound then double the
one-sided coefficient. In full, for every fixed $M>1$,
$$
 \lim_{u\to\infty}\frac{
 P\{\exists s\in[0,M^2],\ d\in[1,M],\ |W(s+d)-W(s)|>u\sqrt d\}
 }{u^3e^{-u^2/2}}
 =\frac{M^2(1-1/M)}{2\sqrt{2\pi}}.
$$
See [Sign](../lean/Penalised/FastScanSign.lean) and
[Compact](../lean/Penalised/FastScanCompact.lean). This proves the
one-dimensional rectangular case of the compact scan asymptotic used
from [Kabluchko, Proposition 1](https://arxiv.org/pdf/1007.0312#page=7).
The Lean proof uses the same Wiener law as the rest of the project.
Applying the separated-block argument gives `growing_window` with a
constant deterministic offset.

## Compact start intervals and moving thresholds

[ScanLocal.compact_limit](../lean/Penalised/FastScanLocal.lean)
proves [the rare scan formula (2)](critical-rare.md#keeping-the-small-factor-in-the-scan).
Let $L,x\to\infty$, $x=o(L)$ and $q=e^{-L/2}L^{-1/3}$.
For starts $z+t/L$ with $t\in[0,J]$, $J>0$ fixed, $z\ge 0$ allowed
to move, scan durations $u\in[q,L^{-6}]$. A hit means that the squared
increment divided by $u$ exceeds $L+(5/3)\log L+x+g_n(t)$. If $g_n$
converges uniformly on that interval to continuous $g$, the hit
probability divided by $e^{-x/2}$ tends to
$$
 \frac{1}{2\sqrt{2\pi}}\int_0^J e^{-g(t)/2}\,dt.
$$

[FastScanCapped](../lean/Penalised/FastScanCapped.lean) treats constant
offsets with any maximum duration $D$ in units of $q$ satisfying
$D\to\infty$ and $DLq\to0$. The discarded probability after normalisation
is $O(1/D)$. For the other direction an arbitrarily small fixed enlargement
of the start interval eventually allows all durations up to the cap.

[FastScanSteps](../lean/Penalised/FastScanSteps.lean) proves a lower
bound that avoids any independence assumption on adjacent intervals.
Write $E_i(y)$ for a hit on subinterval $i$ with offset $y$, and take
$b\le h_i$ where $h_i$ bounds the actual offset from above there.
A hit at $b$ missed by the actual scan belongs to some
$E_i(b)\setminus E_i(h_i)$. Thus the global hit probability is at least
$$
 P(E(b))-\sum_i[P(E_i(b))-P(E_i(h_i))].
$$
In the normalised limit the constant-$b$ terms cancel by additivity
of length. The upper bound follows by a union bound with lower offsets.
Uniform approximation now gives the integral.

For independent random continuous offsets with an eventual fixed lower
bound and almost sure uniform convergence, `random_limit` proves the
same formula averaged over the offset. The product event is measurable
by openness on path space. A constant lower offset dominates the
normalised probabilities. The conditional law at a Brownian minimum,
the radial bridge coupling and the estimates outside fixed compact
intervals are separate steps.
