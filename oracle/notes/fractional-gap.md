# A shorter secant for the homogeneous gap

See [the paired sweep](gap-sweep.md) for the subsequent 60-triangle experiment.

Research draft. The finite comparisons below suggest a stronger test in the
hard cells of [the homogeneous reduction](homogeneous-gap.md). The pilot
estimates expectations at one point. Strictness on the full domain is open.

## Keep some of the noise

Use the notation of §2 of the reduction, with floor one, $t=\delta^{3/2}$,
$s=\lambda/t$ and $F=N/t-tB-2X-sm$. For $0<q\le1$ set

$$
G_q=F-q(N/t+tB)=(1-q)N/t-(1+q)tB-2X-sm.
$$

On any finite horizon, the loss divided by $t$ of an $F$-maximiser is at
least $(\max F-\max G_q)/q$. This follows by testing that maximiser in
$G_q$. Since $q\mapsto\max G_q$ is convex, this exact bound increases
weakly as $q$ decreases towards zero. Finite approximation errors also
get divided by $q$, so the best numerical test may use an intermediate
tilt. The old bound is $q=1$.

## How to keep the cell-minimum upper comparison

Take $h=1/64$, $l=jh\ge1$ and $k=(1-q)/t>0$. After uniform phase
rounding, first keep the original Brownian endpoint values $u,v$.
Jensen gives the correct upper direction for the new term
$k(u-v)^2/l$, since rounded lengths are unbiased and stay positive.
The cubic correction is $(1+q)th^2/12$ per unit length. The trapezoid
part works as before.

The endpoint-dependent term is $H(u,v)=k(u-v)^2/l-l(u+v)$. Write
$m_i,m_{i+j}$ for the cell minima. If $u\ge v$, decreasing $v$ to
$m_{i+j}$ can only increase $H$. Decreasing $u$ to $m_i$ may cost
something. Put $d=u-m_i$ and $R=u-m_{i+j}$. The decrease is

$$
\frac{k}{l}\left[2d\left(R-\frac{l^2}{2k}\right)-d^2\right]
\le \frac{k}{l}\left(R-\frac{l^2}{2k}\right)_+^2 .
$$

The reverse order is symmetric. Thus one may use the same two minima
on every edge plus an error bounded by the right side with $R$ replaced
by the largest absolute difference between values in the two cells.
This works even for cuts selected after observing the path.

For one orientation the largest difference has the law of the sum of
two independent half normals of scale $\sqrt h$ and an independent
normal of variance $l-h$. Split at the inner ends of the cells and
apply reflection to the two outer pieces. Taking the four sign choices
and the two orientations gives $P(R>z)\le8\bar\Phi(z/\sqrt{l+h})$.
The independent mesh phase allows this unconditional bound even though
the edges chosen are random, by summing over **all** possible lattice
edges. There are asymptotically $1/h$ starts per unit length per offset.

With $x_l=l^2/(2k\sqrt{l+h})$, the expected correction per unit length
is therefore bounded by

$$
D\le\frac{16k}{h}\sum_{j\ge 1/h}
 \frac{l+h}{l}\frac{\varphi(x_l)}{x_l^3}
\le\frac{16k(1+h)}h\frac{\varphi(x_1)}
 {x_1^3(1-\exp(-3h x_1^2/2))}.
$$

Here $E(Z-x)_+^2\le 2\varphi(x)/x^3$ for a standard normal, by
integrating $u^2\varphi(x+u)$ over $u>0$. Also $x_l^2\ge l^3 x_1^2$
and $l^3\ge1+3(l-1)$. For $q=1$ take $D=0$.

For $(1+q)t\ge2$ the old long-edge truncation still applies.
Splitting increases the lattice squared-noise sum by Cauchy–Schwarz
and the cubic saving is at least the old one at slope one. Keep the
same sliding-window weights, adding $k(m_{i+j}-m_i)^2/l$ and replacing
$t/6$ by $(1+q)t/12$ in the cubic coefficient. In the notation of §3
the lower test on the original risk scale becomes

$$
\frac{t^{1/3}}q
\left(E[A+z-U_q]-(1+q)th^2/12-D-10^{-7}\right).
$$

For the triangle argument keep a common $q$ throughout each triangle.
The true upper optimum is convex in $(t,s)$ because the coefficient
of $1/t$ is nonnegative. Use the unnormalised difference and compare
to $q r_* t^{-1/3}$, so the original tangent correction is unchanged.
Use $q=1$ for the relaxed floor case.

## Paired diagnostic

Run `OMP_NUM_THREADS=4 python3 tilt-pilot.py` in `oracle/sim/homogeneous`.
The script reuses the C++ comparator on 256 fresh paths of length 128
at $(t,\lambda)=(1.99,0.24)$. The printed values include cubic rounding
and precede both tail corrections. The last two columns compare with
the old tilt on the same paths.

| Tilt | Estimate | SE | Paired gain | Paired SE |
|---:|---:|---:|---:|---:|
| 1 | 0.85206 | 0.00417 | 0 | 0 |
| 0.85 | 0.86064 | 0.00434 | 0.00858 | 0.00030 |
| 0.80 | 0.86366 | 0.00441 | 0.01160 | 0.00042 |
| 0.75 | 0.86682 | 0.00449 | 0.01476 | 0.00055 |

At $q=0.8$ the displayed geometric bound gives $t^{1/3}D/q$ about
$6.4\times10^{-6}$. The truncation allowance adds less than
$2\times10^{-7}$. These deterministic allowances do not bound Monte Carlo
error. The estimates are pointwise and omit the triangle interpolation
cost. The next test is a paired cover at $q=0.8$ in the hard triangles,
keeping the original test available elsewhere. A proof still needs
rigorous expectation bounds or a different analytic argument.
