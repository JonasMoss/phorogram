# The Gaussian count and the Borel constant at finite resolution

**Numerical audit and an exact conditional expectation.** The Gaussian
lattice values around 0.94 and the Borel product around 0.72 compare
different resolutions and use an extrapolation of the free count.
The normalizations agree. Measuring zero local time along the actual
Gaussian fit reveals two opposing trends hidden by the stable count.
This explains part of the numerical gap. The proposed limiting identity
remains open.

## Units

In [lattice.cpp](../sim/finegrid/lattice.cpp) put $u=\theta^{1/3}$ and
realize the standard normals as Brownian increments divided by $\sqrt u$.
An edge of $k$ cells has natural duration $d=ku$ and costs exactly
$d^3/12+(\Delta W)^2/d$. With $w=u^{2/5}$ and $N$ cells, the scaled
count is
$$
C_u=\frac{m\sqrt w}{Nu}=\frac{m/N}{u^{4/5}}.
$$
The duration in the microscopic problem is $d/w$. The displacement
unit is $w^2$, and $w^2\sqrt w/u=1$ gives the intensity coefficient
for marks near a fixed level in a window of length $w$.

In [renewal.cpp](../sim/transition/renewal.cpp) write $H=z^{-2/5}$.
In units $k/H$ and $\sqrt H$ times the lifted displacement, the edge
cost multiplied by $H^2$ has the same two terms. Stirling gives
$\Pr(K>x)\sim\sqrt{2/\pi x}$. Hence
$\sqrt H(1-\mathbb E e^{-sK/H})\to\sqrt{2s}$ by integration of
the tail. This is precisely the inverse Brownian local time exponent
for occupation density with divisor $2a$ on $[-a,a]$. Thus one
unit of local time corresponds to $\sqrt H$ returns. The multiplier
for the fraction selected really is $\sqrt H=z^{-1/5}$. There is no
extra one-sided local time factor. This calculation gives no exchange
of the microscopic and long interval limits.

## Measuring contact supply on the same Gaussian paths

Let $v$ interpolate $W$ linearly at the selected knots, $X=W-v$.
Condition on every grid value of $W$. The optimizer and $v$ are then
fixed. Inside each mesh cell the conditional residual is a Brownian
bridge with known ends, even though the knots were selected. For
$x,y$ the two residual ends divided by $\sqrt u$, the expected local
time at zero on this cell is exactly
$$
\sqrt u\,\frac{\int_0^1 p_t(x)p_{1-t}(y)\,dt}{p_1(y-x)}
=\sqrt u\sqrt{\pi/2}\,e^{(x-y)^2/2}
\operatorname{erfc}((|x|+|y|)/\sqrt2).
$$
Here $p_t$ is the standard Brownian kernel. The first formula follows
by integrating the conditional density. For the second, the convolution
at time $T$ is $\int_{|x|+|y|}^{\infty}p_T(r)\,dr$, since both have
Laplace transform $e^{-(|x|+|y|)\sqrt{2s}}/(2s)$ in $T$.

Sum this conditional expectation over the central 80% and divide by
that natural duration to obtain $L_u$. Count left ends in the same
region for $C_u$. The last column is the ratio of means, with paired
delta-method standard error. Each row uses 16 independent paths of
natural duration 250. Parentheses give one Monte Carlo standard error.

| $1/u$ | $C_u$ | $L_u$ | $\bar C_u/\bar L_u$ |
|---:|---:|---:|---:|
| 64 | .933 (.009) | .773 (.013) | 1.207 (.012) |
| 128 | .947 (.011) | .747 (.011) | 1.268 (.008) |
| 256 | .944 (.008) | .704 (.009) | 1.342 (.007) |
| 512 | .937 (.013) | .674 (.013) | 1.389 (.010) |
| 1024 | .933 (.009) | .650 (.010) | 1.436 (.012) |
| 2048 | .920 (.014) | .627 (.012) | 1.469 (.010) |
| 4096 | .915 (.009) | .611 (.010) | 1.497 (.012) |

For example take $r=1.3842$, the simulation below, and $k=0.52$,
the extrapolation in [local model](local-model.md). At $1/u=1024$
the gap decomposes as
$$
\bar C_u-kr=r(\bar L_u-k)+(\bar C_u-r\bar L_u)
\simeq 0.180+0.034.
$$
At 4096 the same terms are 0.127 and 0.069. The second term grows
over these rows. A finite mesh estimate of contact supply accounts
arithmetically for much of the mismatch, but multiplying by a fixed
renewal rate misses this growth. $L_u$ concerns a grid fit, whereas
[mean constant](mean-constant.md) identifies $\kappa$ using a limiting
free fit. No convergence rate or equality of these objects is assumed.
In particular the finite mesh ratio passing through 1.39 gives little
evidence for a limiting value.

## Where the bins are

A second run separates scaled counts by microscopic duration $D=d/w$
(Gaussian) or $D=k/H$ (Borel). Gaussian rows use 12 paths each of
duration 150, with overlapping seeds with the preceding experiment.
The Borel row uses $z=2^{-20}$, $H=256$, 32 batches of 32 complete
cycles, including the terminal forcing gaps. It reports selected edges
per 16 returns. The final row uses the hypothesized free multiplier.

| Model | $D\le 2$ | $D>2$ | Total |
|---|---:|---:|---:|
| Gaussian 64 | .550 (.013) | .407 (.006) | .956 |
| Gaussian 256 | .477 (.017) | .460 (.005) | .937 |
| Gaussian 1024 | .450 (.012) | .475 (.006) | .925 |
| Gaussian 2048 | .456 (.012) | .477 (.007) | .933 |
| Borel | .708 | .676 | 1.384 |
| Borel times .52 | .368 | .352 | .720 |

The short and long groups move in opposite directions as the mesh
is refined from 64 to 1024. Both still contribute to the gap at
2048. The cutoff two is descriptive. It does not isolate macroscopic
bins. In particular a stable total at these meshes is insufficient
grounds for extrapolating the constant.

## Reproduction and limitations

Run in [sim/constaudit](../sim/constaudit/). The stored raw.csv
contains the first seven columns of the first run. The same program
now also prints the length histogram. Row ordering depends on threads.

```sh
g++ -O3 -march=native -ffast-math -fopenmp bridge.cpp -o /tmp/bridge
OMP_NUM_THREADS=4 /tmp/bridge | cut -d, -f1-7 > raw.csv
OMP_NUM_THREADS=2 /tmp/bridge 12 150 6 11 > hist.csv
g++ -O3 lengths.cpp -o /tmp/lengths
/tmp/lengths > renew.csv
python3 summary.py
python3 lengths.py
```

The Gaussian DP caps durations at six. The longest selected bin in
the first experiment was four. Raising the cap to ten for the first
1024 path and to 100 for the first 64 histogram path reproduced the
printed counts and local times. These checks do not certify the cap
for every sample. The bridge kernel uses the large-argument expansion
for $|x|+|y|\ge15$ and neglects $xy>30$. The Borel run follows the
least-count convention and tolerance of the original solver. Its
rate agrees with the earlier 1.386. Sampling errors omit numerical,
boundary, extrapolation and finite-resolution effects. The simulations
do not settle whether the two asymptotic constants coincide.
