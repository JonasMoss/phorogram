# Brownian clock freezing and the empirical path approximation

[Local.coupling_limit](lean/Penalised/ClockLimit.lean) proves equation (15)
of [the H¹ notes](entries/width-and-price.md) on deterministic ordered blocks.
It does not assume `BlockApprox`. The [sharp risk transfer](PENALISED-TRANSFER-LEAN.md)
via tilted optima assumes that comparison. The [whole-interval proof](PENALISED-EDGE-LEAN.md) bypasses it.

## Theorem

Let $f$ be an $H^1[0,1]$ density, $n^{1/3}w_n\to c>0$, $a>0$ and
$J\ge1$ a fixed integer. Use any deterministic family of $k_n$ ordered
blocks $[x_i,x_i+Jw_n]\subset[0,1]$ with disjoint interiors and
$F_i=f(x_i)\ge a$, for all sufficiently large $n$. Gaps and touching
endpoints are allowed. There is no lower bound on $f$ outside these blocks.

Write $w=w_n$, and let $N$ count observations, including multiplicities. Set

$$
Y_i(t)=\frac{N([x_i,x_i+wt))-nwF_i t}{\sqrt{nwF_i}},\qquad
\theta_i=\sqrt{nw^3/F_i}\,\frac{1}{Jw}\int_{x_i}^{x_i+Jw} f'(u)\,du .
$$

There is a deterministic sequence $d_n\to0$, eventually positive.
For every sufficiently large $n$ we can couple an iid sample from $f$
with standard Brownian paths $P_i$, independent of one another on
$[0,J]$, so that

$$
\Pr^*\!\left\{
w\sum_{i=1}^{k_n}\sup_{0\le t\le J}
\left|Y_i(t)-P_i(t)-\theta_i t^2/2\right|^2>d_n
\right\}\le d_n .
$$

The star denotes outer probability. The paths are coupled to the sample.
Independence applies across the Brownian windows only. The probability
space can vary with $n$. There is no claimed rate for $d_n$.

## Why the clock has to end at the right point

Let $A$ be the population CDF. The bridge in the
[empirical coupling](lean/Penalised/UniformBridge.lean) uses Brownian
motion $B$ at time $A(x)$. For a single block write $F=f(x)$ and

$$
G=\frac{A(x+wJ)-A(x)}{wJ},\quad
u(t)=\frac{A(x+wt)-A(x)}{wG},\quad
P(t)=\frac{B(A(x)+wGt)-B(A(x))}{\sqrt{wG}} .
$$

The block average $G$ makes $u(J)=J$ exactly. Thus the increments used by
$P$ up to $J$ stay within the actual probability interval of the block.
[ClockLaw](lean/Penalised/ClockLaw.lean) proves the Wiener law and
[ClockIndependent](lean/Penalised/ClockIndependent.lean) proves joint
independence of the restrictions. The proof uses deterministic-time
Brownian increments and induction on the last block.

The original histogram scaling still uses $F$. By
[clockIdentity](lean/Penalised/ClockError.lean), the normalised bridge
increment is exactly

$$
\sqrt{G/F}\,P(u(t))-
\frac{A(x+wt)-A(x)}{\sqrt{wF}} B(1).
$$

For any $d>0$, uniform continuity and $F\ge a$ eventually bound
$|u(t)-t|$, $|\sqrt{G/F}-1|$ and the absolute coefficient of $B(1)$
by $d$ simultaneously. If $M_J(d)$ is the modulus of $P$ on $[0,J]$
at distance $d$, the squared error from $P(t)$ is bounded by

$$
3\{M_J(d)^2+d^2M_J(J)^2+d^2 B(1)^2\}.
$$

The expectation tends to zero by [dominated convergence](lean/Penalised/ClockModulus.lean).
The endpoint and the path can be dependent. This yields
[freeze_clock](lean/Penalised/ClockFreeze.lean) with an integrable bound
on each block, uniform over the choice and number of blocks.

## From one clock to all empirical paths

The [drift estimate](lean/Penalised/ClockDrift.lean) uses $L^2$ approximation
of $f'$ by its block averages. The [combined theorem](lean/Penalised/ClockCoupling.lean)
adds the count, clock and integrated drift errors. Since $wk_n\le1$,
Markov's inequality applied to the weighted sum of clock bounds suffices.
No union bound over individual blocks or smoothness rate for $f'$ is needed.
The proof first constructs simultaneous upper bounds for every time in
every block, then passes to the suprema and selects a vanishing tolerance.

[Boundary insertion](PENALISED-BOUNDARY-LEAN.md) now controls the cost
of imposing block boundaries for the untilted score. [Brownian block sums](PENALISED-SUM-LEAN.md) now converge in mean
square. The [empirical comparison error](PENALISED-ERROR-LEAN.md) vanishes in probability on positive patches.
The [local risk bound](PENALISED-EDGE-LEAN.md) controls regions of small density.

## Verification

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedClockCheck.lean` from the project root.
The [audit](lean/PenalisedClockCheck.lean) prints the definitions, theorem
statements and axioms.
