# Fit at one power, evaluate at another

Under the [fast-width selection assumptions](PENALISED-SELECTION-LEAN.md),
fix any fitting power $\alpha\ge0$ and any evaluation power $\gamma\ge0$.
Only the fitting power needs the model hypotheses. Put
$$
d=(n/L)^{1/3},\quad L=2\log(n^{-1/3}/w_n),\qquad
T_\gamma=6^{-1/3}\int_0^1 f^\gamma (g^2/f)^{1/3}.
$$
For the same empirical near-maximizer $D$ as in the selection theorem,
[FastTransfer.lean](lean/Penalised/FastTransfer.lean) proves the following
limits in outer probability.

| Lean theorem in OracleCount.Penalised.Extreme.Fast | Limit |
|---|---|
| Model.cross_power | $d^2D_\gamma(f,\widehat f_D)\to T_\gamma/2$ |
| Model.cross_l2 | $d^2\|\widehat f_D-f\|_2^2\to T_1/2$ |
| Model.bin_count | $\#D/d\to T_0$ |
| Model.transfer_prob | $B_\gamma\to T_\gamma/2$, $Q_\gamma\to T_\gamma$, $N_\gamma\to0$ |

Here $B_\gamma=d^2D_\gamma(f,\bar f_D)$,
$Q_\gamma=d^{-1}\sum_I\bar f_I^\gamma$, and $N_\gamma$ is the
weighted fluctuation in the selection theorem with power $\gamma$.
The divergence uses the truth first. At zero, the real-valued Lean
formula agrees with twice forward KL on the positive-height event.
The probability of an empty bin tends to zero. The [expected squared error theorem](PENALISED-EXPECTATION-LEAN.md)
adds mean absolute convergence at evaluation power one under measurable loss.

## Why the fitting power drops out

The deterministic theorem Model.transfer needs only free partitions,
$d\to\infty$, and $B_\alpha+Q_\alpha\to3T_\alpha/2$ under the model.
It works along any filter. The key is that the tangent inequality
survives signed linear combinations of the two costs.

Take $R=u+vf^\gamma/f^\alpha>0$ on $[0,1]$. For any quantity $H$ write
$H_*=uH_\alpha+vH_\gamma$. The combined generator has curvature
$2R f^{\alpha-1}$ at the density value. On a cell the minimum of $R$
therefore bounds the combined Jensen gap from below by that minimum
times the fitting gap. The average density is attained on the cell,
so the same comparison holds for its weight.

[FastTilt.lean](lean/Penalised/FastTilt.lean) refines the fitting cuts
by a fixed mesh on which $r R(x)\le R(y)$ for $r<1$ near one.
This gives a certificate for $r^3 R f^\alpha(g^2/f)^{1/3}$.
The mesh is fixed before sending $d$ to infinity, so its cut cost
vanishes. Letting $r$ approach one gives, for every $x>0$,
$$
\liminf (2B_*+2x^3 Q_*)\ge3x^2 T_*.
$$
Model.tilt_limit expresses this with eventual strict lower bounds.

Apply it at $x=1$ with $(u,v)=(0,1)$ and $(u,v)=(K,-1)$,
choosing $K>\max f^{\gamma-\alpha}$.
Their sum is $K$ times the fitting cost. Since that sum reaches its
lower bound, each term does too. SupportsLimit.pin takes secants
from either side of one to force $Q_\gamma\to T_\gamma$, leaving
$B_\gamma\to T_\gamma/2$. Finally $N_\gamma\le K N_\alpha$,
and the relative-count estimate transfers the result to realised loss.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedFastTransferCheck.lean`.
