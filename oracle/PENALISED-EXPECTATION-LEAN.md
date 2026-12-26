# Sharp expected squared error at fast widths

[FastExpectation.lean](lean/Penalised/FastExpectation.lean) strengthens
the [cross-power probability limit](PENALISED-FAST-TRANSFER-LEAN.md).
All theorem names below are in OracleCount.Penalised.Extreme.Fast.

## Theorem

Fix a fitting power $\alpha\ge0$. Assume the same
[model, width, margin and near-maximizer conditions](PENALISED-SELECTION-LEAN.md)
as for the probability limit. In particular, the density is strictly positive
on $[0,1]$, and the model allows flat pieces under its geometry and layout
hypotheses. Assume also that the selected squared error is almost everywhere
strongly measurable under the iid row law for all sufficiently large $n$
(MeasurableLoss). The partition itself need not be a measurable random variable.

Write
$$
L_n=2\log(n^{-1/3}/w_n),\qquad d_n=(n/L_n)^{1/3},
\qquad C_f=\frac{1}{2\sqrt[3]{6}}\int_0^1 (f|f'|)^{2/3}.
$$
With $Y_n=d_n^2\|\widehat f_n-f\|_2^2$, Model.l2_mean_abs proves
eventual integrability and
$$
\mathbb E|Y_n-C_f|\longrightarrow0.
$$
Model.expected_l2 therefore gives
$$
d_n^2\,\mathbb E\|\widehat f_n-f\|_2^2\longrightarrow C_f.
$$
Lean writes $C_f$ as half the allocation at power one,
using $f(g^2/f)^{1/3}$ with $g=f'$. The fitting power drops out
of this constant. The result is pointwise in the model and power.
For the same unsmoothed fit, [expected forward KL is infinite](PENALISED-FAST-KL-LEAN.md)
for every sufficiently large sample size.

## Controlling rare samples

The proof keeps the integrable remainders that were converted to
failure probabilities in the selection argument.

1. [FastBudget.lean](lean/Penalised/FastBudget.lean) gives nonnegative
   budgets $S,T$ with $\mathbb E(S+T)=O(1/L_n)$. The first covers
   local prefix sums at two resolutions and one global prefix sum.
   The second gives $N_\alpha\le 3Q_\alpha/4+1+T$ simultaneously
   over valid partitions. Here $N_\alpha$ is scaled noise and
   $Q_\alpha$ is scaled weighted count.
2. [FastJunction.lean](lean/Penalised/FastJunction.lean) handles a
   bin crossing breakpoints by multiplying its variation by
   $s=\sqrt{1+S}$. The cut term grows by $s^2$, while the coefficient
   of the bias stays fixed. This lets the proof absorb the bias term
   even when the prefix budget is large.
3. [FastEnvelope.lean](lean/Penalised/FastEnvelope.lean) compares
   the fitted score to a matching partition. Bounded ratios of
   curvatures and weights on the density range transfer the bound
   to squared error. For fixed constants $W,B,C$ there are events
   $A_n$ and nonnegative integrable $R_n$ with
   $$
   Y_n\le W+R_n\quad\text{off }A_n,\qquad
   \mathbb E R_n\le C/L_n,\qquad P^*(A_n)\le B/n^2.
   $$
4. Eventually $nw_n\ge1$, so fitted heights are at most $n$.
   Their integral is one almost surely. Hence the unscaled squared
   error is at most $Jn$ with $J=2\int f^2+2$. A measurable cover
   of the exceptional event contributes at most
   $BJd_n^2/n=BJ/(d_n L_n)\to0$. On the remaining samples the
   probability limit and the integrable remainder give the stated
   mean absolute convergence.

## Verification

Run the following commands from the repository root.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedExpectationCheck.lean
lake env lean oracle/lean/PenalisedFastTransferCheck.lean
~~~
