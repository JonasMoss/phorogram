# Expected risk for every fixed density power

## Theorem

Use the [fast-width selection assumptions](PENALISED-SELECTION-LEAN.md)
including Model at the fitting power $\alpha\ge0$, Dense, Margin and
FittedRows. Assume the evaluated scalar loss is almost everywhere strongly
measurable under the iid row law for all sufficiently large $n$. The
evaluation power $\gamma$ is fixed independently of $\alpha$.

Write
$$
\Lambda_n=2\log(n^{-1/3}/w_n),\qquad d_n=(n/\Lambda_n)^{1/3},
\qquad
C_\gamma(f)=\frac{1}{2\sqrt[3]{6}}\int_0^1
 f^\gamma\left(\frac{(f')^2}{f}\right)^{1/3}.
$$
For the truth-first [normalized divergence](entries/width-and-price.md)
$D_\gamma$, the following two limits hold in each case marked yes.
$$
\mathbb E\left|d_n^2D_\gamma(f,q_n)-C_\gamma(f)\right|\to0,
\qquad
d_n^2\,\mathbb E D_\gamma(f,q_n)\to C_\gamma(f).
$$

| Estimate $q_n$ | $\gamma>0$ | $\gamma=0$ |
|---|---|---|
| Raw empirical histogram | Yes | [Infinite expected forward KL](PENALISED-FAST-KL-LEAN.md) |
| $(1-1/n)\widehat f_n+1/n$ | Yes | [Yes](PENALISED-SMOOTH-KL-LEAN.md) |
| $(1-\varepsilon_n)\widehat f_n+\varepsilon_n$ with $0\le\varepsilon_n\le1$ and $d_n^2\varepsilon_n\to0$ | Yes | No general assertion |

The last row gives a sufficient condition. It includes zero smoothing,
so it cannot guarantee finite forward KL. All results are pointwise in
the powers and model. The proof gives no uniformity as $\gamma\downarrow0$
or for powers growing with $n$.

The library uses $D_1=\mathrm{ISE}$ and $D_0=2\,\mathrm{KL}$.
For the usual Basu normalization multiply $C_\gamma(f)$ by
$(1+\gamma)/2$. In particular the constant for ordinary forward KL
under $1/n$ smoothing is $C_0(f)/2$.

## Why the tails work for large powers

For $\gamma>0$, the pointwise residual at truth $x>0$ and estimate
$y\ge0$ is
$$
\frac{2}{\gamma(1+\gamma)}
\left[x^{1+\gamma}+\gamma y^{1+\gamma}-(1+\gamma)xy^\gamma\right].
$$
It stays finite at $y=0$. Choose an integer $k>\gamma$.
Eventually $nw_n\ge1$, so all raw and mixed heights are at most $n$.
The bounded true density is also at most $n$ eventually. The formula
then gives an all-sample loss bound $J_\gamma n^{k+1}$.

[FastPenalty.lean](lean/Penalised/FastPenalty.lean) proves that for any
fixed $k$ one can bound the relative count error simultaneously on all
eligible bins by $C_k\sqrt{\log n/(nw_n)}$ outside an event of outer
probability at most $B_k/n^{k+2}$. Thus this event contributes at most
$B_k J_\gamma d_n^2/n\to0$ to scaled risk. The width hypotheses are unchanged.

On the good event the density and both fitted heights lie in a common
compact subinterval of $(0,\infty)$. Bounded curvature controls raw loss
by a constant times squared error. Moving the fitted height toward one
changes the loss by at most a constant times $\varepsilon_n$. These facts
give the probability limit by [cross-power transfer](PENALISED-FAST-TRANSFER-LEAN.md).
The [squared-error proof](PENALISED-EXPECTATION-LEAN.md) already gives
an integrable remainder. Model.integrable_envelope absorbs its original
exceptional event into this remainder using the linear bound on squared
error. This leaves only the new, smaller exceptional event to control
using the polynomial loss bound.

## Lean entry points

All names are in OracleCount.Penalised.Extreme.Fast.

| File | Results |
|---|---|
| [FastPowerBounds](lean/Penalised/FastPowerBounds.lean) | power_formula, power_crude, power_quadratic, power_move |
| [FastPowerLoss](lean/Penalised/FastPowerLoss.lean) | power_loss_crude, power_loss_good |
| [FastPowerMean](lean/Penalised/FastPowerMean.lean) | Model.power_mean_abs for LightMix, Model.expected_power for raw heights, Model.uniform_mean_abs and Model.expected_uniform_power for $1/n$ smoothing |

Run the checks from the repository root.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedPowerMeanCheck.lean
~~~
