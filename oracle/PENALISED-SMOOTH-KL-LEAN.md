# Sharp expected forward KL after uniform smoothing

## Theorem

Keep the [fast-width fit](PENALISED-SELECTION-LEAN.md) at any fixed
power $\alpha\ge0$. For $n\ge2$, leave all selected bins in place and set
$$
\widetilde f_n=(1-1/n)\widehat f_n+1/n
\quad\text{on }[0,1].
$$
For a bin of width $h$ and count $N$, its smoothed probability mass
is $(1-1/n)N/n+h/n$. The extra mass is proportional to width.
The same operation works for every number of selected bins.

Assume Model, Dense, Margin and FittedRows as in the selection theorem,
and eventual almost everywhere measurability of the smoothed forward KL
under the iid row laws. Set
$$
L_n=2\log(n^{-1/3}/w_n),\qquad d_n=(n/L_n)^{1/3}.
$$
Model.expected_smooth_kl proves that the expectation is finite for every
sufficiently large $n$ and
$$
\boxed{\displaystyle
d_n^2\,\mathbb E_f\,\mathrm{KL}(P_f\Vert P_{\widetilde f_n})
\longrightarrow
\frac{1}{4\sqrt[3]{6}}\int_0^1
\left(\frac{f'(t)^2}{f(t)}\right)^{1/3}\,dt .}
$$
This is ordinary KL in nats. The library's power-zero divergence uses
twice KL, so its limit is twice the displayed constant. The result
matches the [unsmoothed probability limit](PENALISED-FAST-TRANSFER-LEAN.md).
The [unsmoothed expectation](PENALISED-FAST-KL-LEAN.md) is infinite for
every sufficiently large sample size.

## Proof

[FastSmooth.lean](lean/Penalised/FastSmooth.lean) works in twice-KL units.
The projection onto the selected partition gives a lower bound for the
smoothed loss. On the relative-count event, every raw height is at least
$a/2$, where $a>0$ bounds the population bin averages from below. The
log inequality and the pointwise bound
$x\log(x/y)-x+y\le(x-y)^2/y$ give
$$
D_0(f,\widetilde f_n)
\le D_0(f,\widehat f_n)+6/n
\le (4/a)\|\widehat f_n-f\|_2^2+6/n.
$$
The scaled additive error is $6/(d_n L_n)\to0$. For any valid fit with
$nw_n\ge1$ the smoothed heights lie in $[1/n,n]$, so even on bad
samples the twice-KL loss is bounded by $2n(1+\int f^2)$.

[FastSmoothMean.lean](lean/Penalised/FastSmoothMean.lean) first squeezes
the scaled loss between the projection bias and the raw loss plus a
vanishing term. It then uses the [squared-error envelope](PENALISED-EXPECTATION-LEAN.md)
and the bound above to prove mean absolute convergence. The exceptional
event has probability $O(n^{-2})$, hence contributes at most
$O(d_n^2/n)$ to scaled risk.

[FastSmoothKL.lean](lean/Penalised/FastSmoothKL.lean) verifies normalization
and identifies the binwise formula with Mathlib's extended-valued
InformationTheory.klDiv via the Radon–Nikodym derivative. The final theorem
separately proves eventual finiteness of the extended expectation.

## Verification

All new theorems are in OracleCount.Penalised.Extreme.Fast.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedSmoothCheck.lean
lake env lean oracle/lean/PenalisedExpectationCheck.lean
lake env lean oracle/lean/PenalisedFastKLCheck.lean
~~~
