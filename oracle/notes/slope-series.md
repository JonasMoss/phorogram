# The cosine slope with $x$, $x^2$ and more terms is consistent

*By an AI agent. Proved in Lean: [SlopeSeries](../lean/SlopeSeries.lean), audit with `lake env lean oracle/lean/SlopeSeriesCheck.lean`.*

**Theorem.** Let $f\in H^1[0,1]$ be a density and $c>0$. Let $\hat f_M$ be the least squares fit to the sample in the span of
$1,x,x^2,\cos\pi x,\dots,\cos M\pi x$, and let $\hat M$ be the number of cosines chosen by leave-one-out cross-validation among
$0\le M\le cn^{1/3}$. Then $\int(\hat f_{\hat M}'-f')^2\to0$ in probability.

So histograms chosen with this slope attain the loss of the best histogram for the same sample up to $o_P(n^{-2/3})$, with at most
$\lambda n^{1/3}$ bins (`quad_budget`) and without a limit on their number (`quad_free`). With a guard this also holds in mean for the budget (`quad_budget_mean`).
The same is true for the cosines alone (`many_consistent`). Before, the proofs had $c=1$ and no extra terms.

## Proof

The argument needs little of the cosines. Let $\psi_0=1,\psi_1,\psi_2,\dots$ be orthonormal and $C^1$, let $V_m$ be the span of the first $m+1$, and assume

1. $V_{m+d}$ contains the cosines of frequency at most $m$, for a fixed $d$,
2. (Bernstein) $\int g'^2\le Cm^2\int g^2$ for $g=\sum_{1\le k\le m}b_k\psi_k$ and large $m$.

**Bias.** $P_mf$ is the best approximation from $V_m$, so $\|f-P_{m+d}f\|$ is at most the error of the cosine series $C_mf$, which is $o(1/m)$. By (2)
applied to $P_{m+d}f-C_mf$, also $\|(P_{m+d}f)'-(C_mf)'\|\to0$, and $(C_mf)'\to f'$.

**Level.** The criterion estimates $\|f-P_mf\|^2+m/n$ up to a constant. As for [the cosines](../lean/SlopeRule/Level.lean), with $T=n^{1/3}$ and for any small $\kappa$:
with high probability $\hat m\le\kappa T$, and the energy that $\hat m$ misses below $\kappa T$ is a small multiple of $T/n$.

**Error.** By (2) on $V_{\kappa T}$ the slope of $\hat f_{\hat m}-P_{\kappa T}f$ has squared norm at most $C\kappa^2T^2$ times the noise and the missed energy. The noise is
$O(\kappa T/n)$, so this is $O(\kappa^3)$ plus something small. $c$ enters only in the bound for $\hat m$.

**Bernstein for $1,x,x^2$ and cosines.** Let $g=t_0+t_1x+t_2x^2+\sum_{k\le m}s_k\cos\pi kx$. For $k>m$ its cosine coefficient is $2\sqrt2\,t_2(\pi k)^{-2}$ if $k$ is even
and $-2\sqrt2\,(t_1+t_2)(\pi k)^{-2}$ if $k$ is odd. So the coefficients in $(m,3m]$ alone give
$t_2^2+(t_1+t_2)^2\le\tfrac{81\pi^4}8m^3\int g^2$. The sine coefficients of $g'$ are $-\pi k$ times those of $g$. The frequencies up to $m$ contribute at most $\pi^2m^2\int g^2$ and those above
$\sum_{k>m}8(t_2^2+(t_1+t_2)^2)/(\pi k)^2\le81\pi^2m^2\int g^2$. Together $\int g'^2\le820\,m^2\int g^2$ (`quad_bernstein`).

## What is not proved

* No rate, and no reason to prefer $c=4$. That is simulation: on narrow peaks $c=1$ is [much too small](../sim/budget2/README.md) at $n=2000$, and $c=4$ [passed a frozen test](../sim/budget3/README.md) against a spline pilot. The theorem says that $c$ does not matter in the limit.
* In mean without a guard this is proved only for $c=1$ and no extra terms.
* The simulations compute on 128 cells. The theorem needs a dyadic grid that is finer than $n^{-1/3}$ in the limit.
