# Sharpness of the smoothness assumptions

All declarations below are in `OracleCount.RegularSecond.Counter`. See the [results table](../../../notes/regular-results.md) for the positive results under (S).

| Entry point | What the example proves |
|---|---|
| [sharp_unit](Unit.lean) | A unit-interval density bounded below by $1/2$ belongs to every $H^s$, $1\le s<3/2$, yet $\Gamma_n/\gamma_n$ has a subsequence tending to zero. |
| [spline_sharp](Failure.lean) | For each fixed $c>0$ this can happen along the same subsequence on which hindsight picks the deterministic optimum with probability tending to one and the plain spline's regret divided by $\gamma_n$ diverges in probability. |
| [sharp_line](Line.lean) | One compactly supported density gives a zero subsequential limit for each standard family on both unbounded domains. The subsequence may depend on the family. |

For $s=1+\sigma$ with $0<\sigma<1/2$ the extra regularity is integrability of
$$
\frac{|f'(x)-f'(y)|^2}{|x-y|^{1+2\sigma}}.
$$
[Fractional](RegularFractional.lean) integrates over $[0,1]^2$. [LineFractional](LineDefs.lean) integrates over $\mathbb R^2$, which suffices also on the half-line for this example. Each theorem explicitly excludes (S).

## Why the gain can vanish

The unit-interval construction starts from $7/8+x/4$. At widely spaced integer frequencies $N$, [add a wave](Defs.lean) of amplitude $a_N=\log(N)/N^{3/2}$ to the density. Its derivative has amplitude $2\pi\log(N)/\sqrt N$. [The modulus estimate](RegularModulus.lean) pays one logarithm beyond (S).

Choose a sample size of order $N^3$ at which the preceding smooth density favors about $N$ bins. The interaction of its slope with the new wave lowers the risk at $N$ relative to nearby counts by order
$$
a_N/N=(\log N)N^{-5/2},\qquad
\gamma_n\asymp\sqrt{\log N}\,N^{-5/2}.
$$
[Dip](Dip.lean) proves separation by any fixed multiple of $\gamma_n$. [Stages](Stages.lean) chooses the frequencies far enough apart to preserve the earlier inequalities. With only one competitive bin count, the [value formula](../Formula/Main.lean) gives vanishing normalized gain.

On the line the wave is [the derivative of a compactly supported primitive](LineBase.lean), so it has zero mass. [LineDip](LineDip.lean) bounds the number of competitive unit intervals of inverse widths uniformly in the grid origin. [LineStages](LineStages.lean) keeps the density nonnegative, and [LineLimit](LineLimit.lean) controls the tail uniformly in width and origin. [LineSharp](LineSharp.lean) applies the value formula to anchored integers, continuous widths with origin zero, and free origins on $\mathbb R$.

## Why the plain spline misses the winner

The spline with $\lceil c n^{1/4}\rceil$ cells smooths out the wave. The [linear term cancels](DriftCancel.lean) in the population score, and [the score changes little](Drift.lean) from $N$ to $N+\sqrt N$. On a short deterministic list of counts in that range, the [empirical fluctuations](Noise.lean) still track those of the realized losses. [A competitor](Random.lean) beats $N$ in noise by a fixed fraction of $\gamma_n$. The risk separation protects $N$ in the realized losses, but the score lacks that protection.

[Failure](Failure.lean) bounds two probabilities along one increasing subsequence. The first counts any other positive integer tying or beating the unique deterministic optimum in realized loss. The second counts **any** score minimizer on the search menu with loss within $M\gamma_n$ of the least loss over all positive integers. Both probabilities tend to zero for every fixed $M\ge0$. In particular $M=0$ allows favorable tie-breaking. The argument concerns the plain spline on $[0,1]$ and leaves the ensemble question open.
