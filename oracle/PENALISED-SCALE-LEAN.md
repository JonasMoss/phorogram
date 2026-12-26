# Uniform noise at the fast-width scale

The main theorem is `OracleCount.Penalised.Extreme.Fast.Dense.uniform_rate`
in [FastRate.lean](lean/Penalised/FastRate.lean). It applies the finite
sample theorem `simultaneous_noise` to a sequence of width floors.

## Theorem

Take iid observations from a density satisfying the project's `Dens f g`
assumption, with interval averages in $[a,A]$ for fixed $a,A>0$.
Let $w_n$ be eventually positive and suppose
$$
L=2\log(n^{-1/3}/w_n)\to\infty,\qquad nw_n/\log n\to\infty.
$$
Put $d=(n/L)^{1/3}$, $u=1/(dL^6)$, and
$$
r_n=\frac{\log L}{L}+\sqrt{\frac{\log n}{nw_n}}.
$$
Fix nonnegative $M,J$. For each finite partition into half-open bins of
width at least $w_n$, allow any weights $0\le z_I\le M$ such that
$|z_I-z_{I'}|\le J(|I|+|I'|)$ for touching bins. Write
$$
S=d^{-1}\sum_{|I|\le u}z_I,\quad U=d^{-1}\sum_{|I|>u}z_I,
\quad Z_I=\frac{N_I-nP(I)}{\sqrt{nP(I)}}.
$$

There are positive constants $B,C$ such that for all sufficiently large
$n$, outside a set of outer probability at most $B/L$, simultaneously for
all those partitions and weights,
$$
\frac{\sum_I z_I Z_I^2}{dL}
\le \min\{S,(U+S)/2\}+C r_n(1+U+S).
$$
In Lean, `Controls` quantifies over every price $p$ and uses
`Price.noiseCap p U S`. Taking $p=1$ gives the displayed minimum.
The result therefore covers data-dependent choices. The function
`power_weights` in [FastGroup.lean](lean/Penalised/FastGroup.lean) verifies
the weight assumptions for $z_I=\bar f_I^\gamma$ when $f^\gamma$ is
bounded as above and Lipschitz with constant $J$.

## Proof map

1. [FastScale.lean](lean/Penalised/FastScale.lean) derives $d\to\infty$,
   $nw_n/L\to\infty$ and $d e^{L/2} w_n L^{1/3}=1$. The theorem
   `Scales.ready` verifies all grid, mass and rounding requirements with
   $K=\lceil L^4\rceil$, $N=\lceil L\rceil$, $H=L^{16}$,
   $v=naw_n/2$ and $c=2\sqrt{L/v}$. The common squared threshold
   $T=(b+2\delta)^2$ satisfies $T/L\to1$.
2. [FastLimit.lean](lean/Penalised/FastLimit.lean) uses the common
   remainder bound at $R=d$. The normalized error coefficient is
   $T/L-1+G/L+(T/L)(M+J)/(2d)+M/L$ with
   $G=896(4A/a+2)\log L$. It vanishes. No measurability of a supremum
   over all partitions is required.
3. [FastRate.lean](lean/Penalised/FastRate.lean) proves the explicit bound
   $T\le L+(68+128\sqrt{2A/a})\log L+260L\sqrt{L/v}$ eventually.
   Using $L\le2\log n$ and $d\ge L$ eventually gives the stated rate.
   `Dense.rate_zero` proves $r_n\to0$.

This proves the noise part of the fast-width comparison. The [empirical penalty approximation](PENALISED-PENALTY-LEAN.md) is proved separately. The bias and objective comparison remain open. The bound alone does not justify reducing the proposed
penalty margin for the estimator.

~~~sh
lake build Penalised
lake env lean oracle/lean/PenalisedScaleCheck.lean
~~~
