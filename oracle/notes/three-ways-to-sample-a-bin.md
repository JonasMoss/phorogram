# Three ways to sample a bin

For uniform spatial locations see [the companion scale argument](typical-location.md).

Working corollary for review. No Lean proof or priority claim. The count and
contents inputs are [Theorems A and B upstream](https://github.com/JonasMoss/phorogram/blob/cff77b5/oracle/notes/sharp-count-lean.md).
The question is about a fitted histogram held fixed when drawing a new point.

For a nonuniform density $f\in H^1[0,1]$ let
$c_f=\kappa\int_0^1(f|f'|)^{1/3}$ and $p_j=e^{-j}j^{j-1}/j!$.
Write $m$ for the occupied count, $D_j$ for the number of bins with
$j$ observations, $A_j$ for their union and $P$ for the true law. Suppose
an empirical-mass histogram $H$ on interval bins satisfies
$$
m/n^{2/3}\to c_f,\qquad D_j/m\to p_j,\qquad
\|H-f\|_2=O_P(n^{-1/3}).
$$
All limits here are in probability. These hypotheses apply in particular
to the unrestricted compact oracle. For fixed $j\ge1$, condition on the
training sample and fit.

| Experiment | Probability of seeing $j$ observations in the bin | Limit |
|---|---|---|
| Pick one occupied bin uniformly | $D_j/m$ | $p_j$ |
| Pick one training observation uniformly | $jD_j/n$ | After multiplication by $n^{1/3}$, $c_f j p_j$ |
| Draw an independent observation from $f$ | $P(A_j)$ | After multiplication by $n^{1/3}$, $c_f j p_j$ |

In particular about $1/e$ of occupied bins are singletons, while the chance
of hitting one with a new draw is asymptotic in probability to
$c_f n^{-1/3}/e$. This is a fixed-$j$ statement. The weights $jp_j$
are not summable. They cannot be normalized into a limiting distribution.
A uniformly sampled spatial location would give Lebesgue length instead.

## Why the third row works even with zeros

Here is a slightly stronger bound. Fix an integer $r\ge1$ and let $A$
be the union of bins with one through $r$ observations. Only the upper
bound $m=O_P(n^{2/3})$ and the stated error rate are needed. Then
$$
\sum_{I\subset A}\left|P(I)-N_I/n\right|
\le \int_A |H-f|=o_P(n^{-1/3}),
$$
where the sum runs over the selected bins. The first two rows follow by
counting. This estimate gives the third, without independence between the
sample and the selected partition.

1. Since $\int_A H\le rm/n$, Cauchy–Schwarz gives
   $P(A)\le rm/n+\|H-f\|_2=O_P(n^{-1/3})$.
   For every $\eta>0$,
   $|A\cap\{f>0\}|\le|\{0<f\le\eta\}|+P(A)/\eta$.
   First let $n$ increase, then send $\eta$ to zero. Thus the positive
   part of $A$ has length $o_P(1)$, and Cauchy–Schwarz there gives
   $\int_{A\cap\{f>0\}}|H-f|=o_P(n^{-1/3})$.

2. Put $Z=\{f=0\}$ using the continuous representative. For fixed $T>0$,
   at most $n^{2/3}/T$ bins have length greater than $Tn^{-2/3}$.
   Their contribution to $\int_{A\cap Z}H$ is at most $rn^{-1/3}/T$.
   Every shorter bin meeting $Z$ has all its observations in
   $B_n=\{0\le f\le\|f'\|_2\sqrt T\,n^{-1/3}\}$ by the Sobolev
   bound on increments. The total contribution of those bins is at most
   the empirical mass of this **deterministic** set. Its expectation is
   $$P(B_n)\le\|f'\|_2\sqrt T\,n^{-1/3}|B_n\setminus Z|=o(n^{-1/3})$$
   for fixed $T$. Apply Markov, then let $T$ increase. This proves the
   claim without assuming the zero set has length zero.

## What changes on the intrinsic grid

Do not import the first row's Borel limit into the pilot-free theorem.
The fine grid has $G=O(n^{5/12})$ cells, so $m\le G=o(n^{2/3})$.
The training probability of a bin with at most $r$ observations is at
most $rG/n$. Once the integrated error rate is proved, the bound above
also gives $o_P(n^{-1/3})$ true mass for the occupied bins with at most
$r$ observations.

There is a sharper contrast for densities bounded below by $b>0$.
The minimum expected cell count is at least $bn/G$. Eventually this
exceeds $2r$. A binomial lower-tail bound and union bound give probability
at most $G\exp(-bn/(8G))$ that any fine cell has count at most $r$.
Every coarsening therefore has **no singletons** with high probability.
This holds even for a data-dependent coarsening. For the example
$f(x)=1/2+x$ it applies already to the fine-grid oracle, whose sharp
risk follows from the upstream grid theorem. This is a clean example
where sharp risk leaves the visual structure of the histogram undetermined.
