# When many greedy starts suffice

[Paper argument](greedy-many-theory.md) · [Geometric argument](greedy-starts.md) · [Statistical statements](../lean/Greedy/Theorem.lean) · [Fitted slope](../lean/Greedy/Fitted.lean)

## What is checked

**Population geometry.** Suppose the deterministic list of positive initial counts fits below a band ceiling $B$ and the number of distinct odd parts tends to infinity. For each start $j$, take the unique count $m=2^a j$ in $(B/2,B]$. Any ordered partition containing all the midpoints $(i+1/2)/m$ of these grids satisfies
$$
 B^2\sum_s \ell_s^3\longrightarrow 0,
$$
where $\ell_s$ are its gaps. This is [`GreedyNominal.cubic_limit`](../lean/Greedy/Continuum.lean). Only the support endpoints and the midpoints are needed. It gives the qualitative sufficient direction in §3 of the geometric note. The sharper harmonic-number bound in that note remains a paper result.

**Empirical risk.** For splitting with $f$ known the final theorem is [`greedy_starts`](../lean/Greedy/PoolAny.lean), stated in the [entry](../entries/greedy.md#4-several-starts-together). It has no hypotheses on the trees and allows lists without 1. The older results below are conditional theorems about a forest and its refit. For $f(x)=1+b(x-1/2)$ with $0<b\le 2$, put $T=n^{1/3}$. Suppose the largest deterministic start is $o(T)$, the number of distinct odd parts diverges, and the menu includes 1 eventually. Under the representation and admissibility conditions below, the true squared loss $L_n$ of the recombined histogram satisfies
$$
 n^{2/3}E_f L_n \longrightarrow C_*\int_0^1(bf)^{2/3},\qquad
 n^{2/3}E_f[L_n-L_{*,n}]\longrightarrow 0.
$$
The expectation uses the project's i.i.d. sample law. The comparator $L_{*,n}$ is the unrestricted empirical histogram infimum on **the same sample**. The proof imports [the free limit](../lean/SharpRisk/Main.lean) and [the fine-grid limit](../lean/SharpRisk/GridRisk.lean).

* [`sharp_with_one` and `sharp_odds`](../lean/Greedy/Theorem.lean) cover splitting against the true target. The second result takes the first $K_n$ positive odd integers and assumes only $K_n\to\infty$ and $K_n/T\to0$ for their growth.
* [`sharp_fitted`](../lean/Greedy/Fitted.lean) uses the clipped slope $\widehat b=\max(0,\min(2,12(\bar X-1/2)))$ for the splits and the final fit. The comparison histogram $P$ can depend on the truth. The output $H$ has to beat $P$ against the fitted line. The proof needs their ordinary square-integrability and the displayed measurability and oracle conditions.
* [`sharp_histogram`](../lean/Greedy/Histogram.lean) specializes the fitted result to half-open histogram partitions. Free partitions supply the oracle lower bounds. Beating the one-bin partition supplies integrability of the comparison loss.
* [`sharp_diverse`](../lean/Greedy/Theorem.lean) allows starts omitting 1 for the known target, conditional on the additional [site moment bounds](../lean/Greedy/SiteMoments.lean). For the greedy trees of a sample these bounds are proved in [PoolAny](../lean/Greedy/PoolAny.lean).

## Why the implication works

1. **Arithmetic.** The [finite coverage proof](../lean/Greedy/NominalStarts.lean) counts overlaps on a cyclic grid. It handles repeats, arbitrary order, incommensurable meshes and discarded starting boundaries. For $G\ge B$, integer $D\ge 2$, tolerance $1/D$ of a cell and at least $Q^3$ different odd parts for an integer $Q\ge 1$, the missed fraction is at most $3D^2/Q$. [Mean squared distance](../lean/Greedy/NominalDistance.lean), [one-sided Riemann approximation](../lean/Greedy/Riemann.lean) and [integration over a gap](../lean/Greedy/CubicGaps.lean) give the population result.
2. **Actual cuts.** On the $T$ scale, the normalized affine cost of a bin is $l^3/12+z^2/l$. The [split calculation](../lean/Greedy/Displacement.lean) follows one specified branch through its deterministic enlarged windows. A nominal parent of length $l\ge512$ produces a cut within $64l^{-1/4}$ of its nominal midpoint except with probability at most the exceptional probability plus $2C/l^q$ under the stated $4q$-moment bound. [Coverage](../lean/Greedy/Coverage.lean) chooses one witness per grid site before seeing the observations. No independence between starts is used. The [one-root tail bound](../lean/Greedy/Gap.lean) controls the contribution of unusually wide gaps.
3. **Counts.** [Window32](../lean/Greedy/Window32.lean) extends the project's Poisson envelope argument to a 32nd moment. [Splitting at a population median](../lean/Greedy/AllWindows.lean) removes the half-mass restriction. [Rescaling](../lean/Greedy/Empirical.lean) allows one observation of slack at each end. The [true-target path](../lean/Greedy/TruePath.lean) and [image errors](../lean/Greedy/TrueSite.lean) are controlled by these counts. The fitted-slope argument integrates the CDF discrepancy to bound $T^2|b-\widehat b|$. On a window of width $u$, the resulting drift is bounded by a constant times $\min(u/T,1)$ times the full-support envelope. The [pilot itself](../lean/Greedy/Clipped.lean) has risk at most $1/n$.
4. **Refitting.** Thin the pool for the comparison, round each comparison-grid site to its nearest retained location, and [remove repetitions](../lean/Greedy/RoundingNet.lean). Charge the errors of a selected path to all sites, so the path may depend on the counts. The [diagonal argument](../lean/Greedy/Limits.lean) selects a grid density increasing slowly enough to preserve the comparison while reaching the fine-grid limit. Only the analysis uses this auxiliary grid.

## From the sample to the conditions

For splitting with $f$ known, the files `Pool*.lean` build the objects from the sample.

1. **Trees and pool.** [Pool](../lean/Greedy/Pool.lean) defines the pooled cuts and the least loss of a histogram on them. [PoolRule](../lean/Greedy/PoolRule.lean) turns a greedy rule on the sample into the model of a tree used above.
2. **Sites.** [PoolChain](../lean/Greedy/PoolChain.lean) and [PoolSites](../lean/Greedy/PoolSites.lean) thin the pool, which may be infinite, and prove the two path conditions for the best histograms on the pool and on the grid.
3. **Ties.** A choice among equally good cuts may be nonmeasurable. Then the measurability in [`Representation`](../lean/Greedy/Many.lean) and [`Admissible`](../lean/Greedy/Bridge.lean) can fail, and [`Known`](../lean/Greedy/Many.lean) allows one rule for all starts only. [PoolEnvelope](../lean/Greedy/PoolEnvelope.lean) replaces the errors and the loss by least measurable majorants, and each start has its own model.
4. **Lists without 1.** One start $j$ gives the tail of the distance to the pool up to four bin widths. A longer gap needs many neighbouring starting bins that all stay whole. [PoolWhole](../lean/Greedy/PoolWhole.lean) bounds this chance by an exponential moment of the differences between the counts of the two halves, over all signs. The paper proof compares with a Poisson sample here.

For a fitted line, [`Fitted`](../lean/Greedy/Fitted.lean), `Representation` and `Admissible` are still hypotheses. They have not been proved for trees built from a sample.

The main statistical result applies to recombination of cuts. It leaves the leading constant of a single greedy tree open. It gives neither a computational work bound nor a numerical rate of excess risk.

## Reproduction

Use the pinned Lean toolchain with the project's Mathlib dependencies available. From the repository root run

```sh
python3 oracle/lean/Greedy/check-sufficiency.py
```

This builds the imported project modules with Lake and then compiles the Greedy modules into a temporary directory. Set `GREEDY_JOBS=1` for a serial build. [SufficiencyCheck](../lean/Greedy/SufficiencyCheck.lean) and [FinalCheck](../lean/Greedy/FinalCheck.lean) print the axioms of the main declarations. The reference checks are tracked separately in [issue 3](https://github.com/JonasMoss/phorogram/issues/3).
