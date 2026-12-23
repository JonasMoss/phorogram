# When many greedy starts suffice

[Paper argument](greedy-many-theory.md) · [Geometric argument](greedy-starts.md) · [Statistical statements](../lean/Greedy/Theorem.lean) · [Fitted slope](../lean/Greedy/Fitted.lean)

## What is checked

**Population geometry.** Suppose the deterministic list of positive initial counts fits below a band ceiling $B$ and the number of distinct odd parts tends to infinity. For each start $j$, take the unique count $m=2^a j$ in $(B/2,B]$. Any ordered partition containing all the midpoints $(i+1/2)/m$ of these grids satisfies
$$
 B^2\sum_s \ell_s^3\longrightarrow 0,
$$
where $\ell_s$ are its gaps. This is [`GreedyNominal.cubic_limit`](../lean/Greedy/Continuum.lean). Only the support endpoints and the midpoints are needed. It gives the qualitative sufficient direction in §3 of the geometric note. The sharper harmonic-number bound in that note remains a paper result.

**Empirical risk.** The Lean result is a conditional theorem about a forest and its refit. For $f(x)=1+b(x-1/2)$ with $0<b\le 2$, put $T=n^{1/3}$. Suppose the largest deterministic start is $o(T)$, the number of distinct odd parts diverges, and the menu includes 1 eventually. Under the representation and admissibility conditions below, the true squared loss $L_n$ of the recombined histogram satisfies
$$
 n^{2/3}E_f L_n \longrightarrow C_*\int_0^1(bf)^{2/3},\qquad
 n^{2/3}E_f[L_n-L_{*,n}]\longrightarrow 0.
$$
The expectation uses the project's i.i.d. sample law. The comparator $L_{*,n}$ is the unrestricted empirical histogram infimum on **the same sample**. The proof imports [the free limit](../lean/SharpRisk/Main.lean) and [the fine-grid limit](../lean/SharpRisk/GridRisk.lean).

* [`sharp_with_one` and `sharp_odds`](../lean/Greedy/Theorem.lean) cover splitting against the true target. The second result takes the first $K_n$ positive odd integers and assumes only $K_n\to\infty$ and $K_n/T\to0$ for their growth.
* [`sharp_fitted`](../lean/Greedy/Fitted.lean) uses the clipped slope $\widehat b=\max(0,\min(2,12(\bar X-1/2)))$ for the splits and the final fit. The comparison histogram $P$ can depend on the truth. The output $H$ has to beat $P$ against the fitted line. The proof needs their ordinary square-integrability and the displayed measurability and oracle conditions.
* [`sharp_histogram`](../lean/Greedy/Histogram.lean) specializes the fitted result to half-open histogram partitions. Free partitions supply the oracle lower bounds. Beating the one-bin partition supplies integrability of the comparison loss.
* [`sharp_diverse`](../lean/Greedy/Theorem.lean) allows starts omitting 1 for the known target, conditional on the additional [site moment bounds](../lean/Greedy/SiteMoments.lean). The argument for consecutive unsplit roots in §2 of the paper proof has yet to be formalized.

## Why the implication works

1. **Arithmetic.** The [finite coverage proof](../lean/Greedy/NominalStarts.lean) counts overlaps on a cyclic grid. It handles repeats, arbitrary order, incommensurable meshes and discarded starting boundaries. For $G\ge B$, integer $D\ge 2$, tolerance $1/D$ of a cell and at least $Q^3$ different odd parts for an integer $Q\ge 1$, the missed fraction is at most $3D^2/Q$. [Mean squared distance](../lean/Greedy/NominalDistance.lean), [one-sided Riemann approximation](../lean/Greedy/Riemann.lean) and [integration over a gap](../lean/Greedy/CubicGaps.lean) give the population result.
2. **Actual cuts.** On the $T$ scale, the normalized affine cost of a bin is $l^3/12+z^2/l$. The [split calculation](../lean/Greedy/Displacement.lean) follows one specified branch through its deterministic enlarged windows. A nominal parent of length $l\ge512$ produces a cut within $64l^{-1/4}$ of its nominal midpoint except with probability at most the exceptional probability plus $2C/l^q$ under the stated $4q$-moment bound. [Coverage](../lean/Greedy/Coverage.lean) chooses one witness per grid site before seeing the observations. No independence between starts is used. The [one-root tail bound](../lean/Greedy/Gap.lean) controls the contribution of unusually wide gaps.
3. **Counts.** [Window32](../lean/Greedy/Window32.lean) extends the project's Poisson envelope argument to a 32nd moment. [Splitting at a population median](../lean/Greedy/AllWindows.lean) removes the half-mass restriction. [Rescaling](../lean/Greedy/Empirical.lean) allows one observation of slack at each end. The [true-target path](../lean/Greedy/TruePath.lean) and [image errors](../lean/Greedy/TrueSite.lean) are controlled by these counts. The fitted-slope argument integrates the CDF discrepancy to bound $T^2|b-\widehat b|$. On a window of width $u$, the resulting drift is bounded by a constant times $\min(u/T,1)$ times the full-support envelope. The [pilot itself](../lean/Greedy/Clipped.lean) has risk at most $1/n$.
4. **Refitting.** Thin the pool for the comparison, round each comparison-grid site to its nearest retained location, and [remove repetitions](../lean/Greedy/RoundingNet.lean). Charge the errors of a selected path to all sites, so the path may depend on the counts. The [diagonal argument](../lean/Greedy/Limits.lean) selects a grid density increasing slowly enough to preserve the comparison while reaching the fine-grid limit. Only the analysis uses this auxiliary grid.

## What the algorithm still has to supply

The remaining interface is substantive. A fully instantiated statistic would construct the following objects from raw observations and prove their properties.

* [`Known`](../lean/Greedy/Many.lean) or [`Fitted`](../lean/Greedy/Fitted.lean) describes the split rule, the equal initial roots, the exceptional set and the pool. A rule has an admissible midpoint and attains the best split whenever improvement is possible. [`Selector.toRule`](../lean/Greedy/Affine.lean) verifies the loss transformation given such a selector. The pool must contain the successful cuts of the truncated rule, which uses width at least 1 and a strict middle-half test. The representation allows extra cuts. A measurable construction of the maximizing selector and its tie convention is still needed.
* [`Representation`](../lean/Greedy/Many.lean) describes separated nets, nearest images, count records and the [two finite path problems](../lean/Greedy/Paths.lean). The original path must represent a grid optimum. The true loss of the candidate must be no greater than the cost of any strict retained path with support endpoints. These are separate optimality properties. No assumption says the restricted optimum is close to the free optimum. [Finite thinning and rounding](../lean/Greedy/RoundingThin.lean) are proved, but constructing the measurable lists and proving that the concrete shortest-path output meets these conditions remain open.
* [`Admissible`](../lean/Greedy/Bridge.lean) requires integrable comparator loss and the almost-sure free-oracle lower bound. The project uses half-open bins. A limiting count assignment at a data point needs a justification by approximation when connecting to that oracle. The fitted result also requires measurable output loss and the within-pool pilot comparison.

The main statistical result applies to recombination of cuts. It leaves the leading constant of a single greedy tree open. It gives neither a computational work bound nor a numerical rate of excess risk.

## Reproduction

Use the pinned Lean toolchain with the project's Mathlib dependencies available. From the repository root run

```sh
python3 oracle/lean/Greedy/check-sufficiency.py
```

This builds the imported project modules with Lake and then compiles the Greedy modules into a temporary directory. Set `GREEDY_JOBS=1` for a serial build. [SufficiencyCheck](../lean/Greedy/SufficiencyCheck.lean) and [FinalCheck](../lean/Greedy/FinalCheck.lean) print the axioms of the main declarations. The reference checks are tracked separately in [issue 3](https://github.com/JonasMoss/phorogram/issues/3).
