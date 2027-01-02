# Regular histogram selection on known support [0,1]

The recommended single-feature rule needs only regular.py, NumPy and SciPy. Use `from regular import select` then `m = select(x)` and `numpy.histogram(x, bins=m, range=(0,1), density=True)`. The data are continuous iid observations. For the paired model use selector.py with hats.py and weights.py and call select(x, method="pair").

## Frozen version

[regular.py](regular.py) is the frozen single-feature selector. It always includes the uniform component and uses the aggregate directly. [Stability](stability.md) is the general paper proof without an agreement check. [The earlier proof](hindsight.md) and [independent AI review](referee.md) refer to the [earlier implementation](original/regular.py) where an agreement branch was present. The general proof covers both versions. [The Lean theorem](../../../lean/RegularSecond/Aggregate/Empirical.lean) proves exact hindsight recovery in probability for the full single-feature score in real arithmetic under `UnitDensity`. See the [proof guide](../../../lean/RegularSecond/Aggregate/README.md). [Gain.lean](../../../lean/RegularSecond/Aggregate/Gain.lean) proves expected regret $o(\gamma_n)$ and the full leading hindsight gain for the smallest minimizer. The sharper polynomial rate and the pair variant are covered by the paper argument. No floating-point correctness claim is made.

## Benchmark

Run python experiment.py test, then python report.py test single and OPENBLAS_NUM_THREADS=1 python verify.py. Reproduction overwrites the CSVs. All 17 densities are defined in experiment.py. There are 1,000 independent samples per density and size, paired across methods. The close, asymmetric and flat_top mixtures were added for this run. The others have influenced earlier design choices. All candidate counts are integers between n^(1/3)/log n and n^(1/3) log n. The sample size and known support determine this common menu.

Mean integrated squared error is divided by the exact minimum fixed risk over that menu. For true and empirical masses p and q the realized loss equals integral(f^2) + m sum(q^2 - 2pq). Its fixed-count mean is integral(f^2) + m/n - (1+1/n)m sum(p^2). Hindsight minimizes the realized loss. The fixed row is the simulated risk at the best fixed count. Paired differences and their standard errors subtract single, in the same normalized units. The exact column is agreement with the hindsight count. Monte Carlo errors exclude model selection across earlier experiments.

BR maximizes histogram log likelihood minus (m-1) minus log(m)^2.5 using the Birgé–Rozenholc penalty as implemented in phorogram 47739f7 oracle/sim/lscount/penalty.cpp with our common menu. LSCV is leave-one-out least-squares CV. BCV is the adjacent-difference rule with a factor-three guard around the LSCV choice. These comparisons do not establish a comprehensive literature ranking.

## Methods

The pilot criteria minimize squared L2 distance to the pilot. Scaled averages continuous linear least-squares splines with k cells, k drawn from 18 fixed multiples of n^0.25 rounded up and deduplicated. Log weights are -(n(CV+1)+2k)/4. Weighted caps k in that penalty at 2 n^0.25 and adds a uniform pilot of log weight 0.5 at every sample size.

Single extends weighted with models 1 + b h where h is a centered, unit-L2 triangular feature with half-width 2, 4, 6, 8 or 10 divided by 64. Centers lie on a 1/64 grid, every second offset for the two broadest widths. Use b equal to the empirical mean of h, retaining b sqrt(n) >= 4. Log weight is -n(CV+1)/4 minus log(number of centers for that width). Models may be signed. Weights are normalized jointly. CV scores use fixed-model leave-one-out prediction, with screening on the full sample.

Pair adds joint least-squares fits of two features with disjoint raw supports among the top 24 retained individual scores. Their log priors add. The centered features have nonzero cross-products, handled via the two-dimensional Gram matrix. Both local methods always select by distance to the aggregate. No preliminary agreement check is used. See stability.md for the mathematical argument and referee.md for its review.

## Paired comparison

The original/ directory preserves the old selector. compare.py checks the SHA-256 of test.csv against the original run. Raw draws are regenerated locally. The rerun reproduced the entire test.csv byte for byte at 100 and 1,000. Run python above.py, python compare.py and OPENBLAS_NUM_THREADS=1 python check_above.py to reproduce the additional single-feature study. At 10,001, each of the original 17 densities has 100 replicates. Three stress cases have 500 replicates each. The tilt densities are 1+a(2x-1) with a=0, 0.025 or 0.05. All four variants see the same samples. no_guard keeps the cutoff, no_cutoff keeps the agreement check, and new removes both. In effects.csv changes and paired differences are relative to original. Risk ratios divide by the best deterministic risk among the allowed counts (3 to 198 at n=10,001). In particular, the unrestricted uniform oracle would use a single bin with zero loss. The uniform example is a diagnostic outside the nonuniform theorem.
