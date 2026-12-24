# What does a small split dictionary buy?

[Paired results](../sim/haar_adaptive/recursive.csv) · [Estimator](../sim/haar_adaptive/tree_fit.py) · [Benchmark](../sim/haar_adaptive/recursive.py) · [Dictionary theory](dictionary-gap.md)

**Takeaway.** On these grids the tree search matters about as much as the
choice of split locations. On the 64-cell grid, growing one tree greedily with access to every cut and pruning it
beat optimizing across 40–60 trees on each of the six laws with the true target.
Three allowed fractions with full tree search essentially matched the average
risk of greedy growth with every cut when the true target was known.
Pilot errors changed the comparison substantially.

## Design

Use the 1,000 test samples of size 500 per law from the
[pilot comparison](../sim/pilot_ranking/compare.py), common to every procedure.
Use 32 and 64 equal grid cells on [0,1]. For each interval, round each
allowed fraction to the nearest interior grid site, half ties to the right,
and deduplicate. Thus a two-site dictionary sometimes has one action.
The reference Haar tree uses midpoints throughout. Fixed40 always prefers
the left 40% fraction. Pair uses 40/60, Triple uses 30/50/70, Five uses
30 through 70 by tens, Nine uses 10 through 90 by tens. All uses every
interior grid site. Pair and Triple are not nested.

For each sample the targets are the true density, a linear spline projection,
and a cosine projection. Select the projection resolution separately within
each family by leave-one-out least-squares CV over 1, 2, 4, 8, using the
same sample for selection, fitting and histogram counts. A bin with empirical
mass p, target mass q and length h contributes $p(p-2q)/h$ to the objective,
up to the target's common squared norm. Evaluate the chosen histogram against
the true density with analytic bin probabilities and squared norm.

* **Stop** chooses the best immediate split and stops if the gain is nonpositive.
* **Prune** chooses the best immediate split even if it loses, recurses down
  to grid cells and optimally prunes this one tree.
* **Optimal** compares the unsplit cost to the best sum of optimized child
  costs over every allowed split. Cache results for each reached interval.
  This searches all compatible trees. For All it realizes the full grid optimum.

Keep the current choice for improvements of at most $2\times10^{-14}$, trying
cuts in increasing order. This is a recursive finite-grid experiment. The
[Lean separation](haar-risk-lean.md) instead concerns one optional exact
40–60 split in each of many predesigned cells. The [finite-dictionary obstruction](dictionary-gap.md) now also covers the recursive rounded rule. For each fixed dictionary of interior fractions, even the best compatible tree stays strictly above the free oracle asymptotically.

## Results

Each entry is the equal-weight average of six ratios of mean ISE to the
mean ISE of optimally pruned Haar, with the same target and grid. Lower is
better. The numbers are finite-sample comparisons, not AMISE multipliers.

| Grid | Dictionary | Truth Stop | Truth Prune | Truth Optimal | Spline CV Optimal | Cosine CV Optimal |
|---:|---|---:|---:|---:|---:|---:|
| 32 | Fixed40 | 1.933 | .990 | .990 | 1.003 | .986 |
| 32 | Pair | 1.168 | .853 | .778 | .895 | .887 |
| 32 | Triple | .873 | .796 | .732 | .894 | .875 |
| 32 | Five | .836 | .772 | .718 | .900 | .872 |
| 32 | Nine | .762 | .758 | .708 | .900 | .872 |
| 32 | All | .743 | .742 | .707 | .900 | .872 |
| 64 | Fixed40 | 2.055 | .995 | .995 | .999 | 1.000 |
| 64 | Pair | 1.111 | .838 | .702 | .829 | .850 |
| 64 | Triple | .814 | .731 | .601 | .791 | .808 |
| 64 | Five | .757 | .693 | .577 | .783 | .800 |
| 64 | Nine | .659 | .652 | .559 | .785 | .799 |
| 64 | All | .607 | .606 | .555 | .784 | .799 |

For Pair on the 64-cell grid, full tree search beats Haar on all six laws with
the true target and on five with either fitted pilot. Modes is the exception.
For the spline pilot, mean ISE there is .08978 with Haar, .09377 with Pair
and .10156 with All. The paired Pair-minus-Haar difference is .00399
(SE .00061). With the true target the same difference is −.01952
(SE .00038). A larger search can follow a poor pilot more closely.
This benchmark alone cannot identify the best general-purpose pilot.

**Pilot-resolution sensitivity.** After seeing the Modes reversal, we added
16 and 32 to the available CV dimensions and reran the same samples. This
is exploratory. In the CSV these targets end in Wide. On Modes the 64-cell
Pair ISE dropped to .06955 with the wider spline pilot and .06683 with the
wider cosine pilot. The paired differences from Haar became −.01437
(SE .00044) and −.01430 (SE .00041), respectively. Both wider pilots now
gave Pair lower mean ISE than Haar on all six densities. On the other five
densities the wider spline pilot increased absolute Pair ISE in every case.
The originally reported mean ISE values were reproduced exactly.

| 64-cell optimal tree | Spline through 8 | Spline through 32 | Cosine through 8 | Cosine through 32 |
|---|---:|---:|---:|---:|
| Pair | .829 | .807 | .850 | .832 |
| Triple | .791 | .757 | .808 | .787 |
| All | .784 | .748 | .799 | .778 |

Each column uses Haar with that column's own pilot as its denominator.

The CSV reports per-law mean ISE, Monte Carlo standard errors, paired
differences from Haar and full optimization with their paired standard errors,
mean bin counts, visited states and candidate evaluations. For 64 cells
the Optimal recursion examines 63 cuts for Haar, 461 for Pair, 1,354 for
Triple and 2,553 for Five. A standard unrestricted prefix DP examines only
2,080 last-bin candidates. The all-interval recursion for All takes 43,680
cut evaluations and is a correctness comparator. These counts measure
different operations and give no wall-clock speed claim.

## Reproduce

From oracle/ run

    OPENBLAS_NUM_THREADS=1 python sim/haar_adaptive/recursive.py
    OPENBLAS_NUM_THREADS=1 python sim/haar_adaptive/check_recursive.py
    python sim/haar_adaptive/report_recursive.py

Requires R with the repository's benchmark dependencies, NumPy, SciPy and
a C++17 compiler. The benchmark checks all-cut objectives against the existing
prefix DP, and the ordering of optimized target scores. The separate NumPy
fit needs only NumPy. From sim/haar_adaptive/ use

    from tree_fit import fit
    edges, heights = fit(x, grid=64, tenths=(3,5,7), method="Optimal")

The default spline pilot uses the same CV criterion. Supply a pilot primitive
on the grid for other targets. The checker independently reconstructs 189 fits
and compares objectives, truth loss, counts and mass normalization.

## Does 30–50–70 hold up at other sample sizes?

[Scaling experiment](../sim/haar_adaptive/scaling.py) · [Paired estimates and standard errors](../sim/haar_adaptive/scaling.csv)

For each of the six laws and each sample size, use 1,000 independent draws
and fit all three rules on each draw. Use optimal pruning for Haar, optimal
tree search for 30–50–70 and unrestricted prefix optimization for Full.
Grid sizes follow $64(n/500)^{1/3}$ rounded to the nearest integer. The
middle setting reuses the original test samples. Its mean ISEs reproduce
the earlier results within $10^{-14}$, including Full under the separate
prefix implementation. The other two settings use fresh draws.

Each entry is the equal-weight average of six within-law ratios of mean
ISE. The numerator is 30–50–70 with the indicated target. Its denominator
uses the same target. Wide CV adds 16 and 32 to the original resolutions.

| n | Grid | Truth / Haar | Spline CV / Haar | Wide spline / Haar | Wide spline / Full | Wide cosine / Haar | Wide cosine / Full |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 125 | 40 | .603 | .769 | .795 | 1.008 | .823 | 1.007 |
| 500 | 64 | .601 | .791 | .757 | 1.012 | .787 | 1.011 |
| 2000 | 102 | .609 | .883 | .728 | 1.027 | .736 | 1.027 |

With either wide pilot, the tree had lower mean ISE than Haar on every law
at all three sizes. Its average proximity to Full hides some differences.
On Gentle at 2,000 observations the wide spline tree was 11.8% above Full.
On Modes it was within one paired standard error of Full.

**Pilot choice can reverse the comparison.** On Modes at 2,000 observations,
extending the spline search reduced tree mean ISE from .07578 to .02698.
The paired tree-minus-Haar difference changed from +.03075 (SE .00034)
to −.00700 (SE .00014). The wider pilot also increased the tree's mean ISE
on four other laws at that size. A ratio to Haar alone cannot select a pilot.
These are exploratory comparisons. Grid resolution varies with n and the
experiment gives no asymptotic efficiency or computational speed guarantee.

Run from oracle/ with

    OPENBLAS_NUM_THREADS=1 python sim/haar_adaptive/scaling.py

Use the wider spline search in the NumPy estimator with

    edges, heights = fit(x, grid=102, wide=True)
