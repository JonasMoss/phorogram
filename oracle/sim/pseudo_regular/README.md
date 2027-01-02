# Pseudo-regular histogram experiments

[Consolidated paper](../../note/pseudo-regular.pdf) · [Technical guide](../../notes/pseudo-regular.md) · [Lean proofs](../../lean/PseudoRegular/Plan.md)

For a data-driven fit on a known bounded interval, start with the
[practical estimator](practical/README.md). Its [main results](practical/RESULTS.md)
and [follow-up](practical/FOLLOWUP.md) supply Tables 3 and 4.

## Rebuild the paper

From the repository root, run

    (cd oracle/note && latexmk -pdf pseudo-regular.tex)

The three figures are checked in. To regenerate Figures 1 and 2, run
`python3 paper_figures.py` here with ReportLab. Figure 3 uses the
[first spike sample](practical/example.py) from the original experiment.
Run `python3 ratio_summary.py` here to recalculate Tables 1 and 2 from the
saved Brownian draws. The [estimator guide](practical/README.md#replication)
gives the commands for the paired comparisons.

## Early block experiments

See [the run theorem](../../notes/regular-runs.md) and [critical budgets](../../notes/pseudo-regular.md). Python 3 and NumPy suffice. From this directory run

    python3 brownian.py > brownian.dat
    python3 samples.py > samples.dat
    python3 check.py

The saved tables use seeds 62301 and 403 respectively. The check compares the optimizer to exhaustive enumeration with arbitrary additive costs on up to nine elementary cells, then to exhaustive two-block fits. It also checks recounting and data files.

For a quick exploratory fit to iid observations on the unit interval use

    from runs import fit_blocks
    edges, heights = fit_blocks(x, rho=.5, length=8, cells=32)

The constraint counts changes of width plus one. The computation charges each new block as a fresh run even if adjacent widths happen to agree. Use integer mesh indices to test equality before conversion to physical units. The fixed block method estimates slopes from the two half-counts per block on the full sample. The separate function fit implements the growing-list held-out construction in Section 5, with a training pilot and a regular fallback. Its running time can be large.

[brownian.dat](brownian.dat) gives mean cost per length and standard errors in the unit Brownian model. Each replicate shares one path across caps within a mesh. One run on a grid only allows numbers of equal bins dividing the grid size. The last cap permits every grid coarsening. These are finite discretizations, not estimates with controlled error of the infinite-volume continuum curve.

[samples.dat](samples.dat) gives scaled mean integrated squared error, its Monte Carlo standard error, mean bin and actual run counts, and paired differences from the best deterministic regular count (chosen using the density). Each size uses fresh samples from f(x)=0.5+x. The rho-only rows restrict fit to (4,16) and (8,32) plus the fallback. The three final rows at each size are matched full-sample fits on the same grid with different slope estimates. The block-slope row implements the defaults of fit_blocks. This comparison was added after inspecting the held-out results. All choices are exploratory.

## Small budgets and curved densities

[Paper and results](../../note/pseudo-small.pdf) · [Proof source](../../note/pseudo-small.tex)

Use NumPy, SciPy and Matplotlib in this directory.

    python3 shapes.py > shapes.dat
    python3 spectral.py > spectral.dat
    python3 scan.py > scan.dat
    python3 comparison.py
    python3 check_small.py

To rebuild the paper, keep comparison.pdf here and run latexmk -pdf pseudo-small.tex from ../../note. The largest scan uses several hundred MB. All simulation tables store means, with Monte Carlo SEs where indicated.

* shapes.py compares the deterministic risk-optimal regular count with three block sizes and the grid oracle. It evaluates true integrated squared error via the CDF and a single quadrature for the squared density. Mixtures use normals individually conditioned to [0,1], with uniform residual. The scaled lengths H = 8, 4, 2 all give a mesh of 1/(4T) and total cap T/2. H2 forces one run per block. Every H4 or H2 feasible partition can be used inside the larger H8 blocks. The grid oracle knows the density and uses the H8 class.
* spectral.py is a follow-up after viewing shapes.dat, with independent seeds. It keeps the H8 grid and cap and uses a cosine-series pilot from the same sample. The two fitted procedures and the oracle all use empirical heights. Use edges, y, degree = fit_cosine(x) for iid data on [0,1]. The reported degree is the pilot cutoff. The columns regular, H8, cosine and oracle are means of n^(2/3) times integrated squared error. The paired difference is cosine minus regular. The comparison figure shows the negative of that difference divided by the exact risk of the regular comparator in the same units. The normal intervals represent simulation uncertainty, without simultaneous coverage correction.
* scan.py compares regular counts on a common Brownian path using seed 16472 and the union of candidate knots. It scans a finite count window. The gain is in total units. trace_ratio compares observed variance of the difference between the extreme counts with the projection formula. This is separate from the density experiments, which use a fixed run budget multiplier of 1/2.
* check_small.py verifies projection overlaps, risk integrals, the discrete cosine criterion and saved summaries. These are implementation checks. They cannot verify the asymptotic proof.

## Placement and large budgets

[Placement draft](../../note/pseudo-placement.pdf) · [Source](../../note/pseudo-placement.tex)

Run `python3 check_placement.py` to check the deterministic six-packet conversion on synthetic increments, both quadratic placement integrals and the exceptional tent envelope. [Stage F](../../lean/PseudoRegular/StageF.lean) covers sample placement. [Stage H](../../lean/PseudoRegular/StageH.lean) proves the sharp large-budget excess and placement laws for nonconstant densities with finite Q.

## Small-price constant

[Paper argument](../../note/pseudo-constant.pdf) · [Source](../../note/pseudo-constant.tex) · [Lean proof record](../../lean/PseudoRegular/Plan.md#stage-h-status)

Run `python3 check_constant.py` for finite checks of the rank inequality and deterministic thinning comparisons. It uses only Python's standard library. These checks do not estimate the Brownian constant or certify the probability arguments.

## Run versus bin cost

[Estimate and error checks](../../notes/pseudo-ratio.md) · [Figure](ratio.png) · [Bootstrap output](ratio_summary.txt)

Run `OPENBLAS_NUM_THREADS=1 python3 ratio_summary.py` with NumPy and Matplotlib to regenerate the analysis from the three saved data files. Run `bash ratio.sh` with g++ on Linux for the full simulation including reference and sampler checks. It uses up to four workers and writes new data and results in this directory.

## Mandatory and movable boundaries

[What fixing the boundaries costs](../../notes/pseudo-boundaries.md) · [Results](placement.dat)

From this directory, with NumPy and SciPy installed, try the same sample with different constraints.

```python
import numpy as np
from placement import fit_placement

x = np.random.default_rng(2).beta(3, 4, size=32768)
for blocks in (16, 4, 1):
    edges, heights = fit_placement(x, budget=16, cells=128, blocks=blocks)
    print(blocks, len(heights), np.diff(edges) @ heights)
```

With 16 blocks the rule chooses one regular grid per fixed region.
With four it can move internal runs within each quarter, allocating the budget
globally. With one it can place all interior boundaries anywhere on the mesh.
Each block costs at least one run, even when equal widths meet across a block
boundary. The observations must be in $[0,1]$. The pilot is the same cosine
fit as in `spectral.py`. This experimental implementation tabulates all run
counts and is intended for moderate grids.

To reproduce the paired comparison, run

```sh
OPENBLAS_NUM_THREADS=1 python3 placement.py > placement.dat
python3 check_boundaries.py
```

Each size and shape has a fresh seed. The three caps use the same replicates,
with $T=n^{1/3}$, $4T$ grid cells, caps $T/2,T,2T$ and $T/8$ coarse blocks.
The `regular` column is the exact scaled expected loss of the best deterministic
regular count, computed using the true density. The next four columns are
sample means of scaled integrated squared error for a cap on bins, one run
per fixed region, coarse blocks and fully movable runs. All four optimize
against the same estimated pilot with empirical heights. Columns `free_*`
give movable minus comparator on paired samples and `se_*` give Monte Carlo
standard errors of those differences. The check enumerates small partitions
and verifies agreement with the earlier cosine fit in the coarse setting.
