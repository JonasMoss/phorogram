# Paired validation of the frozen regular histogram selectors

The line comparison uses the same sample and the **same hindsight grid**
for both rules. This grid minimizes integrated squared error over the
finite eight-phase menu in [line.py](../unbounded/line.py). A match requires
both count and phase to agree. Ties use the first minimum in count-major,
phase-minor order. The count window restricts the benchmark used in the
[discrete Lean theorem](../../../../lean/RegularSecond/Aggregate/PhaseNoMoment.lean).
The [continuous theorem](../../../../lean/RegularSecond/Aggregate/PhaseGain.lean)
also allows arbitrary widths and origins.

| n | Anchored match | Eight-phase match | Anchored regret | Eight-phase regret | Paired loss change (SE) |
|---:|---:|---:|---:|---:|---:|
| 100 | 5.65% | 27.50% | 31.63% | 18.72% | −12.91 (0.48) |
| 1,000 | 6.45% | 32.85% | 15.17% | 6.34% | −8.83 (0.26) |
| 10,000 | 7.50% | 40.50% | 8.59% | 2.68% | −5.91 (0.33) |

Regret is realized loss minus common hindsight loss, divided by the best
fixed **anchored** risk in the corresponding density and size. The last
column is eight-phase minus anchored loss in percentage points of that
same risk. All twelve density-by-size estimates of the change are negative.
The table gives equal weight to normal, Laplace, bimodal and spike. For
each size the standard error of the mean change is
$\sqrt{\sum_{j=1}^4 \mathrm{SE}_j^2}/4$, using paired differences within each density. Each density uses 500
draws at the two smaller sizes and 100 at the largest. These are reanalyses
of the original seeds, so they do not constitute a new holdout set.

The benchmark matters. Against its **own** menu the anchored selector
matches 46.70%, 48.05% and 54.25% of the time. Its own-menu matches outnumber
the eight-phase rule's matches even though the latter achieves lower mean
loss. Neither trend establishes asymptotic exact recovery.

On the half-line both menus coincide. The four-density mean match rates
are 46.60%, 44.30% and 63.00%, with relative regrets 14.64%, 6.22% and
1.42%. On the unit interval the 17-density mean match rates of the frozen
single-feature selector are 34.76% and 45.87% at 100 and 1,000, respectively,
from [test-summary.csv](../test-summary.csv).

## Reproduction

From this directory run `python validate.py` with Python 3.12, NumPy,
SciPy and pandas. The script sets BLAS to one thread and runs serially.
It uses a temporary directory for the raw tables and regenerated reports.
It does not require pre-existing raw draws or overwrite reference tables.
For a shorter check after running the original studies, use
`python validate.py --cached` to reuse their local test.csv and
unbounded/draws.csv. This mode verifies the summaries and runs the
upstream diagnostics without regenerating the input samples.

* The bounded replay uses [experiment.py](../experiment.py) and the
  benchmark laws registered by [above.py](../above.py), with the two
  original sample sizes and 1,000 draws per cell.
* [replay.py](replay.py) runs [study.py](../unbounded/study.py) with the
  same seed sequence and batch sizes for 8,800 independent unbounded
  samples. Paired menus on the full line reuse each draw.
* The script compares every row of the three published reports and
  [paired.csv](paired.csv), with relative tolerance 1e-8 and absolute
  tolerance 1e-12 for floating columns. It also runs the two upstream
  verification scripts, which include direct loss calculations and
  independent leave-one-out checks.

In paired.csv, `own_match` and `own_regret` refer to each rule's own
hindsight menu. The `common_` columns use the shared benchmark above.
`common_count_match` ignores phase. `match_delta` and `delta` subtract
the anchored match indicator and loss on the same draw. Both regret
columns use original loss units, while `common_relative` and `delta`
divide by the anchored fixed risk. Values are fractions before percentage
conversion. The `_se` suffix indicates sample standard deviation divided
by the square root of the number of replicates.

### Checks run for this snapshot

With Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0 and pandas 2.2.3, the
cached run regenerated all four reports byte for byte (306, 216, 12
and 36 data rows). Both upstream verifiers passed. The separate
`check_above.py` run also passed 46 decision and loss checks.

The full seed replay also reproduced the raw files byte for byte,
including 306,000 bounded and 79,200 unbounded records. All four reports
were byte-identical to the reference tables after regeneration. Both
upstream verification scripts passed again.
