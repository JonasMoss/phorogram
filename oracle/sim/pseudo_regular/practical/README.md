# Pseudo-regular histograms for bounded data

[Paper, §§12–18](../../../note/pseudo-regular.pdf) · [Main benchmark](RESULTS.md) · [Optional Legendre pilots](FOLLOWUP.md) · [Replication](#replication)

Use Python 3, NumPy and SciPy. From this directory run

```python
import numpy as np
from estimator import fit

x = np.random.default_rng(34).beta(2, 6, 500)
h = fit(x, legendre=True)  # recommended after the follow-up
print(h.runs, len(h.counts))
print(h.edges, h.counts, h.heights)
print(h.density([0., .2, .5, 1.]))
# For plotting, use ax.stairs(h.heights, h.edges).
```

From the repository root the import is
`from oracle.sim.pseudo_regular.practical.estimator import fit`.

Supply a **known** bounded interval via `support=(a, b)`. The default is
[0, 1]. The method uses all observations twice, to choose the partition
and to count. Bins include their left endpoint and the last also includes
the upper support endpoint. Repeated values are allowed, though the
statistical motivation assumes a continuous distribution. The method
does not estimate tail probabilities outside a chosen interval.

A run consists of **consecutive bins of one width**. All breaks are free
to move on the grid. Every bin gets its own empirical height, even in a
long run. Use `h.run_starts` for the zero-based first bin indices of the
runs, `h.indices` for integer edge coordinates. Floating-point differences
of physical edges can conceal equality of widths.

- `legendre=True` also offers polynomial pilots, useful for rapidly
  changing densities near a boundary. The original benchmark and the
  default call use only linear splines, a constant and reflected Gaussians.
- `penalty=.1` controls changes of width. Zero permits arbitrary grid
  partitions. Larger values favor fewer runs. A single run allows only
  bin counts dividing the number of cells.
- `cells=G` sets the search grid. The default is
  $120\min(16,\lceil n^{1/3}/2\rceil)$ to allow many regular layouts
  and bound computation. Set `min_cells=d` for a minimum width of
  $d(b-a)/G$. The default allows one cell. There is no minimum count.
- Optional acceleration on Linux from this directory is
  `cc -O3 -std=c99 -shared -fPIC runs.c -o _runs.so -lm`. A new Python
  session picks it up automatically. Without it the same recurrence
  runs in NumPy. Run `python3 -m unittest -v` with either configuration.

## What is optimized?

Rescale to [0, 1]. Write $M$ for cumulative empirical mass at the
grid edges (points on internal edges go right), $Q$ for the integrated
pilot and $p=M_j-M_i$. For a final bin of width $d=j-i$ cells, set

$$
 C(i,j) = (G/d)p\{p-2(Q_j-Q_i)\}.
$$

Summing these costs gives squared distance to the pilot up to a fixed
constant. Charge $\lambda=\text{penalty}/n$ per change of width.
Let $D(j,d)$ be the best score ending at $j$ with last width $d$
and $B(j)=\min_d D(j,d)$. Then

$$
 D(j,d) = C(j-d,j)+\min\{D(j-d,d), B(j-d)+\lambda\}.
$$

Set $B(0)=-\lambda$ and impossible states to infinity. Extending the
same width is free. Otherwise pay once and use the best prefix. If the
prefix already ends in that width, the first option is at least as good.
This covers every partition. Both time and space for the search are
$O(G^2)$. Implementations favor an earlier predecessor on numerical ties
(tolerance $10^{-14}$). The selected fit also minimizes the unpenalized
pilot loss among partitions with **at most its realized run count**,
up to rounding. A better fit with no more runs would lower the objective.

## Pilot and scope

Use the linear spline spans in [methods.R](../../../../splines/sim/methods.R)
up to $L=\min(512,\lceil6n^{1/3}\rceil)$, a constant, and reflected
Gaussian smoothers approximated by the first $4L$ cosines with multipliers
$\exp[-(j/s)^2/2]$. The scales $s=2^{-1},2^{-3/4},\ldots$ stop at $L$.
For the cosines only, round to midpoints of $\max(4096,4G,8L+1)$ cells.
Average with weights proportional to $\exp(-n\,\mathrm{CV}/4)$ using
least-squares leave-one-out scores. Integrate over each grid cell, clip
negative averaged masses to zero, and renormalize. Only the partition
depends on the pilot. No heights are smoothed.

This is a finite-sample design inspired by [pilot averaging](../../../notes/pilot-averaging.md)
and the [run budget](../../../notes/pseudo-regular.md). The grid cap, pilot
and price are practical choices. The asymptotic results do not supply
a risk guarantee for these defaults.

## Replication

The [protocol](SPEC.md) records the development choices and the frozen
paired experiment. From this directory run `sh run.sh` with base R,
GCC, Python 3, NumPy, SciPy, pandas 2.1+ and Matplotlib. Set `CORES` to
change the default of four processes. Allow several minutes. The script
prints the directory of temporary samples (about 370 MiB). The two
shared libraries stay local. The public estimator needs neither R nor
pandas nor Matplotlib.

- [samples.R](samples.R) builds the reference fits from the original R
  sources. [reference.c](reference.c) imports the four-family pilot code
  and implements the bin-capped search. [benchmark.py](benchmark.py)
  runs the paired fits and stores draw-level losses, bins and runs in
  [draws.csv.gz](draws.csv.gz).
- [verify.py](verify.py) compares the capped search with exhaustive
  enumeration and checks 180 saved losses by integrating by parts.
  [test_estimator.py](test_estimator.py) tests the penalized search,
  averaging ingredients and public interface.
- `python3 report.py` needs only the saved draws and [law names](laws.txt).
  It produces the [per-law data](by_law.csv) and [summary](overall.csv).
  `python3 comparison.py` redraws the comparison from these two tables.
  `python3 example.py /path/to/temporary/samples` plots the first draw
  of the spike example. [timings.py](timings.py) uses separate samples.

Run `sh followup.sh` for the Legendre follow-up and
`python3 followup_report.py` to summarize its saved draws.
