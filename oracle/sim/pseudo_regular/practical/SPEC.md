# Frozen paired comparison

The candidate is `fit(x)` at commit 8129ed6, including the price 0.1/n,
temperature 4 and grid defaults. It was developed on the **second**
budget catalogue using seed 37025 and up to 45 draws per law and size.
We explored cosine filters, linear splines, reflected Gaussians, averaging
temperatures, search grids and prices. The price trades a few percent of
estimated loss against the number of width changes. This benchmark uses
independent draws and different laws. The difficult catalogue is public
and has been used on other estimators in this repository. A plumbing
check at two draws and seed 7810 finished before freezing. Its loss
tables were left unread.

## Primary comparisons

Use all 16 densities of [budget3](../../budget3/SPEC.md), equally weighted.
Generate 500 paired samples per density at each of 100, 500 and 2000
observations. In R seed with 541923 + 100000 times the law number + n.
The four additional controls are uniform, 2x, 3x² and the discontinuous
RMG16 from [methods.R](../../../../splines/sim/methods.R). Report these
separately. Use empirical integrated squared errors against the generating
density, with exact control primitives and a 32768-cell Simpson table on
smooth laws, as detailed in [samples.R](samples.R). No true density
information goes into any fit.

Compare by geometric mean of **within-law ratios of mean ISE**,
candidate in the numerator. Report by n, including individual laws,
wins, worst case, absolute MISE, arithmetic mean across laws, mean bin
and run counts. Use paired delta-method 95% Monte Carlo intervals for
the geometric means. These describe repeated sampling with laws fixed.
No simultaneous coverage, formal pass criterion or oracle comparison.

1. How much error and complexity compared with spline procedures?
   Use `spline`, an unrestricted empirical histogram closest to the
   positive CV linear spline on the candidate grid, and `pool`, the
   [recommended four-family rule](../../pools/README.md) with b=2
   through 500, b=1 at 2000, and its own 16-fold fine grid. Also score
   two smooth fits directly, the CV spline and the
   [sliding linear spline](../../../../splines/notes/spline-study.md).
2. How much does a run buy? After seeing the candidate's realized r
   runs, fit the best empirical histogram of at most r bins to the
   **same pilot on the same grid**. This is a matched adaptive budget,
   not a common number of heights, equal encoding cost or fixed cap.
   Also report `free`, which removes all run charges with that pilot.

## Other comparisons

- `compact` prices changes at 0.3/n. `spline_runs` applies 0.1/n to
  the CV spline alone on the same grid.
- `budget` uses the historical spline, floor(cube root of n) **bins**
  at most and 128 cells. Compare with caution given the different cap.
- `quarter` uses quarter_hist on unit support. `regular` is the regular
  penalized likelihood histogram returned as br by select_models.
- Histograms have empirical counts. Count width changes plus one, even
  where heights are equal. Smooth splines have no bin/run entries.

Run `sh run.sh` from this directory with GCC, base R, Python, NumPy and
SciPy. Temporary files include the samples and reference outputs.
