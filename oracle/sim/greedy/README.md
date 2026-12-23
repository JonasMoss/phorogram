# Greedy empirical histograms

See the [research note](../../notes/greedy-bins.md) for interpretation. The new work is independent of the upstream sequential code. Run in this directory. The practical fitter requires only NumPy.

```python
from practical import fit
edges, heights = fit(x, budget=0.05)  # compact
edges, heights = fit(x, budget=0, method="split")  # no dynamic programming
edges, heights = fit(x, budget=0, method="split_move")
edges, heights = fit(x, budget=0, method="exact_grid")  # pilot64
```

Input is a univariate sample on [0,1]. Bins include their left endpoints. The last bin also includes 1. Heights give exactly the empirical masses divided by width. The budget is relative to the loss against the spline pilot before compression. The fit is exploratory.

## Redrawing greedy bins

See [the results and optimality check](../../notes/greedy-redraw.md). The sample-only fitter uses the same spline pilot and fine grid as above. It does no compression.

```python
from redraw import fit
edges, heights = fit(x, method="span", k=8)      # each bin crosses at most seven old cuts
edges, heights = fit(x, method="verified", k=8)  # check full-grid optimality, retry if needed
```

Run the checks and reproduce the paired experiment with NumPy and pandas.

```sh
export OPENBLAS_NUM_THREADS=1
python check_redraw.py
out=$(mktemp -d)
for name in linear beta cusp wave spike uniform; do
    python redraw_risk.py "$name" 100 > "$out/rd_$name.csv"
done
python summarize_redraw.py "$out" > redraw_results.csv
python bench_redraw.py > redraw_timing.csv
```

## Reproduce both tables and the figure

Requires g++ with OpenMP, Python 3, NumPy, pandas and Matplotlib.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=4
out=$(mktemp -d)
g++ -O3 -std=c++17 -fopenmp affine.cpp -o "$out/affine"
for row in '1000 1000' '10000 400' '100000 160' '1000000 24'; do
    set -- $row
    "$out/affine" "$1" "$2" 731 > "$out/a$1.csv"
done
GREEDY_DUMP=1 "$out/affine" 100000 1 731 2>"$out/knots.csv"
python picture.py "$out/knots.csv"
python check.py
g++ -O2 -std=c++17 check_cuts.cpp -o "$out/check_cuts" && "$out/check_cuts"
for density in linear beta cusp wave; do
    for n in 1000 10000 100000; do
        python experiment.py "$density" "$n" 150
    done > "$out/$density.csv"
done
python summarize.py "$out"
```

The two studies have separate random streams. Within each study all rules share the same sample in each replicate. Standard errors for ratios use paired differences via the delta method. Width and loss shares are ratios of totals.

- In affine.csv, split uses unrestricted recursive splitting with the true target. stop halts on parents of at most 0.5 natural length. stop_move sweeps those cuts once and splits again with early stopping. grid8 and grid32 are exact grid optimizations. grid8_move adds a sweep and early splitting. The suffix _split continues to exhaustion. k is the normalized count. short covers lengths below 0.1 and long covers lengths above 0.5. approx is the within-bin constant approximation part of loss, computed as the sum of cubed widths divided by 12 and normalized like loss.
- In practical.csv, truth64 is the fine-grid oracle. pilot64 and pilot8 optimize on fine and coarse grids against the same estimated spline. split and split_move operate on the fine grid, starting with one bin. hybrid moves coarse cuts then splits. compact compresses hybrid at a 5% pilot budget. equalCV selects an equal-width count by leave-one-out least squares among up to 32 choices. fixed_loss minimizes the exact expected risk over all deterministic equal-width counts using knowledge of the density. vs_fixed is relative to this latter benchmark. All risks in this table are unscaled.

## Brownian phase and mesh experiment

See [greedy risk](../../notes/greedy-risk.md). The output table is brownian.csv. Phase 8 doubles the base length. Phase mean excludes this duplicate phase.

```sh
out=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -O3 -std=c++17 check_phase.cpp -o "$out/check_phase" && "$out/check_phase"
g++ -O3 -march=native -fopenmp -std=c++17 phase.cpp -o "$out/tree"
"$out/tree" 4096 32 800 91365 > "$out/short.csv"
"$out/tree" 4096 128 1000 65312 > "$out/medium.csv"
"$out/tree" 64 512 3600 8392 > "$out/long.csv"
python phase_summary.py "$out/short.csv" "$out/medium.csv" "$out/long.csv" > brownian.csv
```

## Paired test of log-periodic variation

See [the experiment and midpoint comparison](../../notes/greedy-period.md). The main experiment uses overlapping Brownian paths with a randomly shifted set of eight phases. The independent nested check also varies mesh resolution within a replicate. The summary includes coefficients, Monte Carlo SEs, a joint two-sided Wald p-value, and a conservative 95% amplitude ceiling at each fixed design. The improvement column divides the estimated RMS coefficient SE for independent paths at each phase by the paired RMS SE. The midpoint calculation uses mpmath.

```sh
out=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -O3 -march=native -std=c++17 check_harmonics.cpp -o "$out/test" && "$out/test"
g++ -O3 -march=native -std=c++17 -fopenmp harmonics.cpp -o "$out/harm"
g++ -O3 -march=native -std=c++17 -fopenmp nested.cpp -o "$out/nested"
"$out/harm" 32 512 16000 19129 > "$out/h32_512.csv"
"$out/harm" 128 256 7000 70163 > "$out/h128_256.csv"
"$out/harm" 64 1024 18000 96127 > "$out/h64_1024.csv"
"$out/nested" 256 3000 54093 > "$out/hnested.csv"
python analyze_harmonics.py "$out" > harmonics.csv
python midpoint.py
```

Run `python harmonic_plot.py` after the summary to regenerate harmonics.png (requires Matplotlib).

## Approximation weight intervention

See [the cancellation note](../../notes/greedy-cancellation.md). The two studies have independent seeds. Within a study all mesh and weight comparisons use the same paths. In tilt.csv, baseline is the ordinary greedy fit, change is the difference from baseline at the specified weight, and slope is the central difference about 1 with the indicated half-width. Imbalance is (mass − 2 bias)/3. Each SE is across independent pathwise quantities.

```sh
out=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -std=c++17 -O3 -march=native check_tilt.cpp -o "$out/check" && "$out/check"
g++ -std=c++17 -O3 -march=native -fopenmp tilt.cpp -o "$out/tilt"
env -u CONFIRM_TILT "$out/tilt" 4096 64 900 82091 > "$out/initial.csv"
CONFIRM_TILT=1 "$out/tilt" 1024 256 3000 39112 > "$out/confirm.csv"
python analyze_tilt.py "$out/initial.csv" "$out/confirm.csv" > tilt.csv
```

## Refinements and redrawing blocks

See [the stopping theorem and experiment](../../notes/greedy-refinement.md). The last five pairs of columns of blocks.csv give ratios of mean gains to the mean optimization gap and their paired Monte Carlo SEs. pair, four and eight correspond to maximum group sizes 2, 4 and 8. add_events counts replicates with improvement above 1e-10 in loss (per unit length for Brownian data). Negligible values of order floating-point roundoff are retained. size is cells per unit for Brownian rows and sample size otherwise. All pilot scores use the fitted pilot as target.

```sh
out=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1
g++ -O3 -march=native -std=c++17 -shared -fPIC blocks.cpp -o "$out/blocks.so"
python check_blocks.py "$out/blocks.so"
for d in linear beta cusp wave brownian; do
    python blocks.py "$out/blocks.so" "$d" > "$out/b_$d.csv"
done
python report_blocks.py "$out" > blocks.csv
```
