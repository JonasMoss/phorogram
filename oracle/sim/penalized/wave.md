# Why the wave is difficult

[wave.py](wave.py) draws 100 fresh samples per size from
$1+0.8\cos(4\pi x)$ with budget multiplier one. All comparisons within
a row use the same observations. Losses are integrated exactly for the
returned pieces and scaled by $n^{2/3}$. TV is off. The width rule uses
factor 1.5. Build and export both executables as in [README](README.md),
then run `python3 wave.py` and `python3 plot_wave.py` (NumPy and Matplotlib).

## Hold the menu fixed

At 4,096 observations, keep the 64-cell grid, cap 16 and maximum width
6 cells. Change just the number of independent affine trends. All 200
fits use 16 bins. The four-block fit wins on 100 of 100 pairs, by mean
2.189 scaled loss units (paired SE 0.075). This diagnostic uses the
width solver directly without a regular fallback.

![Mean histograms on identical samples](wave.png)

| Trend blocks | Mean loss | Loss of mean fit | Variation around mean | Mean jump magnitude at steepest points in mean fit |
|---:|---:|---:|---:|---:|
| 4 | 4.486 | 0.938 | 3.548 | 0.099 |
| 8 | 6.675 | 3.848 | 2.827 | 0.672 |

These are empirical bias and variance components with denominator 100.
The last column averages absolute left-right changes in [the mean fits](wave_means.csv)
at 1/8, 3/8, 5/8 and 7/8. The jump of the true density is zero.
Each new block can reset its intercept and slope without any residual
cost for a jump at its boundary. Eight blocks put these extra boundaries
at the inflection points. A broad step on either side can flatten the
estimated slope while the jump carries the change. This distortion
survives averaging. The four-block boundaries are at extrema instead.
Four blocks are especially well aligned here. This is an exploratory
comparison, not a recommendation to fix the resolution at four.

## Separate available partitions from selection

For each sample the menu oracle chooses empirical heights on the admissible
partition with smallest true loss. The grid oracle has the same cap but
no pins or width limit. The original menu includes the regular fallback
when pins do not fit. No width guard triggered.

| n | Grid oracle | Original menu oracle | Original fit | Width menu oracle | Width fit |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 2.760 | 5.624 | 5.763 | 2.841 | 3.966 |
| 4,096 | 3.264 | 4.710 | 5.081 | 3.532 | 5.322 |
| 32,768 | 3.408 | 5.134 | 5.134 | 3.930 | 5.630 |

At 4,096 the selector picked four blocks 53 times and eight 47 times.
For four blocks the width fit averaged 3.968 versus 4.944 originally.
For eight it averaged 6.849 versus 5.235. These are conditional groups,
which motivated the controlled comparison above.

At 32,768 all samples used 16 blocks. The width fit cut the residual
from 3.208 to 2.190 while the squared error in the blockwise slope
components grew from 1.381 to 2.682. The mean loss increased by 0.496
(paired SE 0.046). Rotating the same samples and density by half a block
modulo one still gave an increase of 0.366 (SE 0.049). Alignment alone
does not explain the whole effect.

[Raw diagnostics](wave.csv) use the selected effective trend space for
all projection comparisons on a sample, even for the fixed alternatives.
The two exact decompositions are loss = approx + counts (within-bin
approximation and squared count errors) and loss = mean_error +
slope_error + remainder (orthogonal error components). The residual is
the squared norm outside the trend space of the histogram itself.
It differs from the remainder, which uses histogram minus truth.
