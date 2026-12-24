# Which families should compete in the cross-validation?

*By an AI agent. The empirical check of [issue 6](https://github.com/JonasMoss/phorogram/issues/6). Simulations only. The theorem is in [pooled-pilot-sharp.md](../../notes/pooled-pilot-sharp.md).*

**Rule.** One leave-one-out least squares score chooses among all families and levels in the pool. Then take the histogram with edges on a grid that is closest to the chosen estimate.

**Setup.** Families as in the Lean theorems: linear splines, cosine series, Legendre series, regular histograms, reflected Gaussian kernel, Bernstein mixtures. Levels $1,2,4,\dots,2^{\mathrm{top}(n)+b}$ with $2^{\mathrm{top}(n)}\le n^{1/3}$, and the theorem's grid $G=(\mathrm{top}(n)+b+1)2^{\mathrm{top}(n)+b}$. Standard is $b=1$. `five` is without Legendre, `six` is all. `allcos+allgauss` has every cosine order up to $4n^{1/3}$ and Gaussian bandwidths from $1/4$ to $1/(8n^{1/3})$ in steps of $2^{1/4}$.

Eight densities, seven of them not periodic. Seven have a random parameter and one, the wave, a random phase, drawn anew for every sample. For the bumps, the tent, the step and the waves it moves the feature. All rules see the same samples: 400, 200 and 60 per density for $n=500,4000,32000$.

**Entries:** mean loss divided by the mean loss of the oracle that knows $f$ (4096 or 8192 grid cells), geometric mean over the densities. In the first table standard errors are at most 0.08 at $n=500$ and 0.045 for larger $n$. All tables, with standard errors, worst cases and single densities: [report.txt](report.txt).

## Results

| Pool ($b=1$, grid $4G$) | $n=500$ | $4000$ | $32000$ | worst loss against the best single family, $n=500$ / $4000$ / $32000$ |
|---|---:|---:|---:|---:|
| spline | 6.92 | 3.51 | 2.23 | 5.07 / 7.37 / 1.70 |
| cosine | 6.60 | 2.81 | 2.14 | 5.41 / 2.04 / 1.88 |
| Gaussian | 3.90 | 2.43 | 2.13 | 1.75 / 1.68 / 1.61 |
| spline, regular | 6.12 | 3.53 | 2.23 | 3.92 / 6.90 / 1.70 |
| spline, Gaussian | 3.86 | 2.37 | 2.07 | 1.63 / 1.43 / 1.38 |
| spline, cosine, Legendre | 5.75 | 2.42 | 1.88 | 4.56 / 1.69 / 1.14 |
| spline, cosine, Legendre, Gaussian | 3.74 | 2.27 | 1.90 | 1.60 / 1.11 / 1.16 |
| five | 3.76 | 2.39 | 1.98 | 1.49 / 1.33 / 1.20 |
| six | 3.65 | 2.30 | 1.91 | 1.33 / 1.16 / 1.15 |
| `allcos+allgauss` | 3.52 | 2.56 | 2.16 | 2.06 / 1.91 / 1.81 |
| best histogram on the grid | 1.61 | 1.44 | 1.38 | |

1. **Pooling does what it should.** No single family is good for all densities. The pool of six is never more than a third worse than the best family for the density at hand.
2. **Four families are enough: splines, cosines, Legendre polynomials and the Gaussian kernel.** For $n\ge4000$ they do as well as all six, in a third of the time. At $n=500$ they are about 2% worse. This pool was chosen after the first run and confirmed on new samples (3.83, 2.30, 1.85 against 3.75, 2.32, 1.84 for all six).
   The smallest good pool is splines and the Gaussian kernel. It equals the pool of five at $n=4000$ and is about 4% worse at $n=32000$.
3. **Splines and regular histograms are not a good pool,** though the theorem holds for it. The regular histogram is a poor estimate for smooth densities and hardly ever the choice when anything else is allowed.
4. **The grid matters more than the pool.** At $n=4000$, pool of five:

   | $G$ | 20 | 40 | 80 (theorem) | 160 | 320 | 1280 |
   |---|---:|---:|---:|---:|---:|---:|
   | pool of five | 8.86 | 4.56 | 3.24 | 2.69 | 2.39 | 2.10 |
   | best histogram on the grid | 8.14 | 3.72 | 2.35 | 1.77 | 1.44 | 1.12 |

   The theorem's grid is fine enough in the limit but costs a factor 2 to 3 at these sizes.
5. **The largest level matters for small samples.** With $b=0$ the losses at $n=500$ nearly double, since a narrow bump cannot be seen. $b=2$ helps the series and splines at $n=500$ and does little at $n=4000$. Levels between the powers of two change little.

**Time** in milliseconds, one core, sums computed directly:

| | $n=500$ | 4000 | 32000 | 256000 |
|---|---:|---:|---:|---:|
| splines, all levels | 0.01 | 0.07 | 0.7 | 7 |
| cosines | 0.02 | 0.13 | 1.9 | 31 |
| Legendre | 0.01 | 0.08 | 1.4 | 26 |
| Gaussian | 0.1 | 1.4 | 22 | 331 |
| Bernstein | 0.3 | 3.6 | 54 | 787 |
| fit on the theorem's grid | 0.004 | 0.02 | 0.1 | 0.7 |
| fit on a grid 16 times finer | 0.5 | 3.0 | 17 | 91 |

Bernstein mixtures take most of the time of the pool of five. A finer grid costs little.

**The example of the issue** with 400 new samples and a separate program: mean losses of the pool of five are 0.0493, 0.0578, 0.0575 for shifts $0,\frac1{32},\frac1{16}$, against 0.0492, 0.0571, 0.0573 before.

**A choice for practice:** splines, cosines, Legendre polynomials and the Gaussian kernel, $b=1$ (for $n$ of a few hundred $b=2$), and a grid 16 times as fine as the theorem's. At $n=4000$ this has 1.97 times the oracle's loss, against 2.00 for all six and 2.10 for the pool of five. The constant is the oracle's in the limit for every such pool and every $G$ with $G/n^{1/3}\to\infty$ (`six_sharp` in [AnySeries.lean](../../lean/SharpRisk/AnySeries.lean)).

## Checks

`./pools check` compares each score with the sum over all pairs for a sample of 40 (largest difference $2\cdot10^{-8}$) and the fit with all 512 partitions of ten cells.

## Files

`run.sh` runs everything in about two minutes on four cores. `pools.c` is the program, `run.sh confirm` draws the new samples in `confirm.csv.gz`. `pools.csv.gz` has the score, level and loss of every family on every sample, so that any other pool can be compared. `shift.csv.gz` is the example of the issue, `time.csv` the times, `report.R` makes `report.txt`.
