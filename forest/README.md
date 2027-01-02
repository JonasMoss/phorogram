# Forests of histograms

[Forests of irregular histograms](notes/forests.md) starts with a recipe for $O(n^{-4/5})$ mean integrated squared error on all of $[0,1]$ for $H^2$ densities. The opening recipe fixes the cuts in advance and uses one sample for every tree.

* [Equivalent kernels](notes/forests.md#a-which-kernels-can-a-random-grid-give) include shifted grids, Poisson cuts and alternating gaps.
* The [asymmetric kernels section](notes/forests.md#g-can-we-match-asymmetric-kernels) explains the limits of ordinary bins and gives a density estimator that matches the beta kernel by moving counts to a second grid.
* [Variable widths](notes/forests.md#b-narrow-bins-at-the-ends) remove the leading boundary error. [How many trees?](notes/forests.md#c-how-many-trees) compares independent draws with evenly spaced shifts.
* [The best blind forest](notes/forests.md#d-the-best-blind-forest) gives rate lower bounds and a sharp constant under a slope condition. A [pilot](notes/forests.md#learning-the-widths-from-a-pilot) can learn the width profile and still use the full sample for the bin counts. The [oracle project](../oracle/entries/oracle-loss.md) studies one histogram.
* [Optimal widths](notes/forests.md#e-optimal-widths-and-the-gain-over-ash) give the width equation, endpoint powers and risk savings over tuned ASH at three sample sizes.
* [Learning the widths](notes/forests.md#f-how-much-of-the-gain-can-we-learn) compares three pilots, cross-validation, ASH and the oracle on eight densities. The [paired simulation summaries](sim/recovery.csv) include Monte Carlo standard errors.
* [Data-dependent splits](notes/forests.md#theorem-3-with-enough-choice-there-is-no-forest) can make the trees agree in the Brownian model.

Proofs on paper and simulations by AI agents. Only Theorems 1–4 have been independently refereed by AI agents. No human has read the added results. Nothing here is in Lean.

## Handoff

Start with [the answer](notes/forests.md#the-answer). We asked how much averaging irregular histograms can improve on tuned averaged shifted histograms (ASH). Sections A–D cover kernels, boundary bias, tree counts and the best risk when cuts are fixed before sampling. E uses the true density to choose widths. F tests what survives when we estimate them. G separates ordinary histograms from a construction that moves counts between grids to match beta kernels.

**Where to resume.** The practical pilot in F differs from the two-pilot proof in D. It recovered most of the oracle gain on the ramp but missed the off-grid ripple at 10,000 observations. Use that case to test safeguards against oversmoothing. The new paper arguments in A–E and G still need independent review.

**After a fresh checkout**, run the following from the repository root with Python 3, NumPy 2 and SciPy. The [saved results](sim/recovery.csv) include seeds and paired uncertainty for 8 densities, 3 sample sizes and 10 methods. The simulation regenerates its samples from the seeds. No local data files are needed.

```sh
python3 oracle/check_entries.py
python3 forest/sim/recovery.py --check
python3 forest/sim/asymmetric.py
```

## Reproduce the calculations

Run from this directory. [widths.py](sim/widths.py) solves for the profiles and compares tuned risks using NumPy and SciPy. Add `--refine` for the finer check or `--figure` to redraw the width plot with Matplotlib.

[asymmetric.py](sim/asymmetric.py) computes the mean over all trees for the beta construction with NumPy and SciPy. From `forest/sim`, use `from asymmetric import fit` and `edges, heights = fit(sample, m=64, J=8)`. Here `1/m` is Chen's smoothing parameter, `J` counts fractional shifts and `m*J` is the number of output cells. For ordinary bin counts with the two endpoint rows matched in expectation, use `endpoint_grid(m, rng)` from the same module as the bin edges with a NumPy random generator. Add `--figure` to the command below to redraw the kernel comparison with Matplotlib.

[learn.py](sim/learn.py) fits the data-driven version with NumPy 2 and SciPy. From `forest/sim`, use `from learn import fit` and `edges, heights = fit(sample)`. For the same pilot tuning ordinary ASH, use `fit(sample, method="ash")`. [recovery.py](sim/recovery.py) runs the paired comparison. Its default is 768 repetitions per density and sample size. Use `--reps 8` for a quick run and `--jobs` to change the number of workers.

The [finite-sample check](notes/forests.md#finite-sample-check) uses Python 3 with NumPy. In [irregular.py](sim/irregular.py), `edges, heights = fit(sample)` computes the opening recipe. Use `edges, heights = fit_poisson(sample, seed=1)` for independent random cuts with the same leading local second moment. Each height applies between two successive edges.

```
python3 sim/asymmetric.py                                  # beta rows, boundary errors and ramp risk
python3 sim/recovery.py --check                            # verify fits, scores, sample ranks and target CDFs
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 sim/recovery.py --output sim/recovery.csv
python3 sim/recovery.py --figure                           # redraw from the CSV with Matplotlib
python3 sim/widths.py                                       # optimal profiles, constants and finite-sample gains
python3 sim/irregular.py                                    # exact bin overlaps, ramp and Beta(2,2)
g++ -O3 -march=native -std=c++17 sim/forest.cpp -o forest     # local model on [0,L]
./forest 512 8 12 3 40 1 4 16 64 256 0                        # L=512, mesh 1/8, 12 paths, seed 3, 40 trees, then the numbers of cuts M (0 = all)
g++ -O3 -march=native -std=c++17 sim/samples.cpp -o samples   # samples from f=2x on [0,1]
./samples 10000 60 100 1 -1 1 4 16 64 256 0                   # n, repetitions, trees, seed, then M (-1 = Poisson cuts)
g++ -O3 -march=native -std=c++17 sim/kernel.cpp -o kernel     # constants of the parking kernel
./kernel 200000 1
g++ -O3 -march=native -std=c++17 sim/long.cpp -o long       # long intervals, fixed M
./long 16 64 512 32 12 700 82                                 # M, s, L/s, mesh s/32, paths, trees, seed
```

`sim/forest.csv` lists runs with $L=32$ (two jobs, 100 and 60 paths), 128 (40), 512 (12), 2048 (4) and 4096 (3). `sim/samples.csv` has 60 samples for $n=10^4$, and 4 to 25 for $n=10^6$. Both list the cost of infinitely many trees, estimated without bias from the cost $R_1$ of one tree and $R_B$ of $B$ trees as $(BR_B-R_1)/(B-1)$.
