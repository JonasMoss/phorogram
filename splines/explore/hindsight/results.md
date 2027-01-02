# Hindsight knots for splines in the local model (simulation)

*By an AI agent, not reviewed. Everything is Simulation, except the constants fixed in advance, which are short calculations.*

Model: dY = g dx + dW on [0,T], g of degree s with g^(s)=1. Loss = (|(1-P)g|^2 + |P dW|^2)/T. The unit is the natural length,
which **depends on s**, so losses can be compared across s only as ratios. The two linear cases share one unit.

![loss](loss.png)

## Main numbers

Standard errors in brackets. They include the noise of the mesh and end corrections, not the choice of exponent in the extrapolation (about 0.002).

| | histogram | linear, jumps | quadratic, jumps | linear, continuous |
|:--|--:|--:|--:|--:|
| Method | exact DP | exact DP | exact DP | beam search, **upper bound** |
| Best equal cells fixed in advance | 0.8255 at 0.550 | 0.7704 at 0.308 | 0.7455 at 0.213 | 0.4424 at 0.354 |
| Hindsight constant | 0.2208 (14) | 0.3239 (12) | 0.3813 (14) | 0.288 (2), about 0.285 with a wider search |
| Ratio | 3.74 | 2.38 | 1.96 | 1.54 |
| Same ratio in sample size, power (2s+1)/(2s) | 7.2 | 3.0 | 2.2 | 1.7 |
| Exponent of the excess on a fixed list, r from 16 on | 0.59 (1) | 0.62 (3) | 0.73 (4) | about 1.6, r from 0.5 to 32 |

Fixed in advance: with jumps b r^(-2s) + s r, b = (s!)^2/((2s)!^2 (2s+1)) = 1/12, 1/720, 1/100800. Continuous linear: r^(-4)/720 + r,
because on equal cells the best linear pieces for x^2 already join.

**E(r), knots free in hindsight, number limited**

| linear, r | 0.25 | 0.28 | 0.31 | 0.35 | 0.40 | 0.45 | 0.50 | 0.55 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| jumps | 0.586 | 0.473 | 0.408 | 0.364 | 0.340 | 0.330 | 0.326 | 0.324 |
| continuous, upper bound (0.354 in place of 0.35) | 0.543 | 0.429 | 0.366 | 0.320 | 0.300 | 0.292 | 0.289 | |

Quadratic, jumps: 0.525, 0.445, 0.409, 0.393, 0.385, 0.382 at r = 0.19, 0.21, 0.23, 0.25, 0.27, 0.29. Errors 0.001 to 0.003, more at the left end.

**Equally spaced allowed knots, number free** (errors 0.001 to 0.003, continuous 0.006)

| r | 0.25 | 0.5 | 1 | 2 | 4 | 16 | 64 | 1024 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| histogram | 1.584 | 0.798 | 0.565 | 0.432 | 0.355 | 0.278 | 0.247 | 0.227 |
| linear, jumps | 0.855 | 0.684 | 0.530 | 0.449 | 0.403 | 0.357 | 0.338 | 0.328 |
| quadratic, jumps | 0.788 | 0.639 | 0.527 | 0.471 | 0.437 | 0.404 | 0.391 | 0.385 at 512 |
| linear, continuous | 0.617 | 0.447 | 0.342 | 0.310 | 0.300 | 0.288 | | |

## Check at s=1: passed

E = 0.660, 0.427, 0.297, 0.253, 0.233, 0.225, 0.222 at r = 0.39, 0.53, 0.76, 1, 1.33, 1.7, 2.2, against the known
0.664, 0.425, 0.296, 0.250, 0.231, 0.224, 0.221. The constant is 0.2208 (14) against 0.220. The errors are correlated. The largest gap is 0.003, 2.3 errors, at r=1.

## Findings

1. **Few knots suffice.** With jumps, the loss is within 2 percent of the limit at 0.45 linear cells and about 1 percent at 0.27 quadratic cells.
   That is 1.5 and 1.3 times the best fixed number. For histograms it takes about 3 times.
2. **The exponent.** At s=2 with jumps the local exponent falls from about 0.7 to about 0.5 at r near 1000, as for histograms. This suits the heuristic that the
   loss is rough like Brownian motion in the place of a jump, which gives 1/2. For continuous splines the loss is smoother in a knot (its derivative is rough), which suggests
   3/2. The data at price 0.1 per knot give 1.7, 1.9, 1.5, 1.6, 1.3 for successive doublings from r=0.5. At price 0 the search error hides it.
3. **The number of cells.** At s=1 the free optimum has 2.2, 2.5, 2.9, 3.3, 3.7 cells at mesh 1/64 to 1/1024, with growing steps. At s=2 it has 0.555, 0.570, 0.587, 0.610, 0.621,
   about 0.02 per doubling. At s=3 0.306, 0.313, 0.314, 0.320 to mesh 1/512. Whether s=2 and 3 have a finite limit is **open**. The extra cells are worth almost nothing:
   a price of 0.03 per cell holds the number at 0.50 to 0.51 and adds 0.001 to the loss.
4. **Continuous against jumps, linear.** Equal knots: continuous is better by 0.035 to 0.045. Equal coefficients (1 per knot against 2 per cell), at 0.5: 0.289 against 0.586.
   Knot places counted too (2 against 3), at 0.9: 0.292 against about 0.43.
5. **Close pairs of knots** occur but hardly matter. Number free, mesh 1/64, wider search: 12 percent of the gaps are below 0.1 and 22 percent below 0.5.
   A price of 0.03 per knot leaves 3 percent below 0.5 (mesh 1/16), and the loss rises by only 0.001.

## Method and sensitivity

* *Paths.* T=200, 160 paths (s=3: 120) at mesh 1/64, 40 nested to 1/256 for the curves, 12 nested to 1/1024 (s=3: 1/512). Continuous: 86 paths at mesh 1/16.
  Moments of dW over mesh steps are exact in law. Control variates with known mean cut the error about 3.5 times. Limited numbers come from prices per cell, interpolated with the known slope.
* *Mesh.* Extrapolated with exponent 1/2. For the three constants the part beyond the finest mesh is 0.006, 0.003, 0.003. With exponent 0.7 instead, they rise by 0.002, 0.001, 0.001 (`a3.txt`).
  The curves are extrapolated from 1/256, where the same change adds 0.002 to 0.004.
* *T.* The ends add a/T with a = 0.46 (15), 0.92 (13), 1.30 (15), from T=50 against 200. T=25 gives a = 0.41, 1.00, 1.37. This is subtracted, 0.002 to 0.007 at T=200.
* *Beam search* (`cont.cpp`). An exact state (stiffness, noise load, bias load) at the last knot, K=40 states kept at each mesh point. Every value is the loss of a real knot set. Checked against dense
  least squares on one path, and against all subsets on 150 tiny problems (excess 0.00002 at K=320). Main runs: K=160 lowers loss plus price by 0.0025 at price 0, 0.0007 at 0.1, 0.0001 at 1. K=640 lowers it by
  0.0005 more, or less. The continuous values have no mesh extrapolation. Finer meshes give 0.001 less. No lower bound was computed, so the true constant may be lower.

## Files

`disc.cpp` (exact DP), `cont.cpp` (beam), `cv.cpp` (control variates), `check.py`. `run.sh` to `run4.sh` make the data, `c_gridp.txt` is `./cont 32 .5 200 1 8 7 80 4 .1 .1`.
`final.py` makes `results.txt` and `loss.png`, `a3.py` exponents and extrapolation, `a4.py` beam width, `analyze.py` and `a2.py` meshes.
The last run of continuous paths was stopped after 36 of 100 planned, to save time.
