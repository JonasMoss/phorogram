# The homogeneous gap after the fractional sweep

[The 60-triangle risk test](tessellation.md) addresses the entire low-penalty focus region in one statistical comparison.

Update. The [noise-response argument](noise-response.md) further sharpens the exterior cutoffs reported below.

The target is $R(\delta,\lambda)>r_*=3/(2\sqrt[3]6)$ uniformly in both
parameters. This remains open. Three advances narrow the problem.

* [Adjacent merges](gap-analytic.md) give a deterministic price bound.
  The exterior paper proofs leave only $5\cdot10^{-7}<\delta<3.156$
  and $0\le\lambda<15.717$.
* [Charging both edges at a cut](gap-audit.md) allows stronger fractional
  comparisons with the same dynamic program. The [original pilot](fractional-gap.md)
  used a separate bound on each edge.
* [The statistical test](gap-certification.md) controls a continuum of
  barycentric weights under ideal sampling. It does not certify these runs.

## Independent evaluation of the tuning rule

We reran the 60 focus triangles of [the finite reduction](homogeneous-gap.md)
with $1.6\le t\le2.5$, $0\le\lambda\le1$ and $t=\delta^{3/2}$.
The upper boundary in $(t,\lambda/t)$ is the polygonal chord, which covers
the specified range. Each path is shared across vertices and tilts. Each
triangle uses one tilt at all its vertices. We selected the tilt maximising
the minimum of the estimated chord quadratic divided by $q$ on 96 design
paths, then fixed those choices for 192 holdout paths with distinct seeds.
Both sets use $T=128$, $K=14$ and $h=1/64$.

Each entry below is the smallest estimated margin across the 60 triangles
on the holdout, in units of the original chord test after division by $q$.
At a specific point multiply the margin by $t^{1/3}$ to express excess over
$r_*$ in risk units. The two columns use the same raw scores and differ
in the endpoint allowance. Both retain the older cubic allowance.

| Tilt | One edge | Better of one and two edges |
|---|---:|---:|
| 1 | 0.014651 | 0.014651 |
| 0.85 | 0.020558 | 0.020558 |
| 0.80 | 0.022068 | 0.022070 |
| 0.75 | −0.021437 | 0.023426 |
| 0.70 | −1.128849 | −0.133300 |
| Per triangle | 0.022707 | 0.024486 |

Both selected rules improved all 60 estimated minima relative to $q=1$.
The one-edge rule chose 0.75 on 33 triangles and 0.80 on 27.
The improved rule chose 0.70 on 37 and 0.75 on 23. Its worst estimated
point was near $(t,\lambda)=(2.130,0.254)$ with pointwise standard error
0.00428. This error does not account for searching over the triangle or
the 60 triangles. Large negative entries indicate loose error allowances.

The least entry across all 60 selected mean matrices for the improved rule
was 0.02099. Positive exact entries would be sufficient since $w_iw_j$
are nonnegative and sum to one. Thus it may suffice to bound six scalar
expectations per triangle. The diagnostic log statistic optimised separately
on the holdout for the improved allowance was only 0.281 against 10.309.
A stronger estimated margin need not yield a stronger statistical test,
which uses raw margins multiplied back by $q$. Neither this experiment nor
the larger [earlier sweep](homogeneous-gap.md) proves strictness.

## Reproduction

From `oracle/sim/homogeneous` with g++, Python 3.10+ and NumPy, run

```sh
g++ -O3 -march=native -fopenmp -std=c++17 fractional.cpp -o /tmp/ft
export OMP_NUM_THREADS=4
/tmp/ft 713420 96 > /tmp/design.csv
/tmp/ft 827150 192 > /tmp/holdout.csv
python3 fractional.py /tmp/design.csv /tmp/holdout.csv
OPENBLAS_NUM_THREADS=1 python3 check-fractional.py /tmp/holdout.csv
python3 confidence.py /tmp/holdout.csv > /tmp/diag.csv
python3 confidence.py /tmp/holdout.csv --two > /tmp/diag2.csv
python3 check-exclusions.py
```

The [one-edge](../sim/homogeneous/fractional.csv) and
[two-edge](../sim/homogeneous/fractional-two.csv) reports contain all
fixed-tilt minima and the selected location. The lattice check independently
evaluates the tangent formula on 5,151 points per triangle per tilt and
checks the reported location for each selected tilt. The original program
at $q=1$ agreed within $5\times10^{-13}$ on the first two design paths.
