# Trees grown and then pruned, as in CART

*By an AI agent. Simulation only.* The tree sees only the data: cut each bin where the empirical gain $T^2/(pql)$ is largest, go on until the bins are tiny, then prune. Pictures for [the note on CART](../../notes/cart.md): `pictures/cart.py`. For the [note on raw trees](../../notes/raw-trees.md), which stops from the top instead.

```
g++ -O3 -march=native -std=c++17 cart.cpp -o cart
./cart 64 64 400 11 low mid cand:4 half all:16 all:80     # mesh 1/64, L=64, 400 paths, seed 11
g++ -O3 -march=native -std=c++17 samples.cpp -o samples
./samples 0 10000 200 5 5                                 # f=2x, n=10^4, 200 samples, seed 5, at least 5 observations in a bin
```

`selection.cpp` is for the table in [why trees fail when they choose cuts from the data](../../notes/why-cart-fails.md). `theory.cpp` and `critical.py` are separate code for the numbers in [the note with the proofs](../../notes/grow-and-prune.md).

`model.csv` and `samples.csv` have everything. Rows with the same mesh and $L$ in one job use the same paths. All methods are explained at the top of the two files.

## Local model

Loss per unit of length, middle half, mesh $1/64$, $L=64$, 400 paths. Standard errors 0.007 to 0.02 (0.11 for one candidate, stopped). $\delta$ is the least length of a bin. `Best subtree` knows $f$ and the noise, so no way to prune this tree does better on average. The next two columns have the best $\lambda$ in brackets.

| Cuts | Best subtree, $f$ known | Pruned with penalty $\lambda$ per bin | Stopped at $\lambda$ |
|:--|--:|--:|--:|
| midpoint | 0.73 | 1.42 (5) | 1.25 (3) |
| 1 random candidate | 0.90 | 1.60 (5) | 1.98 (2) |
| 2 candidates | 0.86 | 1.59 (6) | 1.54 (4) |
| 4 candidates | 0.87 | 1.59 (6) | 1.51 (5) |
| 16 candidates | 0.95 | 1.70 (7) | 1.60 (6) |
| all cuts in the middle half | 0.89 | 1.79 (8) | 1.66 (5) |
| all cuts, $\delta=1/64$ | 1.30 | 2.03 (10) | 2.01 (10) |
| all cuts, $\delta=1/4$ | 1.08 | 1.91 (8) | 1.85 (7) |
| all cuts, $\delta=1$ | 0.89 | 1.54 (4) | 1.51 (3) |
| all cuts, $\delta=1.75$ | 0.98 | 1.10 (0) | 1.10 (0) |
| lowest point (string) | 0.66 | 0.67 (0) | 0.67 (0) |

Best partition on the same mesh: 0.245 (0.234 on mesh $1/256$, the limit is 0.220).

* **Checks.** The string has 0.669 (0.007), 0.660 (0.013) on mesh $1/256$, 0.661 (0.006) for $L=256$, against 0.664. The best midpoint subtree has 0.728 (0.009), 0.719 (0.008) and 0.726 (0.008) for $L=64$, 90.5 and 256, against the exact mean 0.7217 for halving. One candidate has 0.902 (0.009) against 0.898.
* **No limit for all cuts.** The best subtree gets worse as the mesh gets finer: 1.10, 1.20, 1.30, 1.47 (0.03) for mesh $1/16$, $1/32$, $1/64$, $1/256$, and 1.64 (0.05) for $1/1024$ with $L=32$. Cuts in the middle half only: 0.89, 0.90, 0.92 (0.04) for $1/64$, $1/256$, $1/1024$, so stable.
* **Length.** $L=64$, 90.5 and 256 agree within about two standard errors for the best subtrees. The penalized rules differ by up to 0.08.

**Bad cuts or the tree?** The fully grown tree has nearly every point as a cut, so the best histogram on *any* subset of its cuts is just the best partition. A fair comparison needs equally many cuts. Prune with $\lambda$ until 1.25 cuts per length are left (as many as the string has, interpolated in $\lambda$), then use $f$ and the noise to choose among them:

| Cuts | Any subset | Subtree |
|:--|--:|--:|
| string | 0.60 | 0.66 |
| midpoint | 0.88 | 0.97 |
| 4 candidates | 0.92 | 1.09 |
| middle half | 0.97 | 1.10 |
| all, $\delta=1/64$ | 0.98 | 1.37 |
| all, $\delta=1/4$ | 0.71 | 1.11 |
| all, $\delta=1/2$ | 0.58 | 0.98 |

## Samples

$n^{2/3}$ times the loss, divided by $\int(f|f'|)^{2/3}$, at least 5 observations in a bin. The penalty is $\lambda$ times the height of the bin over $n$, or classical: the same for every bin. $\lambda$ is chosen by 10-fold cross-validation. Standard errors at most 0.045.

| $n$, density | Best partition | Best subtree | Pruned, height, CV | Pruned, classical, CV | Stopped, height, CV |
|:--|--:|--:|--:|--:|--:|
| $10^4$, $f=2x$ | 0.23 | 1.25 | 2.10 | 2.50 | 2.07 |
| $10^4$, one peak | 0.23 | 1.16 | 1.86 | 2.42 | 1.86 |
| $10^4$, two peaks | 0.24 | 1.11 | 1.83 | 2.27 | 1.81 |
| $10^5$, $f=2x$ | 0.25 | 1.26 | 2.09 | 2.57 | 2.05 |
| $10^5$, one peak | 0.24 | 1.19 | 1.92 | 2.37 | 1.89 |
| $10^5$, two peaks | 0.26 | 1.14 | 1.87 | 2.32 | 1.80 |

* Cross-validation costs 0.03 to 0.13 against the best fixed $\lambda$ here. The rest of the loss comes from the tree and the penalty.
* At least $\frac12n^{2/3}$ observations in a bin (the only other value tried) does not help: the best subtree gets worse (1.44 to 1.88) and the rules with the height penalty get worse too, for the larger $n$ clearly. With the classical penalty the change is small. This is a bound on the count, not on the length as in the table for the model.

## Whole intervals at the equal-bin scale

[The block comparison](../../notes/cart-blocks.md) uses one unit of length
$2\sqrt[3]6$ for reporting costs. Two fixed bins cost 3 per unit.
`blocks.cpp` starts from **one** root of the indicated number of units,
with no internal boundaries imposed. It scores the whole interval. Each
node compares every interior mesh point with fraction in $[1/4,3/4]$.
The common root noise is replaced by its mean 1. The reported standard
errors are for independent paths, without mesh error.

`first` gives away both child subtrees at the root. `lower` gives away
the subtrees at depth $2+\log_2(\text{blocks})$. Both retain the noise
already paid to create the frontier. `full` is the minimum over all mesh
prunings. `stump` allows just one cut with the option of undoing it.
The order of these four costs is checked on every path. Only the first
two are lower bounds for the mesh pruning problem. None is certified
as a lower bound for continuous cuts.

Reproduce [blocks.csv](blocks.csv) with GCC and libstdc++ in this directory.

```
g++ -O3 -std=c++17 -Wall -Wextra -pedantic blocks.cpp -o blocks
for b in 1 2 4 8 16 32; do ./blocks 1024 "$b" "$((40000/b))" "$((1234+b))"; done
for b in 1 2 4 8 16 32; do ./blocks 4096 "$b" "$((32000/b))" "$((3456+b))"; done
```

### One root across a doubling of length

For the [long-root problem](../../notes/cart-long.md), set $L=2\sqrt[3]6$.
Each row of [phases.csv](phases.csv) uses **one** root of length
$L b\,2^{p/8}$, with $b$ the column `blocks` and $p$ the column
`phase_eighths`. Divide total cost by $b\,2^{p/8}$ so the comparison
with 3 is unchanged. The new optional argument $p$ also adds one level
to the free-refinement calculation, now at depth $3+\log_2 b$. The
requested number of cells per $L$ is approximate. The actual number on
the whole root is $n=4b\,\mathrm{round}(m 2^{p/8}/4)$.

| Requested cells per $L$ | $b$ | Paths per phase | Range of lower estimates | Range of full estimates | Largest full SE |
|---:|---:|---:|---:|---:|---:|
| 1024 | 32 | 1000 | 3.250–3.295 | 3.273–3.298 | 0.0101 |
| 1024 | 128 | 250 | 3.259–3.285 | 3.270–3.295 | 0.0101 |
| 4096 | 128 | 125 | 3.276–3.321 | 3.276–3.323 | 0.0145 |

The ranges are minima and maxima of eight sample means. Neither the
mesh error nor the risk between sampled phases is bounded here.
The rows use separate seeds. Reproduce them with the same build as above.

```sh
phase_rows() {
  for p in 0 1 2 3 4 5 6 7; do
    ./blocks "$1" "$2" "$(($3/$2))" "$((100000*$1+10*$2+p))" "$p"
  done
}
phase_rows 1024 32 32000
phase_rows 1024 128 32000
phase_rows 4096 128 16000
```

### Charges along a branch

The optional `local` argument evaluates the [local lower bound](../../notes/cart-local.md)
on the same trees as the 128-block rows above. All local columns omit
the root noise. The lower length threshold is $L/16$ throughout.
`simple` charges the smaller of squared noise and bias reduction.
`band` lets each child keep or undo its own split before calculating
the charge. Both use nodes up to length $16L$. The `short` column uses
the latter rule up to $8L$. The `capped` column integrates the band
charges along the branch of a uniform point with the cap of 8 applied
**before** averaging over locations. A difference array adds the
constant contribution on each node to all mesh cells inside it.
`full` includes the mean root noise as in [phases.csv](phases.csv).

Ranges of eight sample means from [local.csv](local.csv).

| Cells per $L$ | Simple | Short | Band | Capped | Largest capped SE |
|---:|---:|---:|---:|---:|---:|
| 1024 | 3.030–3.094 | 3.048–3.143 | 3.148–3.214 | 3.136–3.199 | 0.0095 |
| 4096 | 3.040–3.120 | 3.055–3.169 | 3.156–3.239 | 3.142–3.222 | 0.0138 |

The inequalities hold on each mesh tree. The simulations do not bound
the continuum expectations or unsampled phases. Reproduce with the
same build as above.

```sh
for m in 1024 4096; do
  reps=250
  if [ "$m" = 4096 ]; then reps=125; fi
  for p in 0 1 2 3 4 5 6 7; do
    ./blocks "$m" 128 "$reps" "$((100000*m+1280+p))" "$p" local
  done
done
```

### Recovery after a disagreement

[Recovery trials](recover.csv) for the [branch problem](../../notes/cart-local.md).
At $T=16L$ and $R=2^nT$, compare a single $2R$ root (A) with two
$R$ roots (B). Choose an initial half and $n$ subsequent turns by
independent fair bits. Each row starts at its own $R$.

[The simulation](recover.cpp) keeps two exposed end strips and the
total increment on the gap between them. The remaining path on the gap
is a Brownian bridge given the total. The initial extra cut of A uses
a window of radius 6 around $R$. B starts with the corresponding
nominal half of the same data. Each paired step uses a common bridge
in radius-6 windows, centered at the two midpoints. Every third step
we move B's window so the two centers have the same distance to the
endpoint we will keep, provided this moves it by at most 3. This
gives a chance of obtaining the same child length. Matching the whole
state requires equal lengths, both strips with their increments and
the gap total. We can then complete the paths identically and stop.

For each normal pair the sampler first shifts the mean by maximal
reflection coupling, then changes the variance by coupling the
overlapping densities. On a rejection, the new centered law in its own
standardized coordinates has residual density proportional to
$\phi(v)(1-\exp(c+d v^2))_+$ with $c=\log(t/s)$ and
$d=(1-(t/s)^2)/2$ for old and new standard deviations $s,t$.
The proposal uses $\phi(v)(|c|+|d|v^2)$, a mixture of a normal
and a signed chi variable with three degrees of freedom.

| Paired levels $n$ | Still open, 32 cells per length | Still open, 128 cells per length | Early misses recovered by $n$, finer mesh |
|---:|---:|---:|---:|
| 3 | 21.698% | 21.836% | 4.01% |
| 6 | 3.918% | 3.972% | 75.38% |
| 9 | 0.665% | 0.668% | 95.53% |
| 12 | 0.111% | 0.128% | 99.07% |
| 15 | 0.016% | 0.020% | 99.92% |

`open3` and `open_end` count trials still unmatched after three
and $n$ paired levels. `late_join` is the difference. A miss means
the winning **indices in the two windows** differ. `early_miss`
counts this happening at least once in the first three paired steps,
`early_still_open` counts those still unmatched at the end, and
`any_miss` includes later steps. On a miss a later pair of turns
can replace both strips. Even if the indices agree, length or noise
can still differ. `missing_mass` averages B's final length divided
by $T$ on unmatched trials and zero otherwise. It estimates the
fraction of physical length lost in a fair-address calculation.
`se_mass` is the Monte Carlo standard error of this average.

These are diagnostics for **localized, discretized searches** with
pair-dependent grid placement. They give no certified bound for the
continuum. The `edge` column counts trials with a window-end winner
before stopping. A zero count cannot rule out better cuts outside a
window. There are only five unmatched finer-mesh trials at level 15.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic recover.cpp -o recover
for m in 32 128; do
  for n in 3 6 9 12 15; do
    ./recover "$m" "$n" "$((3200000/m))" "$((123000+100*m+n))"
  done
done
```

### One pass with shared totals

The [single-pass trials](single.csv) test the mechanism in
[the cancellation argument](../../notes/cart-cancel.md) with the same
fixed radius 6 and $T=16L$ as the recovery experiment. Center both
windows until the last turn. Move B's window only on that turn and
stop on the first failure. Each row is a separate run with
$R=2^n T$.

Draw A's window total $X$ and the retained exterior total $P$ from
their conditional Gaussian laws. Let $Q=D-P-X$. For the two
exterior lengths $a,b$ and incoming gap length $g$, the log density
up to a common term is
$$
 \log\phi_a(P)+\log\phi_b(Q)-\log\phi_g(D).
$$
Accept a common draw with probability $\min(1,\exp(\ell_B-\ell_A))$.
Only the accepted part needs a bridge in the window. This samples
the common part of the joint densities exactly in real arithmetic.
On rejection the trial ends, so there is no need to sample B's
remaining law.

The five mutually exclusive outcomes in each row are

* `matched` for an exact match of the exposed states, including a
  mesh winner at the initial midpoint.
* `draw` for rejection of the joint draw.
* `centered` for different winning indices before the final turn.
* `alignment` for different winning indices on the final turn.
* `stale` for a surviving original endpoint after all wins agree.

The separate `edge` count includes trials with any winner at the
edge of its search window. The table uses unweighted fair addresses.
The last column multiplies the failure frequency by $R/T=2^n$.

| Cells per length | Levels | Failed / trials | Failure rate | Scaled rate |
|---:|---:|---:|---:|---:|
| 32 | 3 | 43,786 / 200,000 | 21.8930% | 1.75 |
| 32 | 6 | 6,308 / 200,000 | 3.1540% | 2.02 |
| 32 | 9 | 875 / 200,000 | 0.4375% | 2.24 |
| 32 | 12 | 121 / 200,000 | 0.0605% | 2.48 |
| 128 | 3 | 11,019 / 50,000 | 22.0380% | 1.76 |
| 128 | 6 | 1,605 / 50,000 | 3.2100% | 2.05 |
| 128 | 9 | 234 / 50,000 | 0.4680% | 2.40 |
| 128 | 12 | 28 / 50,000 | 0.0560% | 2.29 |

At 12 levels and 128 cells per length, the 28 failures consisted
of 2 rejected draws, 4 earlier cut disagreements, 11 final cut
disagreements and 11 surviving original endpoints. The last two
causes also accounted for 90 of 121 failures at 32 cells per length.

The proof uses growing windows and a larger terminal scale.
The simulation recorded a few edge winners on the coarser mesh.
These counts cannot certify continuum localization,
a convergence rate, or the sign of the risk gap.

Reproduce the data rows with the same compiler flags as above.

```sh
for m in 32 128; do
  for n in 3 6 9 12; do
    ./recover "$m" "$n" "$((6400000/m))" "$((248000+100*m+n))" single
  done
done
```

### Adaptive sampling at the target lengths

The [one-branch experiment](branch/README.md) follows a uniform location from a single long root, refining the same Brownian path wherever a cut is still possible.

### Free refinement below a fixed length

**Simulation.** With the optional arguments `cutoff 0.125`, `blocks.cpp` accepts any positive
integer number of blocks larger than the cutoff. Column three gives the
cutoff in blocks. The column `lower` now drops all costs below the first
node of length at most the cutoff, preserving its incoming noise. The
program checks the [uniform error bound](../../notes/cart-status.md#a-uniform-cutoff)
against the full mesh optimum on each path. Neither column estimates the
worst placement of intervals in the finite-window test.

Reproduce [cutoff.csv](cutoff.csv) with the same build as above.

```sh
head -1 blocks.csv | sed 's/depth/cutoff/'
for m in 512 2048; do
  for b in 16 20 24 28 31 32 48 64 96 128; do
    ./blocks "$m" "$b" "$((65536/b))" "$((m*1000+b))" cutoff 0.125
  done
done
```

The ten lower estimates at 512 cells per block range from 3.250 to
3.280, and those at 2048 from 3.282 to 3.317. Standard errors are
0.007 to 0.008 after rounding to three decimals. At both resolutions
the full and lower means differ by at most 0.00001 at displayed precision.
The mesh effect is much larger than this difference.

### Cheapest tiling on the same path

**Simulation.** The `tile` mode computes the [exact-endpoint cost](../../notes/cart-status.md#a-finite-window-sufficient-for-all-larger-roots)
$H_T/T$ on a mesh, with cutoff $1/8$ and cap 8. The comparator is one
root with the same cutoff and no cap. Both use the observed incoming
squared noise, including at the root. The last pair of columns gives the
mean and standard error of the paired difference. Reuse of seeds across
maximum lengths $R$ keeps the paths fixed within each group.

Every edge of the shortest path represents a tile of length between
$R/4$ and $R$. With stride one, tabulate subtree costs in order of
increasing length and check that the tiling costs no more than the
single root on every path. With a larger stride, allow only tile
endpoints that are multiples of the stride in cells. This restricts the
tiling, giving an upper bound on the unrestricted mesh minimum. Inside
each tile CART still searches all eligible cells. Neither experiment
bounds the continuous minimum in a known direction.

Reproduce [tiling.csv](tiling.csv) with the build above.

```sh
echo cells,blocks,reps,seed,R,stride,root,se_root,tiled,se_tiled,difference,se_difference
for r in 4 8 16 32; do ./blocks tile 16 64 64 455 "$r"; done
for r in 4 8 16 32; do ./blocks tile 32 64 16 456 "$r"; done
for r in 32 64 128 256; do ./blocks tile 512 256 32 457 "$r" 4096; done
```

### Allowing every mesh endpoint

**Simulation.** [sweep.cpp](sweep.cpp) computes all nested powers of two
for the endpoint stride on each path. It uses the exact-endpoint tiling
above, with cutoff $1/8$ and cap 8. The unit is a block of length
$2\sqrt[3]6$. Tile lengths range from $R/4$ to $R$. Each output row
in [placement.csv](placement.csv) gives means and standard errors across
independent paths. Compare strides within a run using the paired columns.

* `root` starts one uncapped tree. `fixed` forces all tiles to have
  length $R/4$ and uses the cap. Both apply the cutoff.
* `tiled` minimizes over all exact tilings on the indicated endpoint
  grid. Stride is measured in cells. CART searches the entire inner
  mesh regardless of stride.
* `root_gain` and `fixed_gain` subtract the tiling from the respective
  baseline. The fixed baseline need not be the best deterministic tiling.
* `extra` is the saving from going from this stride to stride one.
  This isolates the effect of allowing more endpoints. A common seed
  is used for all strides in a group. Different groups have different
  seeds, resolutions and sometimes different lengths.

**Why the reduced search works.** At mesh points write
$S(x)=W(x)+x^2/2$ in physical coordinates. The numerator of the signed
score is the chord of $S$ minus $S(x)$. The denominator is a positive
concave function of the fraction. Thus a positive maximizer must be
on the lower convex hull in any subrange of the search containing it.
Otherwise at the proposed point the numerator is strictly less than
the interpolated numerator at two other points, while the denominator
is at least the interpolated denominator. One of those two scores must
be greater. Apply the same argument with reversed sign for a negative
winner. Keep collinear points and compare ties by leftmost location.

The program stores both hulls of every contiguous range of power-of-two
size. Two overlapping ranges cover each search. Overlap points omitted
from the second range are covered by the first. The hull calculation
uses long double slopes and the cost uses double precision. This is
a numerical experiment without certified rounding or mesh errors.

Build with GCC and libstdc++. The first loop checks every eligible
split against exhaustive search and every stride against `blocks.cpp`
on 40 paths. Larger runs check a subset of splits, the ordering of the
nested tilings and the two baseline comparisons at stride one.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic sweep.cpp -o /tmp/cart-sweep
for m in 8 16 32 64; do /tmp/cart-sweep "$m" "$((512/m))" 8 10 71 >/dev/null || exit 1; done
echo cells,blocks,R,reps,seed,stride,root,se_root,fixed,se_fixed,tiled,se_tiled,root_gain,se_root_gain,fixed_gain,se_fixed_gain,extra,se_extra
/tmp/cart-sweep 64 64 32 48 459
/tmp/cart-sweep 128 64 32 16 460
/tmp/cart-sweep 64 128 64 12 461
/tmp/cart-sweep 256 32 32 8 462
```

### Requiring the winning parent

[ancestry.cpp](ancestry.cpp) measures the covering-window scores in the
[ancestor test](../../notes/cart-ancestry.md).
Lengths are in blocks, the cap is 8 and the free cutoff is 1/8. Arguments
give cells per block, window length, lower and upper frontier lengths,
path count and seed. The exploration compares contact endpoints, a
separate parent for each tile, whole groups and a charge spread over
each upper interval. In the last comparison the upper node can itself
be pruned. The single root covers exactly the observation window. The
program uses the same path for all scores. The paired gains measure
the two successive restrictions after the contact test.

For a separate test of the grouped score on the mesh, fix 1,024 cells
per block, window 256, lower frontier 64, upper frontier 256. Use four
streams of 96 new paths with seeds 11401 through 11404, independent of
the exploratory choices in the ideal sampling model. The test statistic
is the product of the 384 grouped scores divided by $3.00001^{384}$.
Use 1,000 as rejection threshold. The one-sided lower confidence limit
for the mean at level 99.9% is the geometric mean divided by
$1000^{1/384}$. Use zero for a failed global range check in this run.
There is no claim of certified floating point or random inputs.

Build with GCC and libstdc++ in this directory. The first command after
the build checks the hull searches and the faster grouped calculation
against full scans on two small examples.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic ancestry.cpp -o /tmp/ancestry
/tmp/ancestry 16 32 32 128 2 90
for seed in 11401 11402 11403 11404; do
    /tmp/ancestry 1024 256 64 256 96 "$seed" confirm
done
```

The [exploratory rows](ancestry.csv) are reproduced by the four commands
below. The build also supports a paired comparison using 40 further paths
at five resolutions. In paired mode every coarse path uses a subset of
the finest path's points. Each experiment starts from a new seed.

```sh
/tmp/ancestry 512 256 32 128 64 1001
/tmp/ancestry 512 256 64 256 48 1002
/tmp/ancestry 1024 256 64 256 40 1003
/tmp/ancestry 512 256 128 512 16 1004
for seed in 11501 11502 11503 11504; do
    /tmp/ancestry 4096 256 64 256 10 "$seed" paired
done
python3 check_ancestry.py
```

[check_ancestry.py](check_ancestry.py) reads the [confirmation scores](grouped.csv)
and [paired scores](nested.csv). It checks the seeds, path indices and
score range, and verifies the test and confidence inequalities using the
saved decimals as exact fractions. This verifies the arithmetic on the
files. It cannot verify the simulated paths or rounding in the C++ scores.

**Search details.** At lengths above $R$ only contact cuts compete.
On the range event of [the proposition](../../notes/cart-ancestry.md#four-window-scores)
this is the full competition. Off the event the exploratory values can
differ, at a cost already allowed for by (A). For confirmation and paired
runs a stronger global range check returns zero on failure. In both of
these modes, for a parent of block length $l$, compare with a candidate
at displacement $d_0$ from its midpoint. A winner at $d$ has
$$
 A l^2(1-v(d))\le A l^2(1-v(d_0))+2D/A,
 \quad A=\sqrt3/2,\quad v(d)=\sqrt{1-4d^2/l^2},
$$
where $D$ is the range in block Brownian coordinates. Hence
$d^2\le 2d_0^2+2D$ by $2d^2/l^2\le1-v(d)\le4d^2/l^2$.
The program enlarges this bound using the physical range $\sqrt L D$
and rounds outwards. Below the frontier the hull search uses both signs
and [the same argument as the stride sweep](#allowing-every-mesh-endpoint).
The shortest path starts at any contact at or before the left edge, and
ends at any contact at or beyond the right edge. A group's weight comes
from the overlaps with its bottom tiles. No endpoint is fixed by the window.

The observed density column counts candidate contacts per block on
the padded region. Each `se_` column is a standard error across paths.
The parent and group gains are paired differences. The upper-interval
comparison is separate. It need not exceed the grouped score.

### Coupling to continuous cuts

**Simulation protocol.** Use [bridge.cpp](bridge.cpp) for the paired test
on 960 independent paths with seeds 24101 through 25060 inclusive.
The development paths are excluded. Each row gives seed, conservative
continuous score $X$ under a shifted path law and the ordinary 1024-cell
score $M$ on exactly the same grid. Keep zeros, including guard failures.
For $D=X-M$ put $F=\min(0.84D,1.20D)$ and $G=X-0.1(X-3)^2$.
Use two separate one-sided tests at this fixed sample size.

* For the null $E(Y-Y_{1024})\le-0.00947$, use the product of
  $(9.6+F)/(9.6-0.00947+0.00030)$, with threshold 20.
* For the null $EY\le3.00001$, use the product of
  $(0.9+G)/(0.9+3.00001+0.0075)$, with threshold 1000.

Here $Y$ is the guarded grouped score on a continuous Brownian path.
The allowances cover the change of law and missed upward excursions
in the ideal sampler. Each test assumes accurate arithmetic and
independent ideal draws. See the [proof draft](../../notes/cart-ancestry.md).

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic bridge.cpp -o /tmp/cart-bridge
seq 24101 25060 | xargs -n1 -P4 /tmp/cart-bridge 1024 | sort -nt, -k1,1
```

**Numerical replication protocol.** During the original run, the first
three failures traced to a positive duration rounding to zero in a
subtraction. Retain the entire original test, including its zeros.
For a second fixed sample, use the same test formulas, thresholds and
sample size with seeds **24501 through 25460**. This range was chosen
before reaching seed 24501. It excludes all paths inspected during
diagnosis. The two tests use overlapping data and are reported separately.

In this replication use the equivalent positive formula for the remaining
duration if subtraction gives a nonpositive result. The command is

```sh
seq 24501 25460 | xargs -n1 -P4 /tmp/cart-bridge stable 1024 | sort -nt, -k1,1
```

The original mode is unchanged. The stable branch can first differ from
the original only on a path where the original flags failure. Thus reuse
nonfailed rows in the overlap and replay all failures there in stable mode.
Keep every score, including any zero. The thresholds still apply to
ideal independent sampling. Neither mode has a roundoff certificate.

**Implementation checks.** The reported compiler was GCC 14.2. Order of
evaluation of the two subtrees can change the order of adaptive draws in
another build. For a diagnostic run, enable direct searches as follows.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -pedantic -DCART_BRIDGE_CHECK bridge.cpp -o /tmp/cart-brute
for seed in 131 132 133 134 24177 24200 24252; do
    /tmp/cart-brute stable 1024 "$seed"
done
```

This checks positive upper bounds against extended-precision scans of all
clipped segments for searches using refined edge cells and a subset of the
other queries. It also checks the radius restriction against the full
candidate list for a subset of large nodes and enables the mesh winner
check. All seven diagnostic paths passed. These checks do not verify the
random variates or bound rounding errors across all searches.

**Saved scores.** [bridge.csv](bridge.csv) has one row per seed, ordered
by seed. The mesh column is common to both runs. An empty original or
stable field means that seed was outside that run. A numeric zero is a
score and is included in the product. [check_ancestry.py](check_ancestry.py)
checks membership and agreement on the common nonfailed paths. It
evaluates the products on the saved decimal values as exact rational
numbers. It also checks the inverted thresholds by raising the rounded
bounds to the sample size with integer arithmetic. The supplementary
simultaneous bounds use a union bound over both targets in both runs.

### Deterministic bounds

Run `python3 bound_ancestry.py` for the [localization and fluctuation
bounds](../../notes/cart-ancestry.md#deterministic-reduction-of-the-paired-mean).
The checker uses rational arithmetic, including upper bounds for normal
tails. It checks the [common search radius](../../notes/cart-ancestry.md#a-common-radius-for-the-winner-searches)
for mesh, path and polygon winners and the resulting bounds on branch depth.
It checks the shorter face limits and the [conditional
counterexample](../../notes/cart-ancestry.md#why-a-bound-for-every-set-of-vertices-fails).
It also checks the [mesh hull bounds and winner recursion](../../notes/cart-ancestry.md#integrating-the-winning-mesh-heights).
The [cell bounds](../../notes/cart-ancestry.md#integrating-out-unexposed-cells)
include the tilted vertex count and the Taylor truncation error. For the
[joint law](../../notes/cart-ancestry.md#joint-law-of-the-tilted-winners) the
checker bounds the additional contact tolerance event across all 1,052
half-blocks. It also bounds the probability that the artificial endpoints
use the same vertex and checks the [adjacency bound](../../notes/cart-ancestry.md#how-much-mass-can-be-missed)
between recorded winners.
The recursion checks compare against exhaustive enumeration on a finite
grid with ties, both with independent heights and with neighboring
transfer factors. For [continuous quadrature](../../notes/cart-ancestry.md#a-finite-quadrature-for-the-remaining-grid-heights)
the script checks the uniform error budget, encloses a two-cell integral
using 54 Gauss–Legendre nodes and compares with direct series integration.
The [covering check](../../notes/cart-ancestry.md#finite-check-with-overlapping-coverings)
compares bounds from individual tile laws against exact paired pruning
on 512 assignments with three overlapping coverings.
It reads no sample files.
The average of conditional prices still requires a lower bound.

Run `python3 tile_integral.py` with NumPy to check the
[selected parent integrals](../../notes/cart-ancestry.md#a-selected-parent-with-continuous-children).
It uses integer enclosures of Gaussian chain integrals for 18 Brownian
parents with a common mesh midpoint on the event that this cut wins.
The parent retains the option to prune. It checks the local change to
continuous cuts in the children and includes an arcsine probability test.
It also checks [the free first split](../../notes/cart-ancestry.md#letting-the-first-cut-move-on-a-fresh-interval)
for every fresh length from 129 through 240 cells and bounds the cost of
[forcing stops at adaptive locations](../../notes/cart-ancestry.md#short-nodes-at-adaptive-locations)
through lengths from 0.16 to 0.22. It checks the [signed-tree bounds](../../notes/cart-ancestry.md#charging-short-nodes-on-the-signed-tree)
for the paired and direct tests, including the contact count and the depths
when the final search uses only grid witnesses.
Run both checkers with Python assertions enabled.
