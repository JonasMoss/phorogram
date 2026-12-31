# Why 1 and 3 can beat 1, 2, 4 and 8

**Research drafts and reproducible simulations.** The arguments are on paper. An AI agent [refereed](../reviews/greedy-starts-referee.md) the criterion for pooled cuts (point 3) and its version for general densities. The rest is not refereed. Lean has the sufficient direction for splitting with $f$ known ([`greedy_starts`](../lean/Greedy/PoolAny.lean)). For a fitted line it has it only [under conditions on the trees](greedy-sufficiency-lean.md) that are not shown to hold for an actual sample. For a linear density there is a sharp criterion for recovering the oracle by choosing cuts from several greedy fits. It also gives a way to build a much smaller histogram.

## What changes with the start?

Start $j$ divides the support into $j$ equal bins. In each, split recursively at the best improving location against the same target. Every height is the empirical mass divided by width. All fits see the same observations. Put $T=n^{1/3}$.

Large bins split close to halfway. Starting at 1 bin or at 2 puts you on the same sequence of successively halved widths after the first generation. Starting at 3 puts you on a different sequence. Remove factors of two from a start count to get its **odd part**. Thus 3, 6, 12, 24 belong together. Here is what survives random displacements of the cuts.

1. **The fitted densities.** For $f(x)=1/2+x$ and fixed $j,k$, $T^2\int(H_j-H_k)^2\to0$ in probability exactly when their odd parts agree. Otherwise this distance stays bounded away from zero with high probability. See [the initialization proof](greedy-initialization.md). The upper bound uses the earlier Brownian entrance argument. The lower bound has a separate local proof.
2. **Their risks.** Two estimates can disagree substantially while having equal MISE. We still do not know if plain one-bin greedy has a single AMISE constant or a tiny log-periodic oscillation. Even a one-sided asymptotic MISE ordering of 1 and 3 in this example would imply equality at first order and a constant profile, by [the earlier reduction](greedy-amise.md).
3. **What can be built from their cuts.** Pool the knots, add the support endpoints and choose an increasing subsequence minimizing squared error against the fitted line. This last step is a shortest path. Every bin's empirical mass is fixed by its endpoints and their cumulative counts, so the result is an ordinary empirical histogram. It may omit any cut, including the initial divisions.

## The criterion

Let $f(x)=1+b(x-1/2)$ with fixed $0<b\le 2$, and take a deterministic nonempty menu $\mathcal J_n$ of start counts satisfying $\max\mathcal J_n=o(T)$. Use the true line or estimate the slope by $12(\bar X-1/2)$ clipped to $[0,2]$. Write $L_*$ for the infimum of squared loss of empirical histograms with unrestricted knots, for this same sample and the **true** density. For the pooled, refitted histogram $H$,
$$
 \boxed{\quad
 T^2 E[\|H-f\|_2^2-L_*]\to 0
 \quad\Longleftrightarrow\quad
 \#\{\operatorname{odd}(j)\mid j\in\mathcal J_n\}\to\infty .
 \quad}
$$
Equivalently, the leading risk is $C_* n^{-2/3}\int (bf)^{2/3}$ precisely under this condition. $C_*$ is the free constant estimated near 0.219 in the main project. This applies both to full trees and to the early stopping rule below, with or without the forced divisions.

* [Sufficiency](greedy-many-theory.md). At a suitable coarse scale each start gives a nearly regular array of greedy cuts. Distinct odd parts give distinct integer frequencies for those arrays. Fourier orthogonality shows that together they place a cut near almost every desired location. A rounding argument controls the cost of the remaining gaps.
* [Necessity](greedy-finite-gap.md) (Lean for lists fixed before the data, [`few_starts`](../lean/Greedy/FewTheorem.lean)). With boundedly many odd parts there are many places where **every** tree has an early boundary nearby. On a rare local path the trees all miss a low-cost cut. Deletion and recombination cannot create that cut. Repairing those regions saves a fixed positive amount on the normalized scale. This holds even for full trees, even when refitting against truth, and simultaneously over eligible menus with a fixed bound on the number of odd parts. Thus selecting the best single small start after seeing the data cannot attain the free coefficient either. The proof gives no useful numerical size for the gap.

Neither direction uses the unresolved question of constancy. The criterion allows recombination of existing knots. It does not apply to subsequently moving them to new locations, or to starting on an already fine deterministic grid.

### A shorter algorithm

Use starts $1,3,5,\ldots,2K-1$. Stop if a parent is shorter than $1/T$, if the best cut falls outside the middle half (reject it), or if no cut improves. Pool only the accepted splits and the two support endpoints. Run the shortest path. Each accepted child has width at least $1/(4T)$, so there are at most $4KT$ final bins for large $n$. One can take $K\to\infty$ arbitrarily slowly. For $K\le\log(en)$ the expected total work is $O(n\log n)$ with midpoint pruning. An optional work cap gives the same worst-case order in the real arithmetic model. The simulation code omits the cap.

### Beyond lines

* [Oracle risk for every fixed $H^1$ density](greedy-many-general.md) (Paper; Lean if the block width may depend on $f$, [`local_lines_best`](../lean/Greedy/BlockFitted.lean)). Estimate separate lines on shrinking blocks, then pool short odd-start trees **within each block**. A resolution test handles unknown smoothness, flats and zeros. The procedure has the free oracle MISE coefficient and sorting-order worst-case work. This extension needs no phase theorem. For any $C^{1,\alpha}$ density, $\alpha>0$, equal blocks of width about $(\log T)/T$ suffice without a test.
* [A single AMISE coefficient without a shortest path](greedy-general.md). A different modification, deliberately varying block widths and doing ordinary greedy splitting inside them, averages over the phase. With a single start per block it has coefficient $\int_0^1 P(s)\,ds$ multiplying $\int(f|f'|)^{2/3}$, subject to the earlier entrance and transfer proofs. This is a way to remove any cycle by design. It gives no answer about a single unmodified tree.

These two procedures depend on a local pilot. The simulations below test the global affine procedure only.

## Paired experiment

Draw from $f(x)=1/2+x$. Each row uses the same samples at each size. Entries are means of $n^{2/3}\int(H-f)^2/I$ with $I=\int f^{2/3}$. All comparisons evaluate against truth. The full trees use the estimated slope clipped to $[1/4,7/4]$ as in [the one-versus-three experiment](greedy-thirds.md). The short trees use $[0,2]$. These agree except on an exponentially unlikely event under this density. The shortest paths labeled full can skip any number of knots in the union, including forced ones.

| Rule | 10,000 | 100,000 | 1,000,000 | Mean bins at 1M | Mean candidates at 1M |
|---|---:|---:|---:|---:|---:|
| Plain 1 | .2352 | .2576 | .2935 | 4,886 | 4,887 |
| Refit 1 alone, full | .2317 | .2527 | .2858 | 4,325 | 4,887 |
| 1, 2, 4, 8, full | .2217 | .2343 | .2729 | 4,547 | 10,598 |
| 1, 3, full | .2186 | .2311 | .2567 | 4,695 | 9,889 |
| First four odd, full | .2116 | .2179 | .2412 | 4,968 | 19,795 |
| First eight odd, full | .2070 | .2127 | .2343 | 5,203 | 41,203 |
| First eight odd, sparse switches | .2073 | .2129 | .2344 | 5,455 | 41,203 |
| Grid matched to eight full trees | .2131 | .2178 | .2378 | 323 | 41,203 |
| First eight odd, short trees | .2286 | .2305 | .2504 | 157 | 668 |
| Grid matched to eight short trees | .2970 | .3020 | .3279 | — | 668 |
| Replicates | 256 | 128 | 32 | | |

A bin is any interval in the output, including an empty one. Candidates count distinct (location, cumulative count) pairs including support endpoints. Grid controls take exactly as many equally spaced points as the corresponding pool contains on that sample and refit by the same shortest path. Their sizes are data dependent. A dash means the count was not recorded.

### What the controls show

All differences below are normalized **paired mean differences** at one million observations, with Monte Carlo standard errors. Individual mean loss standard errors are about .013 to .015 here. The paired estimates are more precise.

* **Extra optimization.** On the original path alone, optimizing over all its subsequences saves $.00769\pm.00104$. Pooling 1 and 3 and refitting saves a further $.02918\pm.00222$. Thus deletion on one tree explains only about a fifth of the measured gain.
* **Number of candidates.** Comparing four odds to four powers of two gives an advantage of $.03169\pm.00279$ for the odds but also almost twice as many candidate vertices. The closer comparison is 1 and 3 versus 1, 2, 4 and 8. The pair saves $.01626\pm.00218$ despite slightly fewer vertices. The two groups are not exactly size matched. The gap at the smaller sample sizes is much smaller.
* **Are the fits themselves alike?** On the same scale, mean integrated squared distance from start 1 to 2 falls from .0348 to .0164 to .0081. From 1 to 3 it is .1533, .1493, .1690. Meanwhile at one million the mean loss of 3 minus 1 is $.00221\pm.00541$. Large spatial disagreement can coexist with very similar mean losses.
* **Forced boundaries.** Removing just the forced boundaries before refitting eight full paths increases normalized loss by $.00000083\pm.00000072$. The simulation identifies them within $10^{-13}$ of an integer in $jx$, retaining a location if another tree supplies it as a split.
* **Sparse switches.** Keep consecutive edges, then connect each vertex to the first later and from the last earlier vertex of each other path strictly beyond offsets $0,1/8,1/4,1/2$ in units of $1/T$. For the one-path control do this within that path. With eight odds the sparse refit costs only $.0000844\pm.0000157$ more than the full optimum on the same pool. The oracle theorem uses the full refit. No equivalence theorem for sparse switching is claimed.
* **Early stopping.** Eight short trees save $.04318\pm.00330$ against plain greedy and $.07760\pm.00213$ against the matched grid. They give up $.01604\pm.00040$ relative to eight full paths. In contrast, a very large grid matched to eight full paths trails those paths by just $.00351\pm.00040$ and gives far fewer bins. The practical ranking depends on the size of the pool and the size of the final histogram.

The rows measure finite-sample risks. A value below the estimated asymptotic free constant is possible at finite $n$. No fixed row of the table establishes convergence to that constant.

[Complete-tree summaries](../sim/greedy/many.csv) and [short-tree summaries](../sim/greedy/fast_many.csv) include standard errors. A gain is the named reference loss minus the row's loss. The default reference is plain 1. For a short tree pool, the full reference uses the same start counts. The pilot column in the complete-tree summaries scores against the fitted line.

## Running the experiment

From `oracle/sim/greedy` use these commands. The two batches per size use independent seeds. The seed and replicate determine the sample, regardless of scheduling.

```sh
set -eu
out=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -std=c++17 -O3 -fopenmp many.cpp -o "$out/many"
g++ -std=c++17 -O3 -fopenmp fast_many.cpp -o "$out/fast_many"
g++ -std=c++17 -O2 check_many.cpp -o "$out/check_many"
"$out/check_many"
for spec in '10000 48 208' '100000 24 104' '1000000 8 24'
do
    set -- $spec
    for prefix in '' fast_
    do
        "$out/${prefix}many" "$1" "$2" 8599 > "$out/${prefix}many_$1.csv"
        "$out/${prefix}many" "$1" "$3" 283997 > "$out/${prefix}supp_$1.csv"
    done
done
python summarize_many.py "$out" > "$out/many.csv"
python summarize_many.py "$out" fast > "$out/fast_many.csv"
cmp many.csv "$out/many.csv"
cmp fast_many.csv "$out/fast_many.csv"
```

Compiler, math library and pseudorandom uniform implementations can affect floating-point replication. [The checks](../sim/greedy/check_many.cpp) compare the optimizer to exhaustive subset enumeration on small instances including co-located counts, the sparse construction to the earlier two-path implementation, and the distance integral to intersecting all pairs of bins. They also compare the midpoint band search against 8,000 unrestricted gap scans on 500 samples. These tests concern the algorithms. They cannot certify the asymptotic statements.

For a standalone C++ call, define `CHECK_FAST` before including [fast_many.cpp](../sim/greedy/fast_many.cpp) to omit its simulation driver. Call `fit_odd(x, 8)` with a nonempty vector of distinct observations in the unit interval. It sorts a copy and returns knots with coordinates `x` and cumulative counts `k`. For neighboring knots the height is the count difference divided by sample size and width. The implementation is for an increasing affine target. Its bisection solver approximates continuous optimal cuts in double precision. At an observed point, the count specifies the limiting allocation.
