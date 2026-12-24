# What do the extra bins buy?

**Exploratory.** Paired simulations and elementary bounds on paper. No new Lean results. [Code and reproduction](../sim/greedy/README.md).

![The same greedy fit before and after 838 further cuts](../sim/greedy/greedy.png)

The top panel subtracts the true density so small differences are visible. The example is the first replicate at $n=100{,}000$. A tick in the lower panel is a knot. The long sloping stretches in the upper panel are the errors of constant heights against a rising density. Most extra cuts occur *between* those stretches.

## A controlled comparison

Draw from $f(x)=1/2+x$. Start with one bin. Choose the cut that most reduces integrated squared error against the true density, then repeat in both children. Compare stopping only when there is no improving cut with stopping also when a parent is at most half a natural length long. Length here is $\int_a^b(n/f(x))^{1/3}dx$, so this stopping rule uses knowledge of $f$. The early tree is literally a pruning of the full tree on each sample.

| Sample size | Replicates | Full occupied bins | Early occupied bins | Full loss constant | Early loss constant |
|---:|---:|---:|---:|---:|---:|
|1,000|1,000|63.5|20.1|0.205|0.207|
|10,000|400|256|43|0.248|0.250|
|100,000|160|1,102|92|0.268|0.271|
|1,000,000|24|4,900|197|0.286|0.289|

Loss constant means sample mean of $n^{2/3}\int(H-f)^2/\int f^{2/3}$. Counts refer to occupied bins. See [full results with paired standard errors](../sim/greedy/affine.csv). At 100,000, bins shorter than 0.1 natural lengths account for 92.8% of occupied bins, 13.3% of the interval and 7.3% of the loss. Bins above 0.5 account for 76.3% of the loss. **Loss inside short bins and the gain from cutting them are different quantities.** Much of that loss would have been present anyway. No bin above 0.5 can change when we prune this tree.

At the same $n$, starting from the optimum on a uniform grid of $\lceil8n^{1/3}\rceil$ cells gives a useful intervention. A move visits interior cuts from left to right once and replaces each by the best cut between its current neighbours, deleting it if no cut improves on pooling.

| Procedure | Occupied bins | Loss constant |
|---|---:|---:|
| Coarse grid optimum |64|0.290|
| Then split all the way |1,931|0.249|
| Instead move, then split with early stopping |100|0.225|
| Continue the preceding row to exhaustion |1,556|0.222|
| Separate comparison, optimum on a four times finer grid |89|0.242|

Moving cuts and allowing a few splits beats an enormous number of extra splits here. The 0.222 entry is a finite-sample estimate. It cannot be equated to the limiting free oracle constant 0.220.

## What is true of the original comparison?

The [upstream study](../sim/sequential/README.txt) compares several experiments. Its Brownian paths are observed on a mesh. Counts there are per natural length and depend on the mesh. The split counts from actual observations use the true density and the look-ahead experiment restricts possible knots. The left-to-right constant uses an excursion calculation. The merging count order is an extrapolation from meshes. There is no common sample-only experiment establishing equal asymptotic counts.

For the one-bin start our occupied count divided by $n^{2/3}\int f^{1/3}$ runs through 0.641, 0.557, 0.517, 0.495. Starting instead from the coarse grid and splitting to exhaustion gives 0.930, 0.920, 0.905, 0.901. The latter is far above the estimated oracle 0.52. Both have singleton fractions near 0.36–0.37 at the largest size, close to $e^{-1}$. A possible research direction is to separate **how many regions permit fine cutting** from **the occupancy distribution within them**. Neither equality of limiting constants nor a Borel law for greedy fits follows from these simulations.

## Why tiny cuts are cheap

On a bin of width $w$, mass $m$ and slope-one target, let $t$ be the fraction of the width left of a proposed cut and $z$ the fraction of the observations there. Direct expansion gives the reduction
$$
wm(t-z)-\frac{m^2}{w}\frac{(t-z)^2}{t(1-t)}.
$$
Positive gain requires $0<t-z<(w^2/m)t(1-t)$. In words, the left child must have a slightly smaller fraction of the observations than of the width. Too large a shortfall overshoots the desired change in height. On every gap $z$ is fixed and the gain is concave in $t$. Its derivative divided by $m^2/w$ is
$$
w^2/m - (1-z)^2/(1-t)^2 + z^2/t^2 .
$$
We check the endpoints and bisect for an interior maximum when necessary. This avoids subtracting two nearly equal total losses. One-sided limits at observations are allowed as in the upstream experiments. The output describes the limiting costs and allocations. An infinitesimal nudge may be needed to realize them with a fixed convention for ties.

Completing the square gives gain at most $w^3t(1-t)/4\le w^3/16$. More strongly, *all descendants together* can save at most $w^3/12$. Their average height is fixed, so the error in the parent mass cannot be reduced inside that parent. Only the error in approximating the slope is available. This is the pooling observation in [tolerance, Lemma 1](tolerance.md). Summing over early leaves of natural length at most $c$ gives a deterministic upper bound on scaled loss increase $c^2(1.5)^{2/3}/(12\int f^{2/3})$. At $c=0.5$ this is about 0.028, conservative compared with the observed 0.0022.

## A compression rule with a fit guarantee

Given *any* empirical histogram $H$ and continuous pilot $g\in H^1$, set $\delta=\epsilon\|H-g\|_2^2$. Scan left to right and pool consecutive original bins as long as the increase in integrated squared error against $g$ for that whole group, relative to the original bins, stays below $\delta$ times its width. At the first failure, output the preceding group and restart at the rejected bin. Prefix sums make this linear in the number of input bins.

**On paper.** The result $H_c$ satisfies
$$\|H_c-g\|_2^2\le(1+\epsilon)\|H-g\|_2^2,\qquad
\#\text{bins}(H_c)\le 1+\frac{2\|g'\|_2}{\pi\sqrt{\delta}}\quad(\delta>0).$$
Sum the accepted budgets for the first bound. For the second, each rejected interval $J$ has
$$\delta|J|<\text{increase}\le\int_J(g-\bar g_J)^2\le |J|^2\int_J |g'|^2/\pi^2$$
by preservation of group mass and Poincaré's inequality. The rejected intervals overlap at most twice almost everywhere, so summing $\pi\sqrt{\delta}<\sqrt{|J|}\|g'\|_{2,J}$ and applying Cauchy–Schwarz proves the claim. No monotonicity of the pooling cost is required. In particular one can instead set $\delta=cn^{-2/3}$ to guarantee additive pilot loss at most $cn^{-2/3}$ and order $n^{1/3}$ bins if pilot derivative norms stay bounded.

For true loss, the triangle inequality gives
$$\|H_c-f\|_2\le\sqrt{1+\epsilon}\|H-f\|_2+(1+\sqrt{1+\epsilon})\|g-f\|_2.$$
The relative guarantee is against the pilot. It need not hold against truth for a given sample.

## What can a statistician actually fit?

The [NumPy fitter](../sim/greedy/practical.py) needs only observations on $[0,1]$. Choose a linear spline pilot by least-squares leave-one-out cross-validation, comparing the constant with dyadic meshes up to $n^{1/3}$ cells. The untruncated projection can go negative. The histogram heights are always nonnegative since they use the empirical masses.

For a candidate interval of width $w$, empirical mass $m$ and pilot integral $p$, its score is $m(m-2p)/w$. Lower is better. This drops the common integral of the squared pilot. **Plain splitting** starts at one bin. Try each interior grid point, make the best improving cut and repeat on the two children. **Split and move** then sweeps the cuts once, allowing deletion, and splits again. Neither uses dynamic programming. **Compact** starts from a global pilot fit on $\lceil 8n^{1/3}\rceil$ equal cells. Move cuts and recursively split on a grid eight times finer, then apply the 5% compression rule above. The full optimization on the finer grid against the same pilot is **fine DP**. Both DP fits use the shortest path recursion. The compact version has roughly 1/64 as many DP transitions plus the cost of refinement and compression. This is an operation count for the DP stage only.

We ran 150 independent samples per density and sample size, with all procedures on the same observations. The table gives mean integrated squared error divided by the **minimum expected error of a fixed equal-width histogram**, even giving that benchmark the true density to choose its count. At $n=10{,}000$:

| Truth | Plain splitting | Split and move | Compact | Fine DP | Mean bins, compact / best fixed |
|---|---:|---:|---:|---:|---:|
| $1/2+x$ |0.403|0.390|0.371|0.353|41 / 12|
| $6x(1-x)$ |0.376|0.361|0.349|0.331|77 / 27|
| $0.6+1.6\lvert x-1/2\rvert$ |0.416|0.398|0.376|0.356|50 / 15|
| $1+0.65\cos(4\pi x)$ |0.476|0.458|0.450|0.431|101 / 38|

For $m$ equal bins with probabilities $p_j$, exact expected error is $\int f^2-m\sum p_j^2+(m/n)(1-\sum p_j^2)$. The benchmark minimizes this over integer $m$. This comparison values integrated squared error and allows different counts. It does not imply dominance over optimally placed unequal bins or other density estimators.

Across the four shapes and $n=10^3,10^4,10^5$, compact used 29.6–46.2% of the benchmark risk. The ratio to fine DP was 1.043–1.070 (paired Monte Carlo SE 0.002–0.012). Plain splitting used 32.9–47.6% of the benchmark risk, coming closest to fine DP at the smaller sample sizes. For the linear density at $n=100{,}000$, plain splitting and split-and-move averaged 94.6 and 95.7 bins but their risk ratios were 0.383 and 0.364. Compact averaged 81.1 bins with ratio 0.333. Fine DP averaged 103.2 bins with ratio 0.315.

There is a separate cost to learning the target. For instance at $n=10{,}000$ on the beta density, the true-target optimum on the fine grid had only 63% of the risk of fine DP using the pilot. The gap to the unknown unrestricted oracle can be larger. All comparisons are simulations. The four shapes have simple low-frequency structure and known support. The fixed grid multiples are experimental choices and do not give a free-knot efficiency theorem. Narrow peaks, unknown support and rougher densities deserve separate tests. See [all results](../sim/greedy/practical.csv).
