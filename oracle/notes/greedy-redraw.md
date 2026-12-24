# How much of greedy splitting can we keep?

A split commits us to a boundary. If that boundary was a mistake, adding cuts on either side can never remove it. In fact, for a monotone target the [stopping lemma](greedy-refinement.md) says that a stopped bin already beats every subdivision of itself. This suggests revisiting earlier decisions. The lemma motivates the experiment, but neither the algorithms nor the comparison below require monotonicity.

## Two ways to revisit a cut

Fit a continuous piecewise linear pilot by leave-one-out cross-validation, including a constant candidate. Take a regular grid of $M=8\lceil 8n^{1/3}\rceil$ cells on known support $[0,1]$. Split greedily against the pilot, getting cuts $0=a_0<\dots<a_m=M$. Every histogram here uses observed counts divided by sample size and width. No compression or access to the true density is needed to fit it.

* **Redraw** groups consecutive greedy bins into blocks of at most $k$. Refit each block freely on the grid. Optimize the grouping too, by shortest paths between the old boundaries.
* **Span** allows a new bin whenever it contains fewer than $k$ old cuts strictly inside. For $k=2$, a bin may straddle one old boundary. A whole sequence of bins may each straddle a different boundary, moving every cut at once. Redraw would have to keep at least one boundary out of every two.

Every redraw partition satisfies the span rule. Greedy itself is feasible for both. Thus on every sample the squared distance to the pilot satisfies
$$
L_{\rm full} \le L_{\rm span} \le L_{\rm redraw} \le L_{\rm greedy}.
$$
This ordering need not hold for error against the truth.

## Implementation and certificate

Write $P,G$ for cumulative empirical and pilot mass. Dropping a constant and dividing the objective by $M$ gives edge costs
$$
C(i,j)=\frac{\Delta P(\Delta P-2\Delta G)}{j-i}.
$$
For $a_{b-1}<j\le a_b$ the earliest allowed start is $l_j=a_{\max(0,b-k)}$. Compute $D_0=0$ and $D_j=\min_{l_j\le i<j}(D_i+C(i,j))$. Backtracking gives the span fit. This needs $\sum_j(j-l_j)$ candidate edges, roughly $kM^2/m$ for comparable greedy widths, still quadratic in the worst case. The NumPy implementation pads batches, so the logical edge count understates actual work.

**Verified** checks $D_i+C(i,j)\ge D_j$ for all omitted edges. If true, summing along any path proves optimality, since the returned path attains equality. A failed check anywhere triggers a full grid solve, even if the failing prefix would never be used in the final path.

To avoid visiting every edge set $u_t=G_t-G_{t-1}$, $S_j=\sum_{t=1}^j u_t^2$, and $W_j=D_j+S_j$. Then
$$
C(i,j)+S_j-S_i =
\frac{(\Delta P-\Delta G)^2}{j-i}+
\min_c\sum_{t=i+1}^j(u_t-c)^2.
$$
For a band of omitted starts $i\in[h,r]$, a lower bound for the adjusted candidate is therefore
$$
\min_{h\le i\le r}W_i + S_j-S_r-\frac{(G_j-G_r)^2}{j-r}.
$$
Indeed every interval contains the common suffix $(r,j]$, and fitting a constant there alone can only reduce the residual sum of squares. Work backwards from $l_j-1$ in bands of sizes 1, 2, 4, and so on. Running minima for twice the width combine two adjacent minima. Check inconclusive bands directly. The bounds take $O(M\log M)$ work plus the direct checks. The proof is in real arithmetic. The implementation uses double precision and a slack against premature pruning.

## Does the improvement survive estimation?

Each entry is the percentage reduction in mean integrated squared error relative to greedy for span with $k=8$. Positive is better. Parentheses give one paired Monte Carlo standard error in percentage points, by the delta method for a ratio of means. We used 100 independent samples per cell, sharing each sample and its fitted pilot across methods. True error was integrated analytically using the density's CDF and squared norm.

| Density | 1,000 | 10,000 | 100,000 |
|---|---:|---:|---:|
| Linear | 5.0 (1.2) | 12.5 (1.3) | 18.0 (0.8) |
| Beta(2,2) | 8.2 (1.1) | 11.0 (0.8) | 15.6 (0.6) |
| V-shaped | 6.8 (1.0) | 14.9 (1.0) | 18.9 (0.8) |
| Cosine | 5.9 (1.3) | 10.0 (0.7) | 13.1 (0.5) |
| Narrow peak | 1.0 (0.3) | −0.5 (0.6) | −1.5 (1.4) |
| Uniform | −0.7 (2.7) | −1.8 (2.2) | −0.8 (0.7) |

The linear density is $0.5+x$, the V is $0.6+1.6|x-0.5|$, and the wave is $1+0.65\cos(4\pi x)$. The peak mixes 80% uniform with 20% symmetric triangular mass centered at 0.37 with half-width 0.035.

* Span matched the full grid pilot loss within $10^{-10}$ on 1,790 of 1,800 samples. Block redraw matched on 419. Tied scores need not give identical cuts. For the first four densities at 100,000, block redraw reduced risk by 12–16%, and span by 13–19%. Span never did worse than greedy by more than $10^{-10}$ on those 400 samples.
* The ten misses comprised three linear, one V-shaped and six peak samples. On the linear sample with replicate index 45 at 100,000, even the fitted pilot is affine. The optimal partition has a bin spanning nine greedy bins. Allowing nine restores the optimum. Refitting from scratch against the true line, the eight-bin rule matched the full solve on all three linear misses. The [checks](../sim/greedy/check_redraw.py) reproduce both comparisons.
* The true risk of span was within 0.1% of full in every cell by point estimate. On the peak and uniform examples the full optimization itself gave no clear improvement at 100,000. Searching harder against this pilot alone looks unpromising there.

These are finite-grid experiments with a fixed resolution rule. They establish neither an asymptotic risk constant nor a free-knot guarantee. In particular, increasing grid resolution can change what eight greedy bins cover.

## Cost of a fit

Median milliseconds at 100,000 observations, including the pilot, over 11 fresh samples after warmup. Each trial ran all methods in randomized order on the same data with one OpenBLAS thread. Times are machine dependent.

| Density | Greedy | Block redraw | Span | Verified | Full, batched | Existing full DP |
|---|---:|---:|---:|---:|---:|---:|
| Linear | 58 | 211 | 71 | 94 | 123 | 89 |
| Cosine | 55 | 141 | 71 | 75 | 125 | 81 |

Span considered only 16% and 7% of possible grid edges respectively. End-to-end gains are more modest because all fits estimate a pilot and span also builds a greedy tree. Overlapping block solves made redraw expensive. For this grid, the existing full DP remains a reasonable choice when exact pilot optimization matters. Verification gave no consistent timing advantage over it.

[Reproduction instructions](../sim/greedy/README.md#redrawing-greedy-bins) · [Risk estimates](../sim/greedy/redraw_results.csv) · [Timings](../sim/greedy/redraw_timing.csv)
