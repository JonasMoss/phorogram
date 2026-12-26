# Can the run boundaries be fixed in advance?

A run is a maximal **consecutive** group of bins of equal width. The widths $a,a,a,b,b,a,a$ with $a\ne b$ give three runs and two distinct widths. A bin with no observations still belongs to the partition. Charging once per distinct width would give a different problem.

A pattern such as $(3,2,4)$ fixes the numbers of bins in consecutive regions. It leaves two spatial boundaries to choose. Fixing the boundaries instead leaves the subdivision counts to choose. The [run oracle](pseudo-regular.md) chooses both. The following bounds concern compulsory spatial boundaries.

## A cost that no choice of subdivisions can remove

Let $\mathcal B$ be a deterministic interval partition of $[0,1]$, possibly depending on $f$ and $n$. Require every boundary of $\mathcal B$ to be a bin edge. The fit can use the full iid sample of size $n$ to subdivide the blocks in **any** way. Write $p_B=\int_B f$ and use empirical heights. For each realization, $\int_B H=P_n(B)$. Hence by Cauchy–Schwarz on each block and binomial variance,
$$
 E\|H-f\|_2^2
 \ \ge\ E\sum_{B\in\mathcal B}\frac{(P_n(B)-p_B)^2}{|B|}
 \ =\ \frac1n\sum_{B\in\mathcal B}\frac{p_B(1-p_B)}{|B|}.
$$
This is true even if the fit knows $f$. A wall fixes the total mass on either side. Choosing more bins inside a block cannot correct that mass.

For $k$ equal regions the bound is $k(1-\sum_B p_B^2)/n$. With $T=n^{1/3}$ and bounded $f$, $\sum_B p_B^2\le\|f\|_\infty/k$. If $k/T\to\rho>0$, the limiting lower bound on $T^2$ times risk is $\rho$. In contrast the optimal run curve $G_f(\rho)$ decreases to the finite value $CJ$. In particular, the equal regions cannot attain it when $\rho>G_f(\rho)$.

[FixedRegions](../lean/PseudoRegular/FixedRegions.lean) proves the pathwise and expected bounds in Lean for regular subdivisions with arbitrary sample-dependent counts. The expected bounds assume integrability. Theorem `equal_region_limit` proves the implication for any convergent sequence of scaled mean losses. The proof above also covers arbitrary internal subdivisions.

## Even the right density of starts does not prescribe their locations

The following is a paper consequence of the mass bound and the verified placement laws.

Fix a nonconstant $H^1[0,1]$ density. Suppose that at ratio $\rho$ we preassign $k_n$ regions with $k_n/T\to\rho$, then choose a regular count inside each. At a join, adjacent equal widths may merge. Each actual run start still belongs to the set of deterministic left endpoints.

If such a rule attained $G_f(\rho)$ in scaled mean loss, the [interval placement theorem](../lean/PseudoRegular/StageF.lean) would force the expected number of starts in every fixed interval, divided by $T$, to converge to the integral there of $m_\rho$. We assume measurability of counts and integrability of loss as in that theorem. By uniform approximation of the continuous $f$ by step functions and the bound $k_n/T=O(1)$, the expected sum of $f$ over actual starts divided by $T$ would tend to $\int f m_\rho$.

Write $l_B$ for each predetermined left endpoint. Absolute continuity gives
$$
 \sum_B\frac{p_B(1-p_B)}{|B|}
 \ge \sum_B f(l_B)-\int |f'|-\|f\|_\infty .
$$
Indeed $|p_B/|B|-f(l_B)|\le\int_B|f'|$ and $\sum_B p_B^2/|B|\le\|f\|_\infty$. Dropping the nonnegative contributions of endpoints that did not start runs and using the preceding variance bound gives the necessary condition
$$
 G_f(\rho)\ \ge\ \int f m_\rho .
$$
For finite $Q=\int q$, with $q=|f'|^{2/3}f^{-1/6}$ on $\{f>0\}$ and zero elsewhere, [Stage H](../lean/PseudoRegular/StageH.lean) gives $m_\rho/\rho\to q/Q$ in $L^1$. Thus the right side grows like $\rho\int f q/Q$ with positive coefficient. The left side stays bounded. **For all sufficiently large fixed ratios, no predetermined partition into the budgeted number of regions with one regular subdivision per region can attain the run curve.** This includes placing boundaries at quantiles of the optimal start distribution. The sample limit comes first.

This argument allows a much smaller number of mandatory blocks with freely chosen internal runs. For $o(T)$ blocks, the mass term above is at most $\|f\|_\infty o(T)/n$, negligible on the risk scale. That alone gives no upper bound on the rest of the error. A fixed menu of optional candidate locations also has no such compulsory mass constraint.

## Paired experiment

Use the same sample, cosine pilot, 128 elementary cells and cap 16 in each column. The first fit charges each bin. The next three charge runs. In the fixed fit each of 16 equal regions gets a regular grid of its own. The coarse fit has four equal blocks with a mandatory restart in each and allocates the 16 runs across them. The last fit may move every interior boundary on the grid. All fits minimize squared distance to the pilot and use empirical heights. A regular subdivision must divide the chosen region's grid span exactly.

Mean $n^{2/3}\|H-f\|_2^2$ for $n=32{,}768$ and 120 replicates per shape, with smaller values better.

| Shape | Bin cap | 16 fixed regions | 4 fixed blocks | Movable runs |
|---|---:|---:|---:|---:|
| Quadratic | 3.412 | 1.888 | 1.364 | 1.300 |
| Bell | 6.900 | 2.280 | 1.704 | 1.595 |
| Two peaks | 15.480 | 3.300 | 2.660 | 2.587 |
| Narrow spike | 7.417 | 8.257 | 8.192 | 8.206 |
| Shoulder | 10.449 | 4.022 | 3.380 | 3.359 |

On two peaks, moving all the boundaries saved $0.713$ (paired Monte Carlo SE $0.019$) against the fixed regions. Moving the four-block fit's remaining boundaries saved $0.074$ (SE $0.006$). On the spike, the movable fit lost $0.789$ (SE $0.027$) to the bin fit. A larger search class can fit the pilot better while increasing true loss. The cap here corresponds to $\rho=1/2$. These finite-grid comparisons of **total** loss are separate from the [large-budget ratio of oracle excesses](pseudo-ratio.md).

[Reproduction and assumptions](../sim/pseudo_regular/README.md#mandatory-and-movable-boundaries) · [All sizes, caps and paired differences](../sim/pseudo_regular/placement.dat)
