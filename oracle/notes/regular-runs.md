# How many times may a regular histogram change its width?

The run-budget threshold is formalized in Lean. See the [subcritical theorem](../lean/PseudoRegular/StageB.lean), [strict improvement and converse](../lean/PseudoRegular/Critical.lean) and [uniform sampling lemma](../../splines/notes/uniform-sampling.md). Compare [the regular oracle](../note/regular-grid.tex), [Kogure's benchmark](../../splines/notes/literature-histograms.md) and [the information theorem](information-theorem.md).

## One family

Take a fixed nonconstant density $f\in H^1[0,1]$, an iid sample of size $n$, $T=n^{1/3}$, and the usual empirical heights. A run is a consecutive group of bins of equal width. Allow at most $k$ runs. Their endpoints, widths and numbers of bins can all be chosen after seeing the data. There is **no minimum width or maximum bin count**. One run gives the classical regular histogram. Every finite interval partition occurs for some $k$.

Write $L_n(P)=\|H_P-f\|_2^2$, $A(B)=\int_B(f')^2$, $p(B)=\int_B f$, and
$$
 K=\frac{3}{2\,6^{1/3}},\quad
 C_k=K\inf_{\mathcal B:\,|\mathcal B|\le k}
       \sum_{B\in\mathcal B} A(B)^{1/3}p(B)^{2/3},
$$
where $\mathcal B$ ranges over interval partitions. Thus
$$
 C_1=K\|f'\|_2^{2/3},\qquad
 C_k\downarrow C_\infty=K\int |ff'|^{2/3}.
$$

**Theorem.** For every deterministic $1\le k_n=o(T)$,
$$
 T^2\inf_{\#\mathrm{runs}(P)\le k_n} L_n(P)-C_{k_n}
 \ \longrightarrow\ 0
$$
almost surely for nested samples and in $L^1$. The corresponding scaled infimum of expected losses over deterministic partitions differs from $C_{k_n}$ by $o(1)$ too.

**The threshold is sharp.** Let $R_n(k)$ be the samplewise infimum of $L_n$ under the run cap and let $D_n(k)$ be the infimum of expected loss over fixed partitions under the same cap. For every deterministic sequence $k_n\ge1$, even an oscillating one,
$$
 T^2\bigl(D_n(k_n)-\mathbb E R_n(k_n)\bigr)\to0
 \quad\Longleftrightarrow\quad k_n=o(T).
$$
The same equivalence holds for convergence of $T^2R_n(k_n)-C_{k_n}$ to zero in $L^1$, almost surely, or in the sense that its expectation tends to zero. For the almost sure statement, any coupling with the prescribed iid law at each sample size works.

More precisely, there exists $c_f>0$ such that for each fixed $\rho>0$, for all sufficiently large n and **every** $k\ge\rho T$,
$$
 T^2\mathbb E R_n(k)\le C_\infty-c_f\min(\rho,1).
$$
The onset may depend on $\rho$. This lower bound on the saving does not determine the sharp small-$\rho$ asymptotics. The oracle sees the truth as well as the observations. The theorem makes no claim about gains from a greedy fitting algorithm.

## What a region buys

Use a common scaled bin intensity $u=1/(T h)$ on $B$. The deterministic contribution is
$$
 A(B)/(12u^2)+p(B)u.
$$
Its infimum is the summand above including $K$, with edge cases obtained by limits. For positive $A,p$ the optimal physical width is $(6p/(nA))^{1/3}$. A split is valuable when the two sides have different roughness per probability mass $A/p$. On positive-mass intervals the saving is a Jensen gap for $z^{1/3}$ with weights proportional to mass. In particular, if $A/p$ is constant, no finite number of regions improves the leading constant. The density $f(x)=3x^2$ is an example.

There is a distributional interpretation. Let $\mu$ have density $f$, and $\nu$ have density $(f')^2/\|f'\|_2^2$. Then
$$
 \frac{C_k}{C_1}
 =\inf_{\#\mathcal B\le k}\sum_B\nu(B)^{1/3}\mu(B)^{2/3}
 =\exp\left[-\frac23\sup_{\#\mathcal B\le k}
 D_{1/3}(\nu_{\mathcal B}\Vert\mu_{\mathcal B})\right].
$$
Here $D_\alpha$ is Rényi divergence and the subscripts denote the discrete laws of the region index. Thus the best regions are exactly those that make observations and squared slope as distinguishable as possible by this divergence. Already two regions improve strictly on one if $\mu\ne\nu$, since some threshold separates their cumulative masses and strict Hölder then applies. If $\mu=\nu$, even infinitely fine deterministic placement offers no leading gain. This divergence between fixed distributions is distinct from mutual information between the sample and the chosen partition.

Hölder gives $C_k\ge C_\infty$. On refining dyadic regions the piecewise averages of $f$ and $(f')^2$ converge in $L^1$ to the functions themselves. Their product with powers $2/3,1/3$ converges in $L^1$ by Hölder and the fractional power inequality. This proves the limit.

## Proof for sublinear numbers of runs

For fixed $0<a<b<\infty$ use scaled widths $s=T|I|$. Two estimates will be used simultaneously over the partitions.

1. For any disjoint cells with $s\le b$,
$$
 T^2\sum_I\int_I(f-\bar f_I)^2
 =\sum_I\int_I s^2(f')^2/12+o(1)
$$
uniformly. For $C^1$ functions subtract the tangent on each cell and use the uniform modulus of the derivative. For $H^1$ approximate in $H^1$ and use the cell Poincaré bound on the square root of the left side, with constant at most $b$ after scaling. The right side has the same stability.

2. For disjoint cells with $s\ge a$ arranged in at most $k_n$ runs, now allowing gaps between runs,
$$
 \frac1T\sum_I\frac{(N_I-np(I))^2}{n|I|}
 =\sum_I p(I)/s+o(1)
$$
uniformly almost surely and in mean. This is the disjoint-subcollection version of Corollary 2 of the uniform sampling note. To see that gaps cause no change, take $m=\lceil T/a\rceil$ and round all endpoints to a mesh $1/D$ with $D=\lceil m t_n\rceil$ and $t_n\to\infty$ sufficiently slowly. For $j$ runs the $2j$ ordered rounded endpoints, allowing ties, have at most $\binom{D+2j}{2j}$ choices. The count vectors have at most $\binom mj$ choices. Within each run of $l$ bins the two endpoint errors determine all interior roundings by an arrangement of $O(l)$ lines, giving at most $C(1+l)^2$ possibilities. Hence log size is $O(k_n\log(eD/k_n))=o(T)$. The lemma's Poisson concentration uses only disjointness. Rounded cells remain disjoint. For the rounding bound split the endpoint neighborhoods into left ends and right ends, each separately disjoint since successive left ends, and successive right ends, are separated by at least $a/T$. The polynomial tails and mean bound therefore still apply.

The essential step is to use different comparisons for the two parts of the orthogonal loss. Assign **one** proxy scaled width $s_B$ to each original run $B$ of scaled width $s$.

* For $a\le s\le b$, use $s_B=s$ and both estimates directly.
* For $s<a$, group consecutive cells in batches of $\lceil a/s\rceil$ and drop the final incomplete batch. Grouping can only decrease the sum of squared centered counts divided by width, by Cauchy–Schwarz. Complete batches have the same scaled width $s_B\in[a,2a)$ in this run. Use estimate 2 jointly on these and the ordinary cells. The omitted probability term is at most $2\|f\|_\infty k_n/T$ in total since each remainder has length below $2a/T$. Ignore the original bias here. The proxy bias costs at most $4a^2\|f'\|_2^2/12$ in total.
* For $s>b$, subdivide each original cell into $\lceil s/b\rceil$ equal parts. This lowers the population approximation error. Use their common scaled width $s_B\in[b/2,b]$ in estimate 1 jointly with the ordinary cells. Ignore the original noise here. The proxy noise costs at most $2/b$ in total.

Thus the scaled loss is bounded below uniformly by
$$
 \sum_B\left\{s_B^2 A(B)/12+p(B)/s_B\right\}
 -a^2\|f'\|_2^2/3-2/b-o(1).
$$
The sum is at least $C_{k_n}$. Send $a$ down to zero and $b$ to infinity along countable sequences. This argument never conditions on a selected partition.

For the upper bound fix finitely many regions and positive finite target intensities. Round $T|B|u_B$ to a positive integer and fill each region regularly. The two estimates give convergence to the displayed objective almost surely and in mean. Approximate each fixed $C_k$ by a countable sequence of such choices. On subsequences with $k_n\to\infty$ use any fixed $k$ and then let it increase. Every subsequence has a further subsequence with $k_n$ constant or diverging. A single regular competitor with $\lceil T\rceil$ bins dominates the scaled infimum and is uniformly integrable by the same estimates. The deterministic assertion follows by sandwiching. For measurability fix the integer run counts, perturb the internal region boundaries slightly to the left, then approximate by rational boundaries preserving all sample assignments. With more than one run each interior knot moves left, and one-run grids are already rational. Use half-open bins closed on the left and include 1 in the last bin.

## Why order T is different

The key is to make many local decisions without paying for a new run at every bin. Start with a deterministic design. In each of several disjoint pairs of consecutive equal bins, keep the midpoint or remove it, whichever gives the smaller realized loss. Each removal creates at most two new runs. With $\psi$ the unit Haar contrast on a pair, the saving in $nL_n$ is exactly
$$
 [Y-H]_+,\qquad Y=n((P_n-P_f)\psi)^2,\qquad H=n(P_f\psi)^2.
$$
Savings add even when pairs touch at their outer endpoints. The [finite-sample argument](../lean/PseudoRegular/PairSaving.lean) needs no independence between decisions.

**Finding enough pairs.** We need constants independent of how closely we approximate $C=C_\infty>0$. Write $q_B(u)=A(B)/(12u^2)+p(B)u$ and $m_B=\inf_{u>0}q_B(u)$. For any $W>0$, testing $u/2$ when $u>W$ and $2u$ otherwise gives
$$
 m_B\le \tfrac12 q_B(u)+A(B)/W^2+2up(B)\mathbf1_{u\le W}.
$$
Choose $M>0$ bounding f, then W large enough that $\|f'\|_2^2/W^2<C/16$. Set $d=C/(64W)$ and $v=C/(32M)$. Choose a sufficiently fine equal-region partition and rates with total charge arbitrarily close to C and below $5C/4$. Keep regions with $v\le u\le W$ and $f\ge d$ throughout. In any discarded region the last term is at most $C|B|/16$. Indeed, if f dips below d then uniform continuity makes it at most $2d$ throughout the region. If $u<v$, use $p(B)\le M|B|$. On retained regions the last term is at most $2WM|B|$. Summing and using $\sum_B m_B\ge C$ shows that the [retained length](../lean/PseudoRegular/GoodRegions.lean) is at least $L=C/(8WM)$.

After integer rounding, scaled bin widths in these regions lie in $[a,b]=[1/(2W),1/v+1]$ for all large n. Pairing consecutive bins and dropping one leftover per region gives [at least](../lean/PseudoRegular/CandidatePairs.lean) $LT/(4b)=3\alpha T$ pairs. By the bias bound on each merged interval and disjointness,
$$
 \sum H\le (2b)^2T\|f'\|_2^2.
$$
Thus a fixed D large enough leaves at least $2\alpha T$ pairs with $H\le D$ by [energy counting](../lean/PseudoRegular/PairEnergy.lean).

**A uniform chance of saving one unit.** Along any subsequence of pairs with converging locations and scaled widths, the [Haar limit](../lean/HaarRisk/Normal.lean) gives convergence of clipped noise means to those for $f(x)G^2$, where $x$ is the limiting location and G is standard normal. The difference of the clips at $D+2$ and $D+1$ is bounded above by $\mathbf1_{Y\ge D+1}$. Its limiting expectation is at least $\Pr(G>\sqrt{(D+2)/d})$. Compactness therefore gives a [uniform probability lower bound](../lean/PseudoRegular/PairProbability.lean) of half this positive number, say δ.

**Spending the budget.** Fix $\rho>0$ and choose $\gamma=\min(\alpha,1/8)\min(\rho,1)$. The constants above allow us to choose the original policy within $\gamma\delta/2$ of C. For large n its scaled expected loss is below $C+\gamma\delta/2$. The original number of runs is at most $\gamma T$ eventually. Choosing $\lceil\gamma T\rceil$ qualifying pairs fits within $\rho T$ runs, and saves at least $\gamma\delta$ in expected scaled loss. This proves the claimed bound.

If $k_n/T$ fails to tend to zero, the saving persists along a subsequence. Since $C_{k_n}\ge C$, mean tracking is impossible there. Almost sure tracking would imply $L^1$ tracking by [domination of the negative part](../lean/PseudoRegular/OracleLimit.lean) and the deterministic upper bound, giving the same contradiction.

## At the critical scale

The [pseudo-regular follow-up](pseudo-regular.md) gives the limit at a fixed positive number of runs per unit scaled length and a sample-based rule attaining it. Both are [verified in Lean](../lean/PseudoRegular/Plan.md). A run of arbitrary size can be treated as one edge in a dynamic program. The [code](../sim/pseudo_regular/README.md) includes numerical comparisons. A different direction is to penalize the total variation of log widths, which measures the size of each change. The unrefereed drafts on [allowed bins](allowed-bins.md) and [CART width](../note/cart-width.pdf) discuss rates and irreversible growth.
