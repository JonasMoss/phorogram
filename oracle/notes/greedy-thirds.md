# Comparing one and three initial bins for greedy histograms

**Research draft.** We have a strict comparison for a *third procedure using both fits*, and bounds on comparing the two original ones. The sign of their first-order **mean** difference for $f(x)=1/2+x$ remains open. The strict improvement below does not require the conjectured AMISE coefficient to be constant or even the [phase theorem](greedy-amise.md).

Write $H_1,H_3$ for plain greedy splitting from the whole interval and from its three equal thirds on the same sample. Use arbitrary cut positions, including one-sided limits at observations. Stop when no cut improves the integrated squared error against a target line $g$. Use counts divided by global $n$ and bin width. Take $g=f$ or estimate the slope by $12(\bar X-1/2)$ clipped to $[1/4,7/4]$, with $g(1/2)=1$.

## What we can say about the two original fits

* By the [phase formula](greedy-amise.md), proving a one-sided first-order ordering already implies equality of the leading coefficients and constancy. The comparison supplies no automatic inequality. The mean difference over a full log cycle is zero and any nonzero continuous difference must take both signs.
* [Count decomposition](greedy-thirds-empirical.md). The three original counts contribute exactly $(2-2/27)/n$ in expected mass error at slope one. This is strictly positive but lower order than $n^{-2/3}$. With a known target one start has strictly smaller MISE through $n=47$. There is also an asymptotic strict ordering at slopes approaching zero fast enough. These results do not give a fixed-slope sign as $n$ grows.
* [Local comparison](greedy-thirds-coupling.md). With probability tending to one, on a positive fraction of disjoint intervals of length comparable to $n^{-1/3}$ the one-root tree wins, and on another positive fraction the three-root forest wins. The signs persist within any fixed macroscopic subinterval. Even if the signed expectations cancel, the procedures make different errors at first order.
* [Fluctuation bound](greedy-thirds-analysis.md). In the Brownian problem a paired comparison contains at least order $T^{-1/2}$ noise per length. With the entrance-rate estimates the centered fluctuation exponent is exactly $-1/2$ up to subpowers. Section 3 below extends the lower bound to the sample problem at known slope.

## 1. Switching between finished fits

Form a directed acyclic graph with two paths, one per histogram. A vertex records a position $x$ and the number of observations allocated to its left. Preserve the consecutive edges of each path. At **each** vertex include the following additional edges for $T=n^{1/3}$.

* An edge to the first knot of the other path strictly beyond $x+1/(8T)$.
* An edge from the last knot of the other path strictly before $x-1/(8T)$.

Omit a missing edge. Allow either path's left endpoint as source and either right endpoint as destination. Score each edge by the exact squared error of its empirical bin against $g$. Return a shortest path. The observations assigned to a bin are determined by the two cumulative counts. There are no zero-width edges. This is again an empirical histogram. The two sorted lists suffice to find all crossing edges by moving pointers. The computation after fitting is linear in the sum of the two bin counts. Any fixed number of extra offsets preserves the complexity and the result below. The [implementation](../sim/greedy/thirds.cpp) includes offsets $0,1/8,1/4,1/2$ in units of $1/T$.

**Theorem.** For this histogram $H_S$, there is a constant $c>0$ such that for all sufficiently large $n$,
$$
\boxed{
E\|H_S-f\|_2^2
\le E\min_{i\in\{1,3\}}\|H_i-f\|_2^2-c n^{-2/3}.
} \tag{1}
$$
The comparison even allows someone who knows $f$ to keep the better of the two complete fits separately on each sample. The proof gives no useful numerical size for $c$. A fixed positive gain in scaled loss holds with probability tending to one as well.

## 2. Proof by replacing internal pieces of both paths

We combine the two unit-interval examples from [the fluctuation proof](greedy-thirds-analysis.md) with the alignment argument from [the local comparison](greedy-thirds-coupling.md). We detail the empirical probability calculation in Section 3. Use $t=Tx$, and write $b$ for the slope of $g$. On $[0,T]$ use
$$
 Z(t)=\frac{N[0,t/T)-nF(t/T)}T,\qquad
 Z_b(t)=b^{-1}\{Z(t)+T^2(F-F_g)(t/T)\}.
$$
Use both values at jumps. For $l$ in these coordinates charge $l^3/12+(\Delta Z_b)^2/l$, so total charge is $n/b^2$ times pilot loss. Take a large fixed $L_0$ and $T=2^j L$ with $L_0\le L<2L_0$. Each nominal depth-$j$ cell of $H_1$ aligns with a consecutive triple of nominal depth-$j$ cells of $H_3$ in spatial order. Put $N=2^j$ for the number of large cells, distinguishing this integer from the counting measure $N[\cdot]$.

In each cell translate and divide positions by $L$ and heights relative to the nominal left endpoint by $L^2$. Charges then have to be multiplied by $L^3$ to return to the $t$ coordinates. The following bounds use the unit coordinates.

* On the positive example of the fluctuation proof the one-root fit incurs at least $0.0064$ in mass energy at its first cut in the unperturbed example. The three-root fit costs less than $0.0032$ after three midpoint levels on the flat outer thirds. Continue those outer thirds to depth seven.
* On the negative example the first third incurs at least $0.000027$ in mass energy. The one-root fit costs below $0.000021$ by charging the full unsplit cost on one depth-four bin and splitting the flat pieces to depth ten, as in that proof.

These are strict lower and upper comparisons. Interior descendants of the expensive fit cannot reduce its mass energy. All required cuts of the cheaper fit are strict midpoint maximizers at the templates. Thus for sufficiently small uniform perturbations of paths and starting endpoints, the **actual** totals differ by at least $10^{-6}$ in the stated direction, regardless of subsequent choices. This remains true with jumps since the required finite list of cuts converges by strict optimality. Moreover the cheaper path has a knot at distance between $0.0005$ and $0.005$ from each nominal outer endpoint, inside the nominal cell. Indeed in the examples it has the respective outermost internal knots of the depth-seven thirds or depth-ten full cell. The path is uniformly small near these ends.

Take the endpoint tolerance and local path tolerance at most $\tau=1/L_0$ and $L_0$ sufficiently large for all these conclusions. At each such cell, start on the expensive path at its actual left endpoint. Take the crossing edge to the other path at offset $1/(8T)$, follow the cheaper path, and return by the crossing edge **into** the actual right endpoint of the expensive path at the same offset. This is always possible. Each of the two crossings in unit coordinates has length between $1/(8L)$ and $0.01$ by the preceding knot bounds. To ensure the crossing lands inside the **desired** cheaper subtree even when its actual boundary is displaced, require the actual outer endpoint errors to be at most $1/(100L)$ in unit coordinates, as supplied by Section 3. Both crossing endpoints are in the flat collars, so the total extra charge of both new bins is at most
$$
2\left(0.01^3/12+32 L\tau^2\right)<5\cdot 10^{-7}
$$
for $L_0$ large. All edges retained in the middle belong to the cheaper subtree and cost at most its full charge. The new path saves at least $5\cdot10^{-7}L^3$ in $t$ units.

For each original fit separately the replacements improving it are disjoint, even on adjacent cells. Section 3 gives at least $pN$ cells of each kind with probability tending to one for a fixed $p>0$. Therefore the optimal path beats both full paths by at least $5\cdot 10^{-7}p b^2 L_0^2$ in $n^{2/3}$-scaled pilot loss on that event. It never does worse against the pilot. Since $b$ is bounded away from zero the expected scaled pilot gain is bounded below by a positive constant too. The original scaled pilot losses are bounded in expectation by the marked-moment bound in [the transfer proof](greedy-transfer-audit.md), which applies to a fixed number of initial bins and either clipping interval around one. The new pilot loss inherits this bound. Since $T^2 E\|g-f\|^2=O(n^{-1/3})$, Cauchy–Schwarz transfers all three comparisons to true loss with $o(1)$ error in $L^1$, also inside the minimum. This proves (1) and its high-probability version.

## 3. Empirical exposure and a lower bound for paired noise

We give details for fixed sample size, because a variance calculation only for Brownian motion need not transfer through a qualitative weak limit. For this section choose a local deterministic tie convention, for example the leftmost maximizing cut followed by the smaller left count. The improvement argument works for arbitrary local maximizers since the witness inequalities are strict.

For known slope, put
$$
X_n=n\left(\|H_1-f\|_2^2-\|H_3-f\|_2^2\right).
$$
For every sufficiently large $n$ and all $u\ge0$ there is a common constant $C$ with
$$
\sup_z\Pr(|X_n-z|\le u)\le C(1+u)n^{-1/6}. \tag{2}
$$
In particular the standard deviation of the **unscaled** paired loss difference is at least $c' n^{-5/6}$. This follows by using an interval of radius a sufficiently small constant times $n^{1/6}$ around its mean in (2). The statement concerns noise, not a lower bound on the absolute mean. We only claim (2) when the slope is fixed, since estimating a common slope would couple the interiors in the following conditional argument.

### Reveal counts and exterior locations

In every nominal cell hide the two open intervals $(0.146,0.187)$ and $(0.334,0.666)$ in its unit coordinates. As in the [Brownian argument](greedy-thirds-analysis.md) the two template paths are supported in these holes. Observe the counts in each hole and all observations outside the holes. Thus the increments of $Z$ between exterior positions are known. Ignore the outermost two cells. Call a remaining cell good under the following exterior conditions.

1. For all nominal ancestors of its four words (one full, three short), with nominal length $l$, require oscillation of $Z$ at most $l^{3/4}/4$ over the exterior in the nominal interval enlarged by $h(l)=1000 l^{-1/4}$ on both sides, intersected with the support.
2. In the unit window $[-\tau,1+\tau]$ require exterior heights relative to the nominal left endpoint to be within $\tau/8$ of zero after scaling.

Uniformly for $l\le T$ the estimated-slope drift over a window of length at most $2l$ is bounded by $T |b-1|l=O_P(l/\sqrt T)$ before division by $b$. Thus with probability tending to one, simultaneously for all cells and ancestors, the bounds become at most $l^{3/4}$ for $Z_b$ and the local change on fixed windows tends to zero uniformly in probability. For this observation use $b\to1$ and $l^{1/4}/\sqrt T\le T^{-1/4}$. We use conditional independence **only for the true process** $Z$.

As in the [two-grid induction](greedy-thirds-coupling.md), every nominal ancestor endpoint and midpoint lies on the grid of spacing $L/3$. The holes avoid this grid by a fixed margin in unit coordinates. If current endpoints are within $h(l)$, the midpoint gain is positive and the chosen cut lies within $8l^{-1/4}$ of the actual midpoint by comparison of bias and midpoint residual. Thus its nominal error is at most $h(l/2)$. The entire possible maximizing window is exterior for $L_0$ large, and $h(L/3)<1/100$. This proves existence and the required endpoint bounds independently of every hole filling satisfying the pilot perturbation bound. For the known slope, all these ancestral decisions are determined by the exterior alone.

### Many good cells at fixed sample size

For clarity, first use a Poisson process with intensity $nf$ on the unit interval, keeping the same deterministic centering and scaling. On any deterministic window of length at most $2l$ in $t$ units, $l\ge1$, the $q$th oscillation moment of $Z$ is at most $C_q l^{q/2}$ for every fixed $q\ge2$. Apply the martingale maximal inequality to the compensated count from the left endpoint and the Poisson central moment bound with mean at most $3T^2 l$. The latter bound follows for even $q$ by expanding the centered moment generating function $\exp(\lambda(e^s-1-s))$, then by interpolation. Each exterior oscillation is bounded by the full oscillation.

The expected fraction failing any ancestor control is at most $C_q L_0^{-q/4}$ by summation on the dyadic scales. For the local window the threshold in physical units is $L^2/(8L_0)$, so its failure probability tends uniformly to zero with $L_0$. Choose $L_0$ once sufficiently large for each good probability to exceed $3/4$ (it suffices to use a fixed low moment here).

Temporarily omit controls with $l>L\sqrt N$. The truncated indicators use increments on deterministic windows of radius at most $4L\sqrt N$. Color the cells by index modulo $\lceil 12\sqrt N\rceil$. Within each color these indicators are independent by disjoint Poisson increments. The chance that fewer than $N/3$ cells pass the truncated tests is bounded by $O(\sqrt N e^{-c\sqrt N})$ by a union bound and Hoeffding. The probability that any omitted control fails is at most $C_q N^{1-q/8}$ by the same moment estimate and a union bound, with constants allowed to depend on $L_0$. Taking $q$ arbitrarily large and conditioning on total count $n$ costs only $O(\sqrt n)=O(N^{3/2})$ by Stirling. This proves that at least $N/3$ cells are good except with probability smaller than any fixed inverse power of $N$ in the original sample.

### Fill the holes

Given the exterior and the hole counts the point sets in the holes are independent. In a good cell a hole of fixed unit length $s$ has count $k$ with $|k-np|\le T\tau L^2/4$, where $p$ is its true probability. Hence $k/T^2=f(x)sL+o(1)$ uniformly with $x$ the physical left endpoint in $[0,1]$, since $L$ is in a fixed compact interval. Conditional on $k$ the local path is the interpolation of its endpoint heights in the conditional CDF coordinate plus $\sqrt{k}/(TL^2)$ times a standard uniform empirical bridge of size $k$ in that coordinate. This is exact by subtracting the conditional mean count. The CDF coordinate tends uniformly to linear. The scaled interpolation has absolute value at most $\tau/8$.

Each of the two prescribed templates is hit within $\tau/2$ in uniform norm with conditional probability bounded below by a common $p_*>0$. Indeed, along every subsequence with converging $L,x$, the random bridge terms converge to independent Brownian bridges with strictly positive scale factors. The prescribed continuous functions vanish at the hole endpoints. Apply full support and the open-ball lower bound with radius $\tau/4$ to the random parts, then compactness for uniformity. This controls both values of the jumps. On the exterior the small-height condition already holds. With high probability the same witnesses then work within $\tau$ for $Z_b$ by the drift bound and $b\to1$.

Conditional independence gives a positive fraction of each sign except with vanishing probability, as needed in Section 2. For (2) additionally reveal all bad interiors. The known-slope difference $X_n$ decomposes into a fixed remainder and a sum of independent contributions from good cells. Indeed ancestors reaching a good cell cannot use its hidden values, and the four starting intervals involve no other cell's hidden values. Every branch outside these subtrees either diverged at such a fixed ancestor or does not intersect that hole. For either sign each contribution exceeds $10^{-6} L_0^3$ in that direction with conditional probability at least $p_*$. Apply the [fair-coin and antichain argument](greedy-thirds-analysis.md) to the good cells. With probability $1-O(N^{-1})$ there are at least a fixed positive fraction of $N$ independent fair switches with that separation. Sperner's theorem gives concentration probability $O((1+u)/\sqrt N)$, proving (2).

## 4. Paired experiment

Means of $n^{2/3}\|H-f\|^2/\int f^{2/3}$ on identical samples, using the **estimated** slope. The difference is three minus one. Parentheses give one paired Monte Carlo standard error. The last column compares against retrospectively choosing the smaller *true* loss on every sample.

| $n$ | Samples | One | Three | Difference | Switch | Mean best of two minus switch |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 1,500 | .2077 | .2939 | +.0862 (.0031) | .2035 | −.0017 (.0004) |
| 10,000 | 600 | .2445 | .2738 | +.0293 (.0024) | .2272 | +.0095 (.0005) |
| 100,000 | 240 | .2649 | .2738 | +.0089 (.0028) | .2360 | +.0179 (.0008) |
| 1,000,000 | 32 | .2805 | .2776 | −.0029 (.0048) | .2435 | +.0249 (.0023) |

With the known slope, the differences at the same four sizes were +.0901, +.0213, +.0065 and −.0046, with paired standard errors .0030, .0024, .0028 and .0049. Neither target resolves the sign in the last row. At 100,000 the three-start procedure won on 43.75% of samples despite losing on average. At 1,000 the switching procedure lost to the retrospective choice on average. The theorem only asserts an eventual advantage and supplies no numerical error bound. [Both targets and unrounded results](../sim/greedy/thirds.csv).

From the simulation directory the following reproduces the experiment.

```sh
out=$(mktemp -d)
export OMP_NUM_THREADS=4
g++ -O3 -std=c++17 -fopenmp thirds.cpp -o "$out/thirds"
g++ -O3 -std=c++17 check_thirds.cpp -o "$out/check"
"$out/check"
for pair in '1000 1500' '10000 600' '100000 240' '1000000 32'; do
    set -- $pair
    "$out/thirds" "$1" "$2" 6875 > "$out/thirds_$1.csv"
done
python summarize_thirds.py "$out"/thirds_*.csv > thirds.csv
```

The [test](../sim/greedy/check_thirds.cpp) compares the implementation to an independent all-pairs edge check with Simpson integration on 1,500 random samples. It verifies the path search and mass allocations. The implementation uses the [unrestricted affine cut solver](../sim/greedy/affine.cpp). For a pilot of positive slope $b$, dilating the data and the domain by $\sqrt b$ gives the solver's required width parameter $bw^2/m$ for mass $m$. The intercept has no effect on split gains. The final comparison uses the exact squared error integral on each bin in original coordinates. This is a floating-point implementation of the one-sided limiting convention, without width pruning.

## 5. Why inserting the thirds afterwards fails

It is tempting to enforce the two thirds boundaries on the one-start output by adding cuts, then compare the result to the three-start forest via the [stopping lemma](greedy-refinement.md). The insertion step can have **infinite MISE** at every sufficiently large fixed $n$, even though both original risks are finite. The example uses $f=g=1/2+x$ and the one-sided convention. More generally it applies to any finite empirical refinement retaining the original cut locations and allocations and containing $1/3$.

Write $a=1/3$, $k=\lfloor n/4\rfloor$, $z=k/n$. On the root the gain from a split at $t$ with left proportion $u$ is
$$
G(t,u)=(t-u)\left(1-\frac{t-u}{t(1-t)}\right).
$$
At $(a,1/4)$ the gain is $5/96$, the $t$ derivative is positive and the $u$ derivative is negative. The function is strictly concave in $t$ for fixed interior $u$ since $(t-u)^2/(t(1-t))=u^2/t+(1-u)^2/(1-t)-1$. It is also strictly concave in $u$ at fixed $t$. Thus for all sufficiently large fixed $n$, $G(a,z)>0.04$, the $t$ derivative there is positive and $G(a,z)>G(a,i/n)$ for all integers $i>k$ up to $n$.

Place $k$ designated observations in $(0,0.01)$, one at $x\in(a-\delta,a)$ and all others in $(a,a+\delta)$. Here $x$ varies continuously, and $\delta>0$ may depend on the fixed $n$. For sufficiently small $\delta$ the unique best split is **at $x$ with the observation assigned to the right**. Indeed in the gap after the first cluster, $G(t,z)$ is increasing up to $x$. Earlier cuts have bias gain below $0.01/4$. All later gaps with both sides occupied lie within $\delta$ of $a$ and lose by the finitely many strict comparisons above and continuity. An empty right child cannot improve.

After imposing $a$, the bin carrying that observation has width $w\le a-x$ and empirical mass at least $1/n$. Its squared error is at least $1/(4n^2 w)$ for $\delta<1/(3n)$ by the bound $f\le 3/2$. Conditional on the other observations satisfying the placement conditions, the integral over $x$ diverges logarithmically. The placement has positive probability for every such $n$. This argument needs neither a tie at a deterministic cut nor any assumption on later greedy cuts.

Starting with thirds avoids the singularity because the procedure can always keep the initial equal bins. The switching rule also avoids having to take the union of two partitions. In both cases pilot loss is bounded by a feasible finite-cost path. The counterexample rules out controlling the signed comparison by a small expected cost of simply appending the two cuts. It does not establish either ordering of the original procedures.
