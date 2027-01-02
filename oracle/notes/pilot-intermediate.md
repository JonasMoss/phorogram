# One-cell moves for the reflected Gaussian pilot

**Paper argument, no Lean proof.** See the [AI referee report](../reviews/pilot-intermediate.md) for the proof and its dependencies. Use [pilot-second](pilot-second.md) (PS) §§1–2 and the stronger retained-span slope cutoff of §5. Use the word test, affine sampling estimates and physical comparisons of [intermediate-transfer](intermediate-transfer.md) (IT). No Lean proof is claimed.

For $f(x)=1+s(x-1/2)$, $0<s<2$, let $g$ be the same-sample reflected Gaussian pilot with any measurable bandwidth in $[c n^{-1/4},C n^{-1/5}]$ for fixed $0<c<C$. For deterministic grids
$$
n^{3/2}(\log n)^{18}\le G=o(n^2)
$$
the least occupied count among pilot minimizers obeys
$$
\Pr\{m_g^-\ge c_f n^{4/15}G^{1/5}\}\longrightarrow1.
$$
For deterministic bandwidths the matching mean upper bound follows from [normal-grid-count](normal-grid-count.md), Corollary 3. This is an order comparison only.

By PS Theorem 3 with the wider bandwidth estimate in [linear CV](linear-cv-grid.md), which also gives the mean bound for measurable choices, it suffices to consider $G\le n^{1.99}$. Use IT's logarithmic choice
$$
T=n^{1/3},\quad h=(n^2/G)^{1/5},\quad H=h^2,\quad
\nu=n/G,\quad b=\lceil h^4(\log n)^{12}\rceil,\quad
M=\lceil h^2(\log n)^4\rceil .
$$
Here $b$ is a sampling length in $y=nF(x)$. In particular $b=o(T^2)$, $b^{5/2}/n=O((\log n)^{-6})$, and $b$ may exceed $T$.

## Retaining enough crossings

Use PS §2 with the extra slope cutoff
$\eta=n^{-52/500}$ on retained spans, as in PS §5. The only grid requirements of that construction are that the grid permits bins of order $1/T$ and rounding on bounded windows of $t=TF(x)$ has error tending to zero. More explicitly, for the strip test a midpoint split in a bin of width $w\ge1/T$ has mesh error $o(w)$, the regular comparator has $1/G=o(1/T)$, and the local replacement mesh is $O(T/G)=o(1)$. The energy and crossing comparison of [mean-constant](mean-constant.md) uses that energy bound. There is no invocation of an equality between grid counts and free counts. Thus the same construction applies here. The bandwidth noise estimate loses $O_P(a n^{104/500-1/4})=o_P(1)$ of the length when bad cells are enlarged to the slowly growing groups of $a$ cells. End strips have negligible enlarged length as well.

In particular the modified fit $\widetilde H$ agrees with the original fit on retained spans, $n\int(\widetilde H-f)^2=O_P(T)$, and with high probability the retained spans contain at least $c_f T^2$ occupied downcrossings in $[1/4,3/4]$. On each such span heights are nondecreasing by the merge test since $g'\ge s/2$ there. A bin in the span lies wholly in it because the ends are original knots.

An additional deletion is useful because the direct $O_P(Tb)$ loss bound of PS §3 need not be negligible. Use the $\lceil T\rceil$ deterministic cells of PS. Discard cells outside the retained spans and cells within two cell widths of their boundaries. This costs $o_P(T)$ cells by PS §2 and the $O(T/a)$ endpoints. Among the remaining cells discard those where an interior bin value has
$$
|\widetilde H-f|>d_n=n^{-2/9}\log n
$$
at some point. A positive deviation persists at half its size for a full cell width to the right, a negative one to the left, by monotonicity and $s/T=o(d_n)$. These witness intervals have bounded overlap when one is chosen per offending cell. The number discarded this way is at most
$C T\int(\widetilde H-f)^2/d_n^2=O_P(T^{-1}d_n^{-2})=o_P(T)$.
Enlarge all deletions by one cell on each side to cover sampling blocks meeting them, since $b/n=o(1/T)$.

As in PS §2, any such random collection of $o_P(T)$ cells carries $o_P(T^2)$ upcrossings of the modified fit. In detail, cover it by $o_P(T)$ unit roots in $t$. For fixed smoothing width $r$ the normalized smoothed mass there is $o_P(1)/r$. The expectation of the normalized absolute approximation error summed over all roots is at most $O(r^{1/14})+o(1)$ by the leaf estimates of MC Theorem 2 with the PS comparator. Send $r$ to zero last. Alternation on the retained spans changes the count by at most a constant per resulting interval, hence $o_P(T^2)$ in total. This argument also pays for sampling blocks straddling the ends of the central interval.

## Sampling and grid moves

On surviving blocks the original heights differ from $f$ by at most $d_n$ and are bounded above and away from zero. The modified fit supplies the energy bound for IT's active-block tube estimate. Also $b d_n^2=o(1)$ as needed for the affine-clock likelihood ratio. The merge test for $g$ gives
$$
0<a_{i+1}-a_i\le (s+\eta)(l_i+l_{i+1})/G
$$
for consecutive occupied bins in a retained span of heights $a_i$ and widths $l_i$ cells. Equality of heights would allow a neutral merge. Thus complete bins of a sampling block vary by $O(b/n)$ in height, giving the same common affine clock to accuracy $O(b^2/n)$ as IT §2. For a boundary bin only its segment inside the block is needed for the clock. The entire bin lies in the retained span, so the physical split test in IT §3 holds with $s/2$ in place of $s$, by the lower bound on the difference of pilot means. This justifies both the boundary-bin removal and the end-gap forcing. All clock, contamination and word estimates are simultaneous before choosing the spans, the fit or the bandwidth. They yield $\gtrsim T^2/M$ clean passing words, with disjoint trimmed spans of at least $0.85M$ gaps between actual knots.

It remains to verify IT (1) for the moved knots. The adjacent comparison follows from the last merge bound. For two bins $i<j$ of counts at least $H$ use IT's simultaneous one-cell translation of the intervening knots. No count changes. In units $n^2/G$ times the physical loss the extra pilot term up to an additive constant is
$$
-\frac{2n}{G}\sum_r k_r\,\overline{(g-f)}_r .
$$
Couple the uniform averages in an old and a new bin by the same relative position between their endpoints. The position moves by at most $1/G$, so the average changes by at most $\eta/G$, also for the two bins changing width. The total affected count is $O(b)$. Thus for either move the new error in the cost difference is $O(n\eta b/G^2)$. In the comparison of $\alpha_i=1/(\nu a_i)$ with $\alpha_j$ divide by $v_i v_j(v_i+v_j)\asymp\nu^3$ where $v_i=\nu a_i$. The extra error becomes
$$
O(\eta h^{-5}b)=o(H^{-1}),
\qquad
\eta b/h^3=O(n^{-52/500} h(\log n)^{12})=o(1).
$$
All other errors in IT §3 are unchanged. In particular the block parameter can still be chosen on its deterministic mesh nearest $s/(h^5a_*^3)$ using the first complete height $a_*$. Hence the word test gives at least $c_f M/h$ occupied bins on each trimmed span. Summing proves the claim since $T^2/h=n^{4/15}G^{1/5}$.

The argument relies on the retained-span crossing comparison and the uniform word test. It requires a quantitative slope cutoff for the translation step. Mere convergence of PS (1) does not supply that rate. [Two sampling scales](grid-four-thirds.md) now reach $G=n^{4/3}$.
