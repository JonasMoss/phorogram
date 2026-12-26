# The grid around the four-thirds power

**Update.** [The middle grid argument](grid-middle.md) extends the order result for both fits down to $n^{3/4}$.

[AI referee report](../reviews/grid-four-thirds.md)

**Conditional paper argument, no Lean proof.** For $f=1+s(x-1/2)$,
$0<s<2$, a deterministic uniform grid and
$$
 n^{.0995}\le h=(n^2/G)^{1/5}\le n^{.135},
$$
the least occupied count for the oracle or same-sample reflected
Gaussian pilot satisfies
$$
 \Pr(m^-\ge c_f T^2/h)\to1,\qquad \mathbb E m^-\asymp_f T^2/h,
 \qquad T=n^{1/3}.
$$
Allow measurable bandwidths in $[c n^{-1/4},C n^{-1/5}]$ and the
[dyadic CV rule](linear-cv-grid.md). The upper bound is the shell
argument there. At $G\asymp n^{4/3}$ the scale is $n^{8/15}$.
We combine [drift](grid-gap.md) with [short chains](gap-chain.md).
On a long block most contacts have reliable ranks even if almost
every short word contains an unreliable one. Use that block only
for slope statistics. Use shorter blocks to test splits.

## 1. Which slopes need removal?

Use $\alpha=G/(na)$ for fitted height $a$, $H=h^2$. Remove the union
over reduced rationals $p/q$ with $q<\eta h$ of
$$
 |\alpha-p/q|\le W_q=3/H+1/(h q^2).                         \tag{1}
$$
Here $\eta>0$ is a small fixed constant. Outside this set both
rotation bounds [RF](renewal-fifth.md) (7) hold for $\alpha$ itself.
Dirichlet with bound $\lfloor H\rfloor$ gives a denominator at least
$\eta h$ and RF's full-block argument gives the first test with
$B_0$ large depending on $\eta$.

For the weighted test consider lattice points $(l,m-l\alpha)$ in
$[-D,D]\times[-B_0/h,B_0/h]$. Once they span two dimensions their
count is $O(D B_0/h)$ by triangulating the hull with all points
(each triangle has area at least half and $j$ points give at least
$j-2$ triangles). Thus all dyadic shells $D/2<l\le D$ with this
property contribute $O(B_0)$ in total. In the largest remaining
box all points lie on one line. Nonzero points are multiples of a
primitive vector $(q,p-q\alpha)$, $q>0$. Up to rank $R$ their
positive-index weighted sum is at most $2\sqrt R/q$. For
$q\ge\eta h$ use $R=H$. Otherwise being outside (1) permits
$R=B_0 q^2$. This proves the second test.

## 2. Sampling and robust crossings

Start with [pilot intermediate](pilot-intermediate.md) § Retaining
enough crossings, also applicable to the oracle by taking $g=f$.
Use $d_n=n^{-.26}$ in the cell deletion there since $T d_n\to\infty$
and $T^{-1}d_n^{-2}=o(T)$. We retain at least $\gamma T^2$ central
downcrossings with high probability and at most $C_f T^2$ by the
same crossing law. Use $B=n^{.49}$ in the drift lemma.
We need only count bad interior crossings in short bins
$k\le C_1 h^3$ with $C_1$ fixed independently of $\eta$. Longer
bins have the automatic split test. Knot crossings cost at most $2m^-$.

Use deterministic blocks of length $b=n^{.485}$ in $y=nF(x)$.
Enlarging deleted cells as in the pilot argument pays for partial
blocks. The active block count is $O_P(T^2\sqrt{\log n/b})$ by
[IT](intermediate-transfer.md) §2 since $d_n\sqrt b=o(1)$.
Short boundary bins cost $O(h^{3/2}\log^2 n)$ crossings per block
by IT item 1 with fixed tolerance from the window occupancy bound,
including contaminated crossings. This gives $o_P(T^2)$ in total.
For complete bins use IT's common affine clock of mesh $n^{-5}$
with slope within $O(d_n)$ of one. Its error $O(b^2/n)$ is smaller
than $\rho=C B^2/n$, covering the required margin in $u=nx$.

Contaminated ranks per clock now number
$O(\rho\sqrt b\log^2 n+\log n)$ simultaneously with high probability.
Stop after the same $O(\sqrt b\log^2 n)$ predictable eligible trials
as IT item 2 and apply a binomial tail with this larger mean. Maximum
window occupancy stays bounded since $\rho=O(n^{-.02})$. Thus both
deletions and list discrepancies total $o_P(T^2)$. Count robust
actual crossings using the **full nominal list** for spacing estimates.

For $h^3\le R\le n^{.475}$ group nominal returns into consecutive
chunks of $M=\lfloor\sqrt R\rfloor$ points. A fresh Borel chunk
spans more than $LR$ with probability $O(1/\sqrt L)$ by truncating
the gaps and bounding the chance of any larger gap. For $1\le r\le R$
the chance some interval of length $r$ contains $\delta M$ points is
$$
 O(\delta^{-1})\exp(-c\delta M/\sqrt r)                    \tag{2}
$$
for $\delta M\ge10$. Such a cluster contains a full group of
$\lfloor\delta M/3\rfloor$ consecutive points from a deterministic
grouping. All internal gaps must be at most $r$. Use independence
and the Borel tail. For failure probability $p$, points in failed
chunks number at most $p$ times the total nominal count plus
$$
 O_P(M J_{\rm act}+\sqrt{M J_{\rm act} T^2\log n})
$$
including unfinished chunks, where $J_{\rm act}$ counts active blocks.
Use IT item 3 (independent chunks under the rate change,
$b d_n^2=o(1)$), summing by Cauchy–Schwarz. This error stays
$o_P(T^2)$ after summing over $O(\log n)$ scales. Tests are
simultaneous over clocks and rank intervals before selecting the fit.

## 3. Counting visits

Within a chunk of span at most $LR$ the slopes of **short** bins
meeting its retained points vary by at most
$$
 C(LR+h^3)/h^5 .                                          \tag{3}
$$
Sum the adjacent merge bound between the two extreme bins, including
their lengths. For one rational interval of radius $W$, drift covers
its robust crossings on this span by $K$ rank intervals of length
$K\max(h^3,2Wh^5)$ when $2Wh^5\le B$.

**Large denominators**, $\sqrt h\le q<\eta h$. All radii are at most
$4/H$ and centers are separated by at least $1/(\eta h)^2$.
Take $R=h^3/\eta$. Choose $L$ large, then $\eta$ sufficiently small.
By (3) at most one center can contribute on a passing chunk.
Its intervals have length at most $C h^3$. For any fixed small
$\delta$ the bound (2) tends to zero as $\eta\downarrow0$ with
$r=C h^3$. Outside failed chunks the fraction lost is at most
$K\delta$. Thus the normalized loss can be made arbitrarily small
with high probability using the crossing upper bound in §2.

**Smaller denominators.** Group $Q\le q<2Q$ dyadically below
$\sqrt h$. Centers have spacing at least $1/(4Q^2)$ and
$W_q\le 4/(hQ^2)$. Write $D=h^4/Q^2$. If $D<n^{.47}$, take
$$
 R=\min(n^{.475},D n^{.003}),\qquad L=(\log n)^6 .
$$
Then (3) permits at most one center since $LR/(hD)=o(1)$.
Covering lengths are at most $C D$. Use (2) with
$\delta=(\log n)^{-2}$ and $r=CD$. Summing these losses and
failures over all dyadic groups costs $o_P(T^2)$.

**Wide intervals**, $D\ge n^{.47}$. Use drift directly with
$B'=n^{.47}$, weakening the margin requirement. Across the surviving
runs the sum of slope ranges is $O(n/h^5)$ by summing the adjacent
merge bound over disjoint bins of total physical length at most one.
There are $O(T)$ runs (use all complete bins of maximal surviving cell runs, including
bins crossing internal sampling-block boundaries when summing variation).
Short bins across run boundaries were already discarded. Thus at most
$O(T+Q^2 n/h^5)$ center-run incidences are possible. Each incidence
costs $O((1+D/B')\sqrt{B'}\log^2 n)$ by drift, subdividing into
pieces of width $B'/h^5$, and its affine crowding corollary.
Dividing by $T^2$ gives at most
$$
 C\log^2 n\left(\frac{h^4}{T\sqrt{B'}}
       +\frac{n^{1/3}}{h\sqrt{B'}}\right)=o(1/\log n),
$$
since $.54<1/3+.235$ and $.0995+.235>1/3$.

Thus a fixed positive fraction of central crossings satisfy the
good-slope or long-bin condition unless the count already suffices.
Apply [the chain argument](gap-chain.md). This leaves the leading
constant and ratio one unresolved in this regime.

The range here is $n^{53/40}\le G\le n^{1.5025}$. Since
$(\log n)^{18}=o(n^{.0025})$, combining with [the earlier pilot
and oracle bounds](pilot-intermediate.md) covers every deterministic
$n^{53/40}\le G=o(n^2)$ by splitting into the two subsequences.
