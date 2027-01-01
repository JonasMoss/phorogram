# Occupied counts through the fine-grid range

**Theorem proved in Lean.** For every nonuniform $H^1[0,1]$
density with $0<\lambda\le f\le M$, let $m^-$ be the least occupied
count over the exact grid minimizers of integrated squared error.
For every $\varepsilon>0$ there is $c>0$ such that, eventually,
$$
 \sup_{G\ge 1}\Pr\{m^-<c\min(G,n^{4/15}G^{1/5},n^{2/3})\}
 \le\varepsilon .
$$
The grid is deterministic. The matching mean order follows by taking
$\varepsilon=1/2$ and using [AllUpper](../lean/GridH1/AllUpper.lean),
which also gives the upper tail by Markov. The lower constant in
probability may depend on the failure budget. This does not settle
the greatest count among ties or the case of zeros.

This extends [the lead in §2](grid-research-leads.md) in two ways.
We use a larger radius for the run and swing tests while keeping the
original radius for occupation. For the smallest denominators we use
bounded variation of the fit to locate the sites directly. The paper argument below motivated the formal proof. Two independent AI referees checked the new fine-grid
argument ([arithmetic and assembly](../reviews/count-gap-new-ref.md),
[occupation and swings](../reviews/occupation-ref.md)). Their scan and
mesh clarifications are incorporated below.

## Lean proof

[FullCount](../lean/GridH1/FullCount.lean) proves `grid_count_full` for the
mean and `grid_count_full_probability` for both tails. The constants
are fixed before $n$ and $G$. The event can depend on $G$.
[AllScale](../lean/GridH1/AllScale.lean) joins the coarse and quadratic
ranges to the intermediate estimate `fine_grid_lower`.

The formal proof makes three changes to the argument below.

* [RecursiveTube](../lean/GridH1/RecursiveTube.lean) bounds the occupation
  charge by a random term plus $8\cdot4^r B_*+48(3/4)^r D$ for every
  integer $r\ge0$. One first chooses $r$ to make the energy term small.
  [SparseLimit](../lean/GridH1/SparseLimit.lean) then gives a site bound
  directly from the number of visited cells, using near hits to pay
  for ancestors. This suffices in place of the precise bound (2).
* [ProbeBudget](../lean/GridH1/ProbeBudget.lean) pays for every choice of
  offsets on all selected parents. [TwoRadius](../lean/GridH1/TwoRadius.lean)
  combines the edge and interior counts, and
  [WidthBand](../lean/GridH1/WidthBand.lean) eliminates the auxiliary scales.
* [WidthChoice](../lean/GridH1/WidthChoice.lean) chooses the middle width
  as $\min(w_1,eHw_3/(64K))$, where $K$ is the spacing constant.
  [WidthScale](../lean/GridH1/WidthScale.lean) controls the shortest width
  and shows that the first cap forces $H$ above the logarithmic threshold
  in [CappedSites](../lean/GridH1/CappedSites.lean).
  [FineAssembly](../lean/GridH1/FineAssembly.lean) combines six failure
  bounds, including [DyadicSupply](../lean/GridH1/DyadicSupply.lean) and
  the nonresonant estimate.

## Paper argument

**Coarse grids.** For completeness, when $1\le G\le n^{1/3}$ taking
every grid cell as a bin gives expected loss at most
$\int|f'|^2/G^2+G/n\le C_f/G^2$. Indeed the squared bias on each cell
is at most $G^{-2}$ times its derivative energy by Cauchy–Schwarz,
and the variance sum uses $\sum p_i(1-p_i)\le1$ for the cell masses.
Merge consecutive empty bins of a least fit without changing loss.
There remain at most $2m^-+1\le3m^-$ bins. By
[few_bins_loss](../lean/GridH1/FewLoss.lean) its loss is at least
$c_f/(3m^-)^2$. Markov's inequality gives
$\Pr(m^-<tG)\le9 C_f t^2/c_f$ uniformly. In this range the minimum
in the theorem is $G$ and the upper bound is deterministic.

## Scales and supply

By [CountOrder](../lean/GridH1/CountOrder.lean) and
[FineLower](../lean/GridH1/FineLower.lean) we can work with
$n^{3/4}\le G\le n^2$. Write
$$
 T=n^{1/3},\quad h=(n^2/G)^{1/5}\le n^{1/4},\quad
 \nu=n/G=h^5/n,\quad q=n/h^3,\quad S=T^2/h.
$$
We give the proof for $h,n$ sufficiently large independently, with
all thresholds depending only on the density and budgets. The bounded
range $h<h_0$ then follows from the quadratic theorem with
$G\ge h_0^{-5}n^2$. Small-order estimates below refer to $h,n\to\infty$
in the displayed range.

Use the patch $[A,B]\subset(0,1)$, slope $a\ne0$, exceptional set $O$
and supply $\gamma bT^2$ from
[strip_spot_full](../lean/GridH1/StripEvent.lean). Put
$$
 Q=\lceil Jq\rceil,\quad H=\sqrt{\nu Q},\quad
 \xi=H/Q,\quad V=HG/T,\quad b=H/4.
$$
Fix $J$ sufficiently large depending on $f,a$, with
$\sqrt J\ge16(M+1)$ and $J^{5/2}\ge4/|a|$, so $H\ge 16(M+1)\nu$
and $\xi\le1/4$. Indeed $\nu\le h$, $H\asymp_J h$,
$\xi\sqrt{Q/\nu}=1$, and $\xi\le |a|nQ^2/(4G^2)$ by
$\sqrt{\nu/q}=nq^2/G^2$. Also $Q/G=O_J(h^2/n)$,
$QS/V=\sqrt{Q/q}$, and $b=o(T)$.

Throughout, $P$ denotes a fitted density, with the half-open bin
convention. Write $F$ for the true CDF, $s_i=F(i/G)$, $N$ for the
sample counting measure in probability time and
$$
 d(x)=N([0,F(x)))-n\int_0^xP,\qquad
 u(F(x))=\sqrt n\int_0^x(P-f).
$$
The energy $D=\int_0^1|u'|^2\le n\int(P-f)^2/\lambda$ has a common
$O_P(T)$ upper bound for all minimizers by
[grid_cheap_all](../lean/GridH1/Energy.lean). Thus
$d(x)=N([0,F(x)))-nF(x)-\sqrt n\,u(F(x))$.
All subsequent random bounds are simultaneous over fits and the
indicated selections for each fixed grid.

Let $w_3=\min(c_3h^3/n,c_0/T)$ for arbitrary fixed positive constants
to be specified. At a dyadic probability length $\ell\asymp h^{5/2}/n$
we have $\ell=o(w_3)$, since $h^{5/2}\le n^{5/8}$.
By [grid_near_nodes](../lean/GridH1/NearNodes.lean) the observations
in the supply meet $O_P(\sqrt{T/\ell})=o_P(T^2)$ leaves, using
$b\le\sqrt{n\ell}$. Apply
[certified_transfer_dyadic](../lean/GridH1/CertifiedBlocks.lean)
with $d_0=\lfloor Gw_3/2\rfloor$. Indeed $Gw_3\to\infty$,
$(d_0+2)/G\le w_3$, $\ell\le\lambda(d_0-1)/G$, and the bin certificate
is supplied by the same patch theorem with trim two. With
$k=(M+1)\nu$ this gives, except with probability tending to zero,
$$
 \gamma bT^2\le (16b+2Qk)m^- + kZ + o_P(bT^2),
$$
where the error pays $6b$ per leaf and $(M+2)n\int(P-f)^2$.
Here we use a [strict least fit](../lean/GridH1/StrictChain.lean).
$Z$ counts its certified sites with trim $Q$, radius $H$ and witness
distance $w_3$. They are distinct grid indices, in occupied bins in
the patch with the slope certificate and fitted height at most $M+1$,
and have witnesses $y\in[A,B]\setminus O$ within $w_3$.
Dividing by $k$ and using $H/\nu=Q/H$ gives
$$
 \sigma V\le C Q m^-+ Z,\qquad \sigma=\gamma/(8(M+1)). \tag{1}
$$

## From few leaves to few sites

Use dyadic probability cells $(l,r]$. At any fixed dyadic length
$d_*\le 2/T$, put $U_*=\sqrt{T/d_*}$. Suppose the times $s_i$ of a
selection of sites with $|d(i/G)|\le H$, $0<i<G$, occupy $A_*$ cells,
with $B_*$ nodes counting those cells and all their ancestors once.
Assume $\lambda/G\le d_*$. We claim the count divided by $V$ is at most
$$
 o_P(1)+C_f\frac{B_*+\sqrt{A_*D}}{U_*}. \tag{2}
$$
The negligible term is common to all selections at this depth.

Use the disjoint intervals $(s_i,s_i+\lambda/G]$. Discard those of
energy above one, at most $D$, and those whose half-open count
$N([s_i,s_i+\lambda/G))$ exceeds $H$. The latter cost at most $n/H$,
which is $o(V)$ for $h\le n^{1/6}$ since $n/(HV)=T/Q$.
For larger $h$, each count is binomial of mean $\lambda\nu\le H/16$,
so a Chernoff bound and $G\le n^2$ give no such discards with high
probability. Also $T/V\to0$ since $V\ge qS$.
On retained intervals the drift stays within $3H$ by monotonicity of
counts and $\sqrt{n\lambda/G}\le H$, as in
[GridTube](../lean/GridH1/GridTube.lean). Adding right neighbors to
the occupied cells at most doubles both $A_*$ and $B_*$ because
their ancestors are equal or adjacent.

Charge cells of energy at most one to
[occupation_tree](../lean/GridH1/OccupationTree.lean), subdividing
only failures into both children and repeating. At level $j$ below
the starting depth, the passing cells and their ancestors have at
most
$$
 2B_*+\sum_{i=1}^j\min(2^{i+1}A_*,2D)
$$
nodes, since each level has at most $D$ failures. Unresolved volume
after level $j$ is at most $Dd_*2^{-j}$. The occupation bound at that
level charges per node $O(H\sqrt{d_*2^{-j}/n})$ plus the same scale
times a random variable of mean $O(1+\log n)$. Summing the countably
many bounds uses only a geometric series for the random terms. For
the added nodes, interchange sums and split at $2^i A_*\simeq D$ to
get $\sum_{i\ge1}2^{-i/2}\min(2^i A_*,D)\lesssim\sqrt{A_*D}$
(also when $D<A_*$). Divide the volume by $\lambda H/T$ to obtain
(2), since $U_*\gtrsim T$. In particular $B_*/U_*$ arbitrarily small
suffices on an event $D\le C_\varepsilon T$.

## A run estimate with a separate swing radius

Fix arbitrarily small site and failure budgets. For a deterministic
$w\le c_0/T$ with $Q/G=o(w)$, set $U=\sqrt{T/w}$. We will use
[few_band_runs](../lean/GridH1/FewBandRuns.lean) with a chosen
$\rho>0$ to cover the sites under consideration by at most $\rho U$
runs. The run radius $H'$ may exceed $H$. In each run use exactly the
conditions of [RunSelection](../lean/GridH1/SwingLoss.lean) at
width $w$, radius $H'$ and margin zero. The sites themselves must
still satisfy the original bound $|d|\le H$.

For the sites within $2w$ of either run end choose $w\le d_*<2w$
dyadic. They occupy $O_f(\rho U)$ cells because $F$ is Lipschitz.
For any fixed integer $r>0$, the bottom $r$ levels cost
$O_f(r\rho U)$ nodes. The rest cost $O_P(2^{-r/2}U)$ by applying
grid_near_nodes at length $2^rd_*$ to the selected sites, since
$n w\gg H^2$. Thus (2) pays the edge budget by first choosing $r$
large and then $\rho$ small.

For interiors choose a dyadic parent length
$\lambda w/2< b_0\le\lambda w$, a large fixed power of two $L$,
and
$$
 d_*=b_0/L,\qquad Q'=\lceil Gd_*\rceil,\qquad
 H'=\sqrt{\nu Q'},\qquad U_0=\sqrt{T/b_0}.
$$
Thus $nd_*\le (H')^2\le2nd_*$ eventually, $H'\ge H$,
$2Q'/G\le w$ and $U_*=\sqrt L\,U_0$.
The parents containing selected interiors and all their ancestors
cost $O_P(U_0)$ nodes by grid_near_nodes, with constants independent
of $L,c_0$. Parents with energy above $1/(4L)$ contribute at most
$4L^2D$ occupied children of length $d_*$. On every remaining parent
$I=(l,r']$, the oscillation of $\sqrt n\,u$ is at most $H'/2$.

Here is the local test on such a parent. Use the deterministic indices
$i$ with $s_i\in I$, $i+2Q'\le G$, $s_{i+2Q'}\le r'$. For an integer
$j$ probe at those indices satisfying
$$
 |X_i-jH'|\le2H',\qquad X_i=N((l,s_i))-n(s_i-l).
$$
Rounding $(\sqrt n\,u(s)-N([0,l])+nl)/H'$ at any one selected
interior time $s$ gives an integer $j$ for which the drift differs
from $X_i-jH'$ by at most $H'$ throughout the parent. Thus every
eligible selected site is a probe. No probe for this $j$ can have a
[clock swing](../lean/GridH1/ClockSwing.lean) at $Q',H'$.
Indeed the two successive centered counts in $(20,22)H'$ and
$(-50,-48)H'$ force drift above $2H'$ then below $-2H'$.
Both endpoints are within physical distance $b_0/\lambda\le w$ of
the original selected interior site, so
[RunSwing.edge](../lean/GridH1/RunSwing.lean) contradicts its
distance at least $2w$ from both ends. We use that site's witness
and run, regardless of which other runs meet this parent.

Under unconditioned Poisson sampling, for each fixed $j$ scan probes
from left to right, trying the first available one, stopping at
success and resuming after a failure at the **first** probe with
index at least $i+2Q'$, if any.
The probability of at least $k$ failed trials is at most $e^{-pk}$
for some $p>0$ depending only on $f$. Indeed each chosen index is
determined by the past strictly before $s_i$ and its swing uses
$[s_i,s_{i+2Q'})$ with success probability at least $p$ by
clockSwing_chance. Sum over possible next indices and iterate.
All tests use only increments inside $I$. Let $Y_I$ be the maximum
number of failed trials over all integers $j$. The maximum is
measurable and finite. A probe implies
$|j|\le 2+\max_i|X_i|/H'$. The martingale maximal inequality for
centered Poisson increments gives
$\Pr(\max_i|X_i|>zH')\le nb_0/(zH')^2\le L/z^2$.
Taking $z=e^{pk/3}$ and union bounding the remaining offsets gives
$$
 \Pr(Y_I\ge k)\le C(1+L)e^{-2pk/3}.
$$
Consequently for fixed $0<t<2p/3$ the marks
$tY_I-\log(C_t(1+L))$ have exponential moment at most one.
Use zero outside the tree. By
[marked_leaves](../lean/GridH1/MarkedLeaves.lean), after conditioning
on sample size, the sum of $Y_I$ over the selected good parents
is $O_P(U_0\log(2L)+1+\log n)$, with constants independent of
$L,c_0$. This pays for data-dependent offsets and selections.

At the chosen offset every trial fails. Charge to each trial only
the probes in $[i,i+2Q')$, including the trial itself. Together these
groups cover all probes. Each group spans at most $2MQ'/G\le4Md_*$ in probability
time. Ineligible final indices in the parent also lie within this
distance of its right end, using $s_G=1$. Hence $O_f(1+Y_I)$
children cover all selected interiors on a good parent.
Charging $\log_2 L$ additional levels per occupied child gives
$$
 \frac{B_*}{U_*}
 = O_P\left(\frac{\log^2(2L)}{\sqrt L}
      + L^{3/2}\log(2L)\sqrt{c_0}\right)+o_P(1),
$$
using $T/U_0=\sqrt{Tb_0}\le\sqrt{c_0}$.
Choose $L$ large, then $c_0$ small. This proves the desired interior
estimate via (2). All constants in these choices precede the
arithmetic covering below.

## Covering the resonances

For certified sites let $u_b=\nu P(i/G)$ be the bin rate.
[BadHeight](../lean/GridFine/Heights.lean) means that for some
integers $r,p\ge1$,
$$
 r\le4/\xi,\qquad |u_b r-p|<32/(rH).
$$
In particular the fitted height differs from $p/(\nu r)$ by less
than $32/(\nu r^2 H)$, and $r\ge1/(2(M+1)\nu)$ since $H\ge64$.
Set $e=|a|/4096$. Use the three widths
$$
 w_1=\min(C_1 h^4/n,c_0/T),\quad
 w_2=\min(h^{7/2}/n,c_0/T),\quad
 w_3=\min(c_3 h^3/n,c_0/T).
$$
Here $C_1$ is large and $c_3$ small. The widths are eventually
nonincreasing, $Q/G=o(w_3)$ and $Gw_3^2\to\infty$ by
$G/T^2\ge n^{1/12}$ and $G h^6/n^2=h$.

Take the constant $L_0$ from few_band_runs at $e$, the chosen
$\rho$ and the desired failure budget. For $w=w_i$ set $v=ew$,
$\eta=ew$ and require $\kappa\nu R_i^2 w_i\le1$. A sufficiently
large $\kappa$ makes the spacing inequality in
[BandGeometry](../lean/GridH1/BandRuns.lean) strict at every dyadic
width $z\le L_0w$, since
$2|a|(z+(z+w)/8)+v<\kappa w/4$. Flatness holds with equality.
The mesh test $(M+1+2ew)\nu\le n|a|w^2/32$ follows from
$Gw^2\to\infty$.
The chord and depth tests require
$n(2e w)L_0w\le H'$ and $n|a|w^2/32\le H'$. Both follow on decreasing
$c_0$ if needed since
$$
 \frac{nw^2}{H'}\le\sqrt{2L/\lambda}\,(Tw)^{3/2}.
$$
The other hypotheses hold because $H'\to\infty$, $nw\to\infty$,
$w\to0$, $1+\log n=o(U)$ and $2T\le G\le n^2$.
Thus few_band_runs applies at $Q',H'$ to **any subset** of the
original certified sites in each band. Their witnesses remain valid
and their drift still has bound $H$.

Choose $\nu R_i^2=1/(\kappa w_i)$ for $i=1,2$ and $R_3=4/\xi$.
Choose $c_3$ with $16\kappa c_3(J+1)\le1$, since $\nu R_3^2=16Q$.
Use the first cutoff containing $r$. The test
$ew_i\nu r^2H\ge64$ permits
[lifting](../lean/GridH1/ThreeBands.lean) to $[R_i,2R_i)$ by
multiplying numerator and denominator by $\lceil R_i/r\rceil$.
For rows two and three the test holds eventually since
$H w_i/w_{i-1}\gtrsim h^{1/2}$, also with the common cap.
For row one without the cap it follows from
$eC_1\sqrt J\ge256(M+1)^2$ and the lower bound on $r$.
No ordering of the cutoffs is needed.

### The capped first row

The remaining sites have $C_1 h^4/n\ge c_0/T$, hence
$h\gtrsim n^{1/6}$, and $\nu r^2<K T/H$ for $K=64/(ec_0)$.
We show that they meet $o_P(T)$ probability cells of dyadic length
$d_*\in[1/T,2/T)$. Their ancestors then cost $o_P(T)$ nodes by
counting the bottom $j$ levels separately and bounding the rest by
$O(2^{-j}T)$ for each fixed $j$. This suffices by (2).

First, the [merge contraction](../lean/GridH1/RunHeights.lean)
implies $\operatorname{TV}(P)\le2\operatorname{TV}(f)$ by summing
over adjacent bins and taking ordered points realizing the true bin
averages. Use the left limit at 1. Thus for any fixed $B_0\ge1$ the
cells on which $|P-f|>B_0/T$ somewhere (pulled back by $F^{-1}$)
number at most
$$
 6\operatorname{TV}(f)T/B_0+
 4M T^3\int(P-f)^2/B_0^2.
$$
Indeed either the variation exceeds $B_0/(2T)$, or the discrepancy
exceeds this threshold on the whole cell of physical length at least
$1/(MT)$. This cost divided by $T$ becomes arbitrarily small in
probability as $B_0$ increases.

On all other cells use the witness $y$ within $w_3\le c_0/T$ of
the site. By [Calm](../lean/H1Counts/Inject.lean),
$|f(x)-f(y)|$ lies between $7|a||x-y|/8$ and $9|a||x-y|/8$
for every $x\in[A,B]$. Therefore
$$
 |f(y)-p/(\nu r)|\le (B_0+2|a|c_0)/T + 32/(\nu r^2H).
$$
For a fixed pair all such witnesses have diameter at most $16/(7|a|)$
times this right side. Enlarging by $w_3$ and mapping by $F$,
they give at most $O_f(1+B_0+c_0+T/(\nu r^2 H))$ possible cells.
For each relevant $r$ there are $O_f(\nu r)$ numerators because
$p\le(M+1)\nu r+1/2$ and $\nu r$ is bounded below. Summing to
$R=\sqrt{KT/(\nu H)}$ gives
$$
 O_{f,B_0,c_0}(T/H + T(1+\log n)/H)=o(T),
$$
using $\sum_{1\le r\le R}\nu r\lesssim \nu R^2$ and polynomial
$R$. This proves the asserted sparsity by first fixing $B_0$ and
then letting it increase. The cap is essential to this step because
it ensures polynomial growth of $H$.

## Assembly

Fix a failure budget and split it among (1), the three run events,
the occupation and mark estimates, the capped row and the nonresonant
estimate. There are only finitely many choices of starting depths,
and (2) already sums its refinement errors. Apply the run argument
with site budgets small enough that all three rows and the exceptional
sites together cost at most $\sigma V/4$. The order of choices is
$J$, the edge parameters $r,\rho$, the interior factor $L$, the
run constant $L_0$, then $\kappa,c_0,C_1,c_3$, all before $n,h$.
The constants in the tree, energy and mark bounds used in those
choices are uniform in the deterministic depths.

The remaining certified sites are a subset of the nonresonant slope
sites by the inclusion in the proof of
[certified_split_of_cover](../lean/GridH1/CertifiedSplit.lean).
We use only that inclusion since the capped first row was treated
separately.
By [strict_nonresonant_probability](../lean/GridH1/StrictPhaseSites.lean)
these cost at most $Q(C_\delta(2m^-+1)+\delta S)$ for arbitrary fixed
$\delta>0$, since the strict fit has at most $2m^-+1$ bins. Its walk
conditions were checked at $Q,\xi,H$ above, independently of $Q',H'$.
Choose $\delta\sqrt{J+1}\le\sigma/4$. Equation (1) now yields
$V\lesssim Q(m^-+1)$, hence $m^-\gtrsim S$ since $S\to\infty$.
All estimates hold for sufficiently large $h,n$ with fixed budgets.
Combining the other ranges as at the start proves the claim.

## What holds for densities with zeros

All of this is proved in Lean, for deterministic grids and every nonuniform $f\in H^1[0,1]$. Zeros are allowed. Write $m^-$ for the least and $m^+$ for the greatest occupied count, and $T=n^{1/3}$.

| Range | Bound | File |
|---|---|---|
| $n^{3/4}\le G\le n^2$ | $m^-\ge c_f\,n^{5/12}/(1+\log n)$ | [WideLower](../lean/GridH1/WideLower.lean) |
| $C_fn\le G\le n^2$ | $m^-\ge c_f\,n^{1/6}G^{1/4}/\sqrt{1+\log n}$ | [EdgeLower](../lean/GridH1/EdgeLower.lean) |
| $G\ge C_fn$ | $m^-\ge c_f\,n^{2/3}/(1+n/\sqrt G)$ | [FineLower](../lean/GridH1/FineLower.lean) |
| all grids at once, also for the uniform density | $\mathbb E\sup_Gm^+\le C_fn^{2/3}$ | [FineUpper](../lean/GridH1/FineUpper.lean) |

The lower bounds hold in mean and with probability tending to one, uniformly in $G$. So $\mathbb Em^-\asymp\mathbb Em^+\asymp n^{2/3}$ for $G\ge Dn^2$, for each fixed $D>0$.

**Ideas.**

* *Supply.* The sample alone has at least $\alpha T^2$ places near which the fitted cumulative count crosses the empirical one with a margin $\beta/n$, for every minimizer at once ([StripEvent](../lean/GridH1/StripEvent.lean)). So it is enough to bound the number of crossings in one bin.
* *FineLower.* Between two crossings in one bin there is a grid point where the drift is small and has the sign that makes a cut at this point profitable, unless one crossing is within $w=\sqrt{24M/(|a|G)}$ of an end of the bin. So at most one crossing is interior. Crossings are at least $\beta/(Mn)$ apart, so the two end strips hold $O(1+wn)$ of them ([CrossPack](../lean/GridH1/CrossPack.lean)).
* *EdgeLower.* The crossings in an end strip force visits of a random walk to a band of bounded height on an auxiliary grid of mesh $1/(N_fn)$. A walk of $D$ steps makes $O(\sqrt{D\log n})$ such visits outside of an event of polynomially small probability, and here $D=O(n/\sqrt G)$. A union bound covers all lines ([FastHits](../lean/GridH1/FastHits.lean), [EdgeOccupation](../lean/GridH1/EdgeOccupation.lean)).
* *FineUpper.* Round the knots $i/\lceil T\rceil$ down to the grid. Each rounded bin lies between two fixed intervals, so one random variable of mean $O_f(T)$ bounds $n$ times the least loss for all grids with $G\ge4T^2$. A histogram with loss $L$ has at most $O_f(T^2)+24T\,nL$ occupied bins.

## Two shortcuts that fail

* **Count the bins in resonant bands one by one.** For a strict fit the number of bins with a height within $v/2$ of a fraction $p/(\nu d)$, $R\le d<2R$, is bounded through the variation of $f$ ([VariationBands](../lean/GridH1/VariationBands.lean)). Multiplied by the worst number $Q$ of sites per bin this bound is at least of order $G$, whatever $Q$ is ([resonanceCost_floor](../lean/GridH1/Resonance.lean)). At $G=n^{4/3}$ the supply of sites is only $n^{17/15}$. So the sites must be counted along a whole run of bins near one fraction, as above.
* **Use only the cancellation of $f'$ in each cell.** There is a density with $|f'|=1$ for which every dyadic cell of depth $N$ has reversals of total size at least $d/(N+2)^2$, where $d=2^{-N}$: flip the sign of $f'$ at $x$ whenever the $j$-th block of $\lceil2\log_2j\rceil$ binary digits of $x$ is zero. So a bound that charges reversals cell by cell saves no power of $n$ for all of $H^1$ ([extraRuns_lower](../lean/GridH1/ReversalBudget.lean)). The proof uses the excursions of the fitted histogram instead ([FittedRuns](../lean/GridH1/FittedRuns.lean), [ShortJumps](../lean/GridH1/ShortJumps.lean)).
