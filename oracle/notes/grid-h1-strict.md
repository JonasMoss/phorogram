# The least occupied count for positive Sobolev densities

**Proved in Lean.** Let $f$ be an $H^1[0,1]$ density strictly positive
on the closed interval. For each sample let $K_{\min}$ be the least
occupied count among exact grid minimizers. For all $n,G\ge1$,
[grid_min_upper_all](../lean/GridH1/AllUpper.lean) gives
$$
 \mathbb E_f K_{\min}(n,G)\le C_f
 \min\{G, n^{4/15}G^{1/5}, n^{2/3}\}.
$$
The tail theorem gives the same scale with a factor depending on the
failure probability, uniformly for deterministic grids. The density may
be constant, change direction or have an unbounded derivative. For
$G\le n^{4/3}$ the mean is at most $C_f n^{8/15}$.

The new range is $n^{3/4}\le G\le n^2$. Below it use the cell count
and the earlier largest-count theorem. Above it use the
[simultaneous upper bound](grid-h1-sites.md). For nonuniform positive densities the [matching lower
bound](count-upper-gap.md) is now [proved in Lean](../lean/GridH1/FullCount.lean). An intermediate
upper bound allowing arbitrary zeros remains open. The proof below uses a tie choice that need not preserve
the largest occupied count.

## Why the extra width condition disappears

Among fits attaining the least occupied count choose one with the fewest
total bins. If an adjacent merge preserved loss, the merged fit would
still minimize and would have at most the same occupied count. This
contradicts the choice. Thus all merges strictly increase loss
([min_strict](../lean/GridH1/StrictChain.lean)).

Write $q,d$ for two consecutive widths in grid cells and $k,k'$ for
their counts. Let $L$ be an upper bound in cells for $q+d$. Write
$E$ for the integrated squared derivative on the interval from the
first endpoint through the longest continuation at this level. The
chord estimate gives
$$
 0<|k'q-kd|<Wqd,\qquad W=\frac{2n}{G}\sqrt{(L/G)E}.
$$
The exclusion of zero matters. On $D\le d<2D$ the signed lattice
count gives at most $2WD(q+D)$ continuations for each sign. Summing
over dyadic widths gives
$$
 \sum_{(d,k')} d^{-1/2}\le 28WL\sqrt L .
$$
[StrictLattice](../lean/GridH1/StrictLattice.lean) uses the linear
proof's integer lattice lemma with either sign. This avoids a separate
rounding allowance at each width.

For $\lambda=\inf f>0$, assign the first level $j\ge0$ with
$(L/G)^4 E\le c\lambda 32^j/(G^2n)$, using the actual pair to
assign its level and then the longest pair in each group to bound it.
The additional length test in the Lean definition is $L/G\le2^j$,
automatic inside the unit interval. With the Poisson atom bound
$C/\sqrt{n\lambda d/G}$ and weights $16^{-j}$, the sum of
continuation weights is at most $112C\sqrt c$
([StrictTotal](../lean/GridH1/StrictTotal.lean)). Choosing $c$ small
allows the chain argument to control the bin count by three times the
sum of levels plus a random term of logarithmic mean.

## Why fine grids do not require separated grid points

Set $T=n^{1/3}$. [separated_mean](../lean/GridH1/VisitBound.lean)
controls visits to stopped cells at scale $w$ by a variable of mean
$O_f(\sqrt{T/w})$ for all subsets of positive knots separated by
$N_f/n$. It suffices to separate the selected points at the last usable
dyadic depth. The grid itself can be arbitrarily fine.

Every interior knot touches an occupied bin, since two adjacent empty
bins could be merged. Take $M\ge\max(1,\sup f)$. An occupied bin of
length below $1/(2Mn)$ has empirical mass at least $1/n$ and true mass
at most $1/(2n)$. Cauchy–Schwarz gives scaled loss at least $1/2$.
Both endpoints of these bins therefore cost at most four times the
scaled loss in the visit count. For longer bins, left endpoints and
right endpoints separately have spacing at least $1/(2Mn)$. Grouping
each set by $\lfloor2Mnx\rfloor$ modulo $\lceil2MN_f+1\rceil$ gives
the required separation ([StrictVisits](../lean/GridH1/StrictVisits.lean)).

The stopped widths grow geometrically from a constant times
$(G^3/n)^{1/5}/G$. Summing the visit bounds over $O_f(1+\log n)$
levels costs $O_f(n^{4/15}G^{1/5}+T(1+\log n))$ including the short
bins. The second term is absorbed throughout the intermediate range,
since $n^{4/15}G^{1/5}\ge n^{5/12}$
([StrictUpper](../lean/GridH1/StrictUpper.lean)).
