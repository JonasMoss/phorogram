# When can recursive split dictionaries reach the free oracle?

**Verified in Lean for fixed finite dictionaries.** See
[Dictionary.lean](../lean/HaarRisk/Dictionary.lean), the
[benchmark](recursive-haar.md) and the [localized price theorem](finite-rate-gap.md).

## What even the best tree cannot do

Fix a nonconstant $H^1[0,1]$ density, possibly zero on parts of the interval.
Write $m=n^{1/3}$, $R=m^2 L$ and $B=CJ(f)$. For a fixed finite set
$S\subset(0,1)$ of $q$ allowed fractions, let $R^*_n(S)$ be the infimum
of scaled integrated squared error over finite trees rooted at $[0,1]$.
At each node the oracle can stop or split at any fraction from S. Bin
heights are empirical. The oracle sees both the full sample and f.
There is no common bound on depth, number of leaves or computation.

**finite_dictionary_gap** gives $c_f>0$ independent of S. With
$\delta=c_f/(q+1)^{10}$,
$$
 R^*_n(S)\ge B+\delta\quad\text{eventually almost surely},\qquad
 E R^*_n(S)\ge B+\delta/2\quad\text{for all sufficiently large }n .
$$
The sample threshold may depend on S. The exponent 10 is a bound.
The sharp dependence on q is unknown.

**rounded_dictionary_gap** proves the same result for the [rounded
fractions](../lean/HaarRisk/Fractions.lean) of the benchmark. Round to
the nearest site, break ties to the right and clamp to leave at least
one cell per side. Any deterministic sequence of grid sizes is allowed.
Each child retains at least half the smallest exact child fraction because
rounding moves the cut by at most one step and each child has at least one
step. This covers the mathematical rule, without any assumptions about
floating-point arithmetic.

Thus refining a grid alone cannot make 30–50–70 sharp. This is compatible
with a small finite-sample difference from full grid optimization, especially
when both procedures use fitted pilots. The theorem compares to the free
oracle and gives no practical estimate of the gap at a given n.

**dictionary_obstruction** allows a prescribed menu $D_n(l,r)$ of at most
q absolute cut locations on each interval, subject to a common positive
lower bound $\eta$ on both child fractions. The coefficient $c_f$ is
independent of $\eta$. Menus can vary with n and the interval. The theorem
does not allow the sample to generate new candidates or distinguish two
histories leading to the same interval. **dictionary_sure** gives a
simultaneous inequality for all legal trees outside an event of probability
$O(n^{-2})$. [DictOracle](../lean/HaarRisk/DictOracle.lean) proves the
infimum is measurable and integrable for positive n, and transfers the
bound to the mean and to one infinite iid sequence.

## Why unbounded depth does not remove the gap

Choose an interior interval $I=[u,v]$ with $f\ge d>0$ carrying positive
risk weight. For every fixed $0<s\le d$ and $\xi>0$, the price theorem
gives a common event on which all partitions P satisfy
$$
 R(P)+s M_I(P)/m\ge B+A s^{5/6}-\xi
$$
for some $A>0$. Here $M_I$ counts left endpoints in $[u,v)$.
Small s forces many such endpoints if R is very close to B.

1. [Truncation](../lean/HaarRisk/DictTruncate.lean) stops a branch once
   its width reaches $\rho/m$ or less. For any prescribed $\epsilon>0$
   choose $\rho=\sqrt{\epsilon/(1+\int |f'|^2)}$. The new leaves have
   width at least $\tau/m$ with $\tau=\eta\rho$ for large n. Merging reduces
   count noise by Cauchy–Schwarz. Poincaré bounds the total scaled bias
   penalty by $\epsilon$.
2. [Local coding](../lean/HaarRisk/DictLocal.lean) prunes away subtrees
   outside I when their root width is at least a fixed w. This second
   pruning is for counting only. It preserves all priced leaves. Choose w
   small enough by uniform continuity that every retained leaf shorter than
   w lies where $f\ge d/2$. Indeed the first ancestor shorter than w has a
   parent intersecting I of width at most $w/\eta$. All short leaves are
   original leaves of the truncated tree. There are at most $1/w$ others.
3. [Counting](../lean/HaarRisk/DictCode.lean) uses at most $2j$ bits for
   tree shape and j labels from an alphabet of size $q+1$ for the cuts.
   Hence there are at most $z^j$ descriptions with j leaves, $z=4(q+1)$.
4. [The Poisson bound](../lean/HaarRisk/DictQuantTest.lean) gives
   $E\exp(-t^2 W)\le H/t$ for $0<t\le\sqrt\mu$ and
   $W=(N-\mu)^2/\mu$, $N\sim\mathrm{Pois}(\mu)$. Use the maximal atom
   bound within $2\sqrt\mu/t$ of the mean. Outside, the exponential
   is at most a quarter of its value at $t/2$. Iterating yields the bound.
   For fixed $\tau,z$, all short leaves have $\mu\ge d\tau m^2/2$.
   Taking t proportional to z, using independence and conditioning on
   total n bounds the chance of scaled loss at most $B+1$ on a fixed
   list of $k\ge H_f z^2 m$ short leaves by
   $\exp(-(\log z+2)k-m)$. Crucially $H_f$ is independent of $\tau$.
5. [The union bound](../lean/HaarRisk/DictBound.lean) absorbs the
   $j-k\le 1/w$ extra leaves for large n and sums a geometric series.
   Thus any truncated tree of scaled loss at most $B+1$ has
   $M_I/m\le K_f(q+1)^2$ on the common event.

Take $b=H_f'(q+1)^2$ large enough to dominate this last budget,
$s=(A/(4b))^6$, $\epsilon=bs\le1/2$ and $\xi=bs/2$.
If an original tree had risk below $B+bs$, its truncation would have
risk below $B+2bs\le B+1$. Yet the price inequality forces its risk
to be at least $B+4bs-bs/2-bs$. This contradiction gives the gap
$bs=(A/4)^6/b^5$.

## Verification

From the repository root run

    lake build HaarRisk
    lake env lean oracle/lean/HaarRiskCheck.lean

## Further questions on growing dictionaries

The following arguments are on paper. For the nested dictionaries
$\mathcal A_D=\{i/j:1\le i<j\le D\}$ the proposed criterion for sharpness
is $D_n\to\infty$. Necessity follows by comparison with one fixed dictionary
on any bounded subsequence. Cardinality alone is a weaker condition for
general dictionaries.

**Why cardinality alone is insufficient.** Even allow all fractions within
$n^{-3}$ of one half. Truncate first as above with fixed $\tau$. Replacing
every split of this shape by the midpoint shifts any endpoint by at most
$3n^{-3}$, since the induced errors at each depth add at most the local width
times $n^{-3}$ and widths decrease by a factor at most $2/3$. There are
$O_\tau(m^{\log_{3/2}2})$ possible midpoint sites up to the truncation depth.
With probability tending to one no observation lies within $3n^{-3}$ of any
site, by boundedness of f and a union bound. Thus every leaf keeps its count.
Both sets of widths are bounded below by $\tau/(4m)$ eventually. In the
loss formula $\int f^2+\sum(\hat p^2/h-2\hat p\bar f)$, each reciprocal
width changes by $O_\tau(m^2 n^{-3})$, and each average density changes by
$O_{f,\tau}(m n^{-3})$ by the bound on f. Since $\sum\hat p^2\le1$,
the scaled change is $o(1)$ uniformly. Choose $\tau$ so that truncation
costs less than half the fixed midpoint gap. This proves the assertion.

### Sufficiency for growing rational dictionaries

Suppose $D_n\to\infty$. Take $w=\min(D_n,m)^{1/8}$, a dyadic grid size G
in $[mw,2mw)$, and a power of two K in $[w^4,2w^4)$. Eventually $K\le D_n$
and $K\le G$, so K divides G. The full G-grid oracle is sharp by the
fine-grid theorem since $G/m\to\infty$. Force cuts every K grid cells.
The resulting histogram is available in the dictionary. First bisect down
to blocks of K grid cells, then implement the desired partition in each
block by successive cuts with denominators at most K.

Here is a uniform expected bound on the cost of forcing those cuts. Bias
decreases. Every changed piece touches a forced boundary, has length at most
$K/G$, and is a grid interval. For a fixed such interval D of length h,
write $Z_D=(N_D-np_D)^2/(nh)$. The binomial fourth moment gives
$E Z_D^2\le 3\|f\|_\infty^2+\|f\|_\infty G/n=O_f(1)$.
The expected maximum over at most 2K pieces anchored at a boundary is at most
$O_f(\sqrt K)$ by bounding the squared maximum by the sum of squares.
At most two changed pieces abut each boundary. Even for a data-selected
partition, the extra expected scaled noise is at most
$O_f(G/(Km)\sqrt K)=O_f(w/\sqrt K)=o(1)$. The unrestricted lower bound
finishes the argument. Necessity follows from the fixed-dictionary result
on any bounded subsequence.

The existing [grid_mean_ge](../lean/GridGeneral/Risk.lean) gives the same
forced-boundary estimate for the expected block sum directly.
