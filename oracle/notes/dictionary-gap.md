# When can recursive split dictionaries reach the free oracle?

**Verified in Lean for fixed finite dictionaries and [growing rational dictionaries](#growing-rational-dictionaries).** See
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
The sample threshold may depend on S. The exponent 10 is a bound. For dictionaries of fixed fractions the limit constant has the better bound $\kappa/q^2$ ([split-rate.md](split-rate.md)).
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

For the separate question of convergence of the risk, see the [recursive phase theorem and empirical proof draft](recursive-phase.md).

## Verification

From the repository root run

    lake build HaarRisk
    lake env lean oracle/lean/HaarRiskCheck.lean

## Growing rational dictionaries

**Verified in Lean.** For a denominator cap D let
$\mathcal A_D=\{i/j:1\le i<j\le D\}$. For every fixed nonconstant
$H^1[0,1]$ density and every deterministic sequence of natural numbers $D_n$,
[rational_sharp_iff](../lean/HaarRisk/RationalRisk.lean) proves
$$
 E R^*_n(\mathcal A_{D_n}) \longrightarrow CJ(f)
 \quad\Longleftrightarrow\quad D_n\longrightarrow\infty.
$$
Here the fractions are exact, the heights are empirical and the risk is
already scaled by $n^{2/3}$. No monotonicity is needed. On any subsequence
with $D_n\le D$, the [nested dictionaries](../lean/HaarRisk/RationalBase.lean)
give risk at least that of $\mathcal A_D$. The fixed-dictionary obstruction
therefore proves necessity. Sufficiency includes the uniform density.

### How to realize a sharp tree

Take $2\le K\le D$ and $G=2^a K\le n$. Divide the G-cell grid into
$2^a$ blocks of K cells each by repeatedly cutting at the midpoint.
Inside each block find the optimal grid partition. If its final bin begins
after i of the j remaining cells, split at $i/j$ and recurse on the left,
or stop if there is only one bin. All denominators are at most K.
[rational_tree](../lean/HaarRisk/RationalTree.lean) proves that one
allowed tree realizes the sum of the block optima for every sample.

The expected cost of requiring the block boundaries comes from
[grid_mean_ge](../lean/GridGeneral/Risk.lean). With $m=n^{1/3}$ and
$L_G$ the unscaled full grid loss, **rational_upper** gives
$$
 E R^*_n(\mathcal A_D)
 \le m^2 E L_G + C_f\frac{G}{m\sqrt K}.
$$
The unrestricted oracle supplies the lower bound. To make both terms
work together, [rational_scale](../lean/HaarRisk/RationalScale.lean)
takes $K=\min(D_n,\lfloor m\rfloor)$ and rounds $mK^{1/4}$ down to
the largest grid size of the form $2^a K$. Eventually
$$
 \tfrac12 K^{1/4}\le G/m\le K^{1/4},
 \qquad G/(m\sqrt K)\le K^{-1/4}.
$$
Any divergence of the cap makes the [fine grid](../lean/SharpRisk/GridRisk.lean)
sharp and the extra term vanish. The latter bound controls only the cost
of the forced boundaries. It gives no rate for convergence of the grid
risk itself. The result concerns expected oracle risk. Choosing a tree
using a fitted pilot is a separate statistical question.

## Beyond the rational family

The following argument about general growing sets is on paper.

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
