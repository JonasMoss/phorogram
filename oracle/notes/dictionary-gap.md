# When can recursive split dictionaries reach the free oracle?

Paper argument for empirical histograms, pending human review and Lean verification. See [the benchmark](recursive-haar.md), [localized prices](finite-rate-gap.md)
and [fine grids](grid-general.md). Use $m=n^{1/3}$, $R=m^2L$, $B=CJ(f)$.
Fix a nonconstant $H^1[0,1]$ density. Trees have finite depth on each sample,
with arbitrary choices of the splits and of the pruning. Fractions here are
exact. Grid rounding in experiments defines a different family.

**Proposed dichotomy.** Every fixed finite dictionary of interior split
fractions leaves a strict positive gap above B, even for the samplewise
oracle. For the nested dictionaries
$\mathcal A_D=\{i/j:1\le i<j\le D\}$, attaining B is possible exactly when
$D_n\to\infty$. The second assertion concerns this specific family. A growing
number of almost identical fractions alone carries no such guarantee.

## Lower bound, including unbounded sample-dependent depth

More generally, each node can have at most q prescribed choices, each with
both child fractions at least $\eta>0$. The list may depend on n and on the
choices along that node's ancestral path. The root interval is fixed. A
split decision can use the full sample. This distinction keeps the number
of possible descriptions under control.

Take an interior interval $I=[u,v]$ with $f\ge d>0$ and positive risk weight.
Let $A>0$ be the local price constant. For every fixed $0<s\le d$ and
$\xi>0$ the following holds with probability tending to one, for all
partitions Q simultaneously, by the localized price theorem,
$$
 R(Q)+s\,M_I(Q)/m\ \ge\ B+A s^{5/6}-\xi ,
$$
where $M_I$ counts left endpoints in $[u,v)$. Fix $R_0=B+1$.

For fixed $\tau>0$ truncate any chosen tree at the first node of width
$\le\tau/m$ on each branch, leaving earlier stops alone. Call the result Q.
Every leaf has width at least $\eta\tau/m$ for large n. The scaled noise
term can only decrease under merging by Cauchy–Schwarz. The scaled bias
increase is at most $\tau^2\int |f'|^2$ by the interval Poincaré inequality
on the truncated nodes. Choose $\tau$ small enough that this is at most one.

**Claim.** With probability tending to one, every such Q with
$R(Q)\le R_0+1$ has at most $K m$ leaves wholly in I, with K independent of
$\tau$. The onset in n may depend on $\tau$.

1. The maximum possible truncated depth is $O_\eta(\log(m/\tau)+1)$ since
   the larger child has relative width at most $1-\eta$. To describe the
   leaves wholly inside I, keep all internal nodes straddling either endpoint
   of I, stop exploration outside I and encode the subtrees inside I. There
   are at most two straddling nodes at each depth. With j leaves wholly in I
   the resulting binary code tree has at most $j+O_\eta(\log(m/\tau)+1)$
   internal nodes. Encode each shape by preorder stop/split bits and each split
   by one of q labels. Thus there are at most
   $\exp(O_{q,\eta,\tau}(\log m))(4q)^j$ distinct lists for $m\ge2$.
   Endpoints coinciding with a cut cause no extra straddling nodes.
2. For a fixed list use independent Poisson counts $N_i$ of means
   $\lambda_i=np_i\ge d\eta\tau m^2$. Put $W_i=(N_i-\lambda_i)^2/\lambda_i$.
   The local noise contribution to $nL$ is at least $d\sum_i W_i$.
   For every fixed $\theta>0$,
   $E\exp(-\theta d W_i)\to(1+2\theta d)^{-1/2}$
   uniformly over these means as n grows, by the Poisson CLT and bounded
   continuity. Choose $\theta$ so that the expectations are eventually at
   most $1/(8q)$. This choice is independent of $\tau$. Conditioning on
   total count n, including the complement, costs at most $O(\sqrt n)$.
   The probability that the list has local noise at most $(R_0+1)m$ in
   units of n times loss is at most
   $O(\sqrt n)\exp(\theta(R_0+1)m)(8q)^{-j}$.
3. Sum over lists and $j>Km$. Any $K>\theta(R_0+1)/\log 2$ works, proving
   the claim. In particular K can be chosen $O_f(q^2)$.

There is at most one extra leaf starting in I and ending beyond I. Fix K
large enough and set $s=(A/(4K))^6\le d$, with $Ks<1$. Take $\xi=Ks/2$
and now fix $\tau$ so small that the truncation penalty is at most $Ks/2$.
On the common events any original tree of risk at most $R_0$ has
$$
 R\ge B+4Ks-\xi-(K+1/m)s-Ks/2\ \ge B+Ks
$$
for large n. Larger losses already satisfy this bound. This proves a strict
gap in probability and hence in mean. The argument yields a lower bound of
order at least $c_f q^{-10}$ for each fixed q. There is no claim of sharpness.
A subexponential number $\exp(o(m))$ of alternative single-root systems with common q and balance is also
absorbed by the union bound.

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

## Sufficiency for growing rational dictionaries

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
