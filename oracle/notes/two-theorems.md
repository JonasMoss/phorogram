# Sharp histogram risk and freedom of choice

Let $D=[0,1]$ or $\mathbb R$. From $n$ independent observations of a density
$f\in H^1(D)$ form histograms with height $N_I/(n|I|)$ on each bin.
Write $L_f(H)=\int_D(H-f)^2$ and $J(f)=\int_D(f|f'|)^{2/3}$.
Call a nonempty finite random family $\mathcal A_n$ **sharp** at $f$ if
$$
 n^{2/3}\mathbb E_f\max_{H\in\mathcal A_n}L_f(H)\longrightarrow C J(f),
$$
where $C$ is the Brownian oracle constant. By the unrestricted oracle
lower bound, every measurable selection from such a family has the same
limit. All limits are pointwise in $f$.

## Theorem 1. Attainment with many choices

Let $p_n\ge1$ be integers with $\log p_n=o(n^{1/3})$. There is a single
rule using only deterministic grid counts that produces a family sharp
at every $f\in H^1(D)$ and containing at least $p_n$ distinct functions
modulo equality almost everywhere with probability tending to one.

On $[0,1]$, for any prescribed $a_n\to\infty$, the rule can also ensure
that every member has at most $a_n n^{1/3}$ bins for all sufficiently
large $n$. On the line no moment condition is required.

**Status on $[0,1]$.** Lean, [`many_sharp_fits`](../lean/ManyFits/Final.lean), for every grid with $G/n^{1/3}\to\infty$ and
$G=o(n^{2/3})$. The bin budget follows, because a partition on the grid has at most $G$ bins. There the first fit uses the cross-validated spline.
A rule from grid counts alone is Lean too, [`many_count_fits`](../lean/CountFits/Final.lean), under the same conditions on $G$. The line is Paper. The Lean proof is [simpler](#the-shorter-proof) than the one below. No human has read this.

The number of functions means little without the grid. If the grid may be much finer than $1/(n^2p_n)$, any $p_n$ is possible: put
one more cut at any of $p_n$ neighbouring grid points with no observations between them (Paper, only this sketch).

## Theorem 2. The cost of arbitrary refinement

Use the common grid below. Start from any fixed finite number of sharp
grid rules. Insert at most $r_n$ common interior grid cuts, recount,
and on each resulting segment choose any one of the refined histograms.
Both the cuts and the choices may depend on the observations.

The family of all such outputs remains sharp whenever
$$
 r_n\log n=o(n^{1/3}).
$$
This condition is necessary for a guarantee over all densities and
starting rules, already for refinement of the one-bin uniform fit on
$[0,1]$. It need not be necessary for a particular selection strategy.

## Proofs

Take $G$ the next power of two above $n^{5/12}$, with mesh $1/G$.
On the line use the [full-sample construction](full-sample-counts.md)
with mandatory core endpoints and common fixed exterior bins. Only
core knots can be added. The core is the entire interval in the compact case.

**Theorem 2.** Write $S$ for the grid oracle loss. Over all core grid
intervals the expected maximum of $(P_n(I)-P(I))^2/|I|$ is
$O_f(\log n/n)$ by Bernstein and a union bound. Each split reduces
or preserves approximation error and adds at most twice this maximum
in noise. Once the common cuts are fixed, subtract the constrained
oracle minimum on each segment. Segment excesses are nonnegative,
so the worst splice's excess above $S$ is bounded by the sum of the
refined paths' excesses above $S$. Thus for $d$ starting paths,
$$
 \mathbb E\max_{H\in\mathcal A_n}(L_f(H)-S)
 \le\sum_{j=1}^d\mathbb E[L_f(H_j)-S]+O_f(d r_n\log n/n).
$$
See [the refinement proof](../reviews/full-sample-007.md). Conversely,
if the condition fails, along a subsequence one can isolate at least
$c n^{1/3}/\log n$ high-count cells of the uniform sample with high
probability, taking $c>0$ small enough. Each contributes at least
$\log n/(16n)$ and uses at most two cuts. The [Poisson conditioning
argument](large-pilot-class.md) proves this with $c\le1$.
The uniform oracle loss is zero.

**Theorem 1.** Use the [count-only leave-one-out pilot](full-sample-counts.md)
on the fine grid. Its mean squared error is $o(n^{-2/3})$. On the line
project it onto empirical histograms on the benchmark grid. On the
interval use the coarser dyadic grid with number of cells the largest
power of two at most $\min(G,a_n n^{1/3}/2)$ for large $n$. Its mesh
is still $o(n^{-1/3})$, so the [oracle grid proof](../note/histograms.tex)
still applies. The triangle inequality transfers the sharp limit to
the fitted histogram. This starting path lies on the fine grid in both cases.

Take all refinements by at most $r_n=3t_n$ knots, where
$t_n=\lceil24\log(2p_n)/\log n\rceil$. Theorem 2 applies and the extra
knots fit within the remaining compact bin budget. By the [distinct
functions argument](../reviews/full-sample-007.md), with probability
tending to one there are at least $\binom{\lfloor c_fG\rfloor}{t_n}$
different functions, for some $c_f>0$. Indeed one can isolate and
bisect disjoint pairs of adjacent cells of unequal counts inside
starting bins. For large $n$, $\lfloor c_fG\rfloor/t_n\ge n^{1/24}$,
so the log cardinality is at least $t_n\log n/24\ge\log p_n$.
This counts distinct functions, without claiming a lower bound on their
pairwise distances.

## The shorter proof

This is the proof in Lean of Theorem 1 on $[0,1]$. It needs no bound for all grid intervals at once and no isolated pairs of cells.

Start with one sharp fit on the grid. Choose a few short windows whose total length tends to zero. In them replace the bins by equal bins of length about $n^{-1/3}$, and halve any of these.

* The windows have vanishing bias, and each bin costs noise $O_f(1/n)$.
* Cutting the first fit at the ends of the windows costs little, by fourth moments of the counts.
* A halved bin changes the function unless both halves hold the same number of observations, which is rare.

The step from one fit to the family holds for every rule on the grid with a limit of the scaled risk ([`worst_risk`](../lean/ManyFits/Main.lean), [`many_different`](../lean/ManyFits/Final.lean)).

**From the counts alone.** The first fit then uses the cross-validated [linear spline](../entries/attainment.md#2-one-pilot-for-many-partition-classes), after both arguments of its kernel are averaged over the grid cells. For $f\in H^1[0,1]$ the averaging changes the mean square error by $O_f(m^{-2})=o(n^{-2/3})$, where $m$ is the number of cells, and it does not increase the variance bound. So cross-validation over the levels $1,2,4,\dots\le n^{1/3}$ works as before.

## Status of the paper proofs

**Status.** The [AI referee](../reviews/full-sample-007.md) checked the
full-sample pilot and supplied the refinement and counting arguments.
The converse, and the combined budget and cardinality statement outside the Lean theorem above, are
working deductions. The [large pilot list](large-pilot-class.md) bound
and [penalized selection](full-sample-counts.md#two-corollaries) are optional
extensions and are not prerequisites for either result.
