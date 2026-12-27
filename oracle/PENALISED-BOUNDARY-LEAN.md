# Inserting deterministic boundaries in penalised histograms

[boundary_insertion_limit](lean/Penalised/BoundaryBlocks.lean) proves
equation (13) of the [H¹ notes](entries/width-and-price.md) for penalised
least squares. This theorem and its deterministic precursor are independent
of the global tilted-cost hypothesis `BlockApprox`.

## Deterministic theorem

Fix a sample of size $n$, minimum width $w>0$, and a finite set $Z$ of
interior cuts at least $w$ from the endpoints and pairwise at least $6w$
apart. Let $g_B$ denote the empirical histogram for a partition $B$ with
half-open bins. Write $S_p(B)$ for the [least-squares score](lean/Penalised/Basic.lean)
with price $p$ and the empirical variance penalty.

Suppose all admissible empirical heights are at most $M\ge0$. For each
$z\in Z$ let $D_z=[z-3w,z+3w]\cap[0,1]$. Assume that on every interval
$I\subset D_z$ of length at least $w$, the empirical height differs from
a reference value $v_z$ by at most $L_z$.

**[boundary_insert](lean/Penalised/BoundaryInsert.lean).** For every valid
partition $B$, there is a valid partition $D$ containing every cut in $Z$,
such that simultaneously for all $p\ge0$,

$$
 S_p(B)-S_p(D)+\frac n2\|g_D-g_B\|_2^2
 \le 12pM |Z| + 30nw\sum_{z\in Z} L_z^2 .
$$

No optimality assumption on $B$ is needed. In Lean, `HasCuts` means no bin
straddles a specified cut. Partition coverage then forces an endpoint there.
The statement is existential and makes no measurable selection of $D$.

### Proof

1. [Refine near all cuts](lean/Penalised/BoundaryRefine.lean). Make every
   bin meeting $[z-w,z+w]$ at most $2w$ long. Each new left endpoint lies
   within $2w$ of $z$. Packing gives at most five new bins per cut.
   Fineness at earlier cuts survives later refinements.
2. Call the common refinement $C$. The exact
   [refinement identity](lean/Penalised/BoundaryCost.lean) is
   $\|g_C-g_B\|_2^2=\|g_C\|_2^2-\|g_B\|_2^2$. Thus its unpenalised
   score gain pays for the entire squared change, even for long original bins.
3. [Repair each cut](lean/Penalised/BoundaryRepair.lean) by pooling with
   neighbours on sides where a split would leave a short fragment, then
   splitting at the prescribed location. At most three cells are removed
   and two added per cut. All affected cells lie in $D_z$.
   Subtracting the same reference height from both fits cancels the
   linear term by conservation of mass. The energy loss is at most
   $6wL_z^2$ and the squared change is at most $24wL_z^2$.
4. The half-open repair windows have disjoint interiors, so the
   [squared changes add](lean/Penalised/BoundaryMany.lean) with no
   multiplicative factor growing with $|Z|$. A single squared triangle
   inequality through $C$ gives the coefficient $30=6+24$.
   The [penalty estimate](lean/Penalised/BoundaryWeight.lean) charges
   at most $10M$ per cut to the refinement and $2M$ to the repair.

## H¹ densities, including zeros

Put $E_z=\int_{D_z}|f'|^2$ and let $U_z$ bound the absolute difference
between empirical and population **mass** over admissible subintervals of
$D_z$. Absolute continuity gives $L_z=\sqrt{6wE_z}+U_z/w$ at $v_z=f(z)$.
Consequently `boundary_insert_h1` bounds the left side above multiplied
by $w$ by

$$
 12pM w|Z| + 360nw^3 \sum_z E_z + 60n\sum_z U_z^2 .
$$

[BoundaryCap](lean/Penalised/BoundaryCap.lean) supplies a fixed height
cap with high probability via DKW. [BoundarySmall](lean/Penalised/BoundarySmall.lean)
controls the derivative energy since the windows have total length at most
$6w|Z|$. [BoundaryRandom](lean/Penalised/BoundaryRandom.lean) constructs
bounds with $\mathbb E U_z^2\le K_f w/n$ when $nw\ge1$.
[BoundaryTail](lean/Penalised/BoundaryTail.lean) controls their sum
without any independence assumption.

## The double limit

Let $n^{1/3}w_n\to c>0$, $p\ge0$ be fixed and $w_n\delta_n\to0$.
For every $\varepsilon,\eta>0$, for all sufficiently large integer $J$
and then all sufficiently large $n$, take any deterministic cut set
$Z\subset[w_n,1-w_n]$ with spacing at least $Jw_n$.

Except on an event of outer probability at most $\eta$, **every**
$\delta_n$-near-maximiser $B$ admits a valid $D$ with these cuts such that

$$
 w_n\big[\sup_A S_p(A)-S_p(D)\big]
 + n w_n\|g_D-g_B\|_2^2 \le \varepsilon .
$$

Lean states the comparison for every valid competitor $A$, so attainment
is unnecessary. The bound is uniform over deterministic choices of the
cut set in the sense that the probability estimate holds separately for
each such choice. The input fit may be data-dependent. The probability
estimate does not authorise choosing the cuts after seeing the sample.

The proof uses $w_n|Z|\le w_n+1/J$ and the more general
[sparse_insertion](lean/Penalised/BoundaryLimit.lean). That theorem also
applies to irregularly spaced cuts once $w_n|Z|$ is sufficiently small.

## Scope and verification

For $|q|\le1/4$, `InsertOK.tilt` gives a comparison for the tilted score
with an additional tolerance $4q^2 n\|g_B-f\|_2^2$ in total-score units.
This term can matter at a fixed nonzero tilt. One possible next step is
to divide the scaled bound by $|q|$ in a secant argument. The remainder
would then vanish with $q$ if the scaled tilted risk stays bounded
uniformly near zero. This step is open. The result does not establish
the full [sharp MISE limit](PENALISED-TRANSFER-LEAN.md). The [Brownian block sums](PENALISED-SUM-LEAN.md) and their centring
are now handled. The [constrained empirical limit](PENALISED-ERROR-LEAN.md) handles positive patches. [Gluing](PENALISED-GLUE-LEAN.md) transfers the result to the original fit on interior patches. The [whole-interval theorem](PENALISED-EDGE-LEAN.md) bounds the remaining loss.

Run `lake build Penalised` then
`lake env lean oracle/lean/PenalisedBoundaryCheck.lean`.
The [audit](lean/PenalisedBoundaryCheck.lean) prints the definitions,
theorem statements and axioms.
