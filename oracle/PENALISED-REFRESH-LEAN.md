# How much can redrawing Gaussian coordinates change the count?

[RefreshCriterion.optimal](lean/Penalised/FastRefreshCriterion.lean)
connects a local test for the [Gaussian grid experiment](notes/response-tubes.md)
to the [optimal price criterion](PENALISED-PRESSURE-LEAN.md).
The implication is verified in Lean. The [pruning estimates](PENALISED-SURVIVAL-LEAN.md)
now give the retained-count bound and discard safety on the full menu.
The [local rigidity proof](PENALISED-RIGIDITY-LEAN.md) bounds count
errors within a block and gives a conditional phase prediction estimate.
The joint redraw plan, the Gaussian coordinates and shift for prediction,
total count-change bounds, Brownian endpoint comparisons and empirical
pressure estimates remain open.

## The finite bound

Use $m$ independent standardised Gaussian increments $Z$ at mesh $\delta$
and horizon $H=m\delta$. Here $m$ counts increments, while in the
[tube draft](notes/response-tubes.md) it denotes the horizon.
Let $G(tZ)$ be the number of bins per unit length in the winning
partition at noise amplitude $t$. Assume a nonempty finite menu with
all widths at least $1/2$ and total length at most $H$ per partition.
Then $0\le G\le2$. For $t>0$ the [Gaussian identity](lean/Penalised/FastPressureScore.lean) gives
$$
 \rho(t)=t\frac{d}{dt}\mathbb E G(tZ)
 =\mathbb E\left[G(tZ)\sum_i(Z_i^2-1)\right].
$$
Fix any orthogonal coordinates and assign each original score coordinate
to exactly one group $j$ under the rules below. Write

* $w_j$ for the expected number of coordinates assigned to $j$,
* $p_j$ for the probability of a bad sample for that group,
* $q_j$ for the probability of a prediction miss,
* $D_j$ for the bound on the absolute change of **count per unit length**
  on good samples.

[RefreshGrid.bound](lean/Penalised/FastRefreshGrid.lean) proves
$$
 \boxed{\rho(t)^2 \le
 8\left[16m\sum_j p_j+
 \left(\sum_j D_j^2\right)\left(\sum_j q_j w_j\right)\right].}
$$
This allows different failure rates and retention budgets across blocks.
The product $q_jw_j$ comes from two separate second moments. It requires
no independence of the miss event and the retained count.

## Which decisions are allowed?

[RefreshFrame.frame](lean/Penalised/FastRefreshFrame.lean) preserves both
the Gaussian law and the scale score under any orthogonal transform.
[RefreshPilot](lean/Penalised/FastRefreshPilot.lean) uses three independent
arrays for original, replacement and pilot coordinates. Each group has
a deterministic set of coordinates it can replace. The choice of a subset
may depend on the pilot and on original and replacement coordinates
outside that set. Swapping the chosen entries preserves the product law.
The more general [shuffle lemma](lean/Penalised/FastRefreshSwap.lean)
only asks that each decision event be invariant under its own permutation.

The [assignment](lean/Penalised/FastRefreshPlan.lean) must be measurable.
For group $j$, each assigned coordinate must be among the redrawn ones.
Within its possible redraw set, the decision to assign $i$ to $j$ must
ignore changes to any original coordinate of index at least $i$.
For a dyadic construction one would order the innovations from coarse
to fine. Decisions can depend on exterior coordinates, including values
in other blocks.

For the [cut test](lean/Penalised/FastRefreshSupport.lean), form the
union $U_j$ of the supports of the cumulative sums of the redrawn
columns. This set of positions is unchanged by the redraw. Outside
$U_j$ the two paths agree exactly. On a good sample with no miss, all
endpoints of the winner must avoid $U_j$. When a miss occurs in either
sample, and both are good, one needs the change bound $D_j$ whenever
the original group is nonempty. The good and miss events are evaluated
under the original law.

The [finite menu](lean/Penalised/FastPressureGrid.lean) resolves score
ties by taking a winner with the fewest bins. If both winners avoid the
changed region their scores transfer exactly between samples. Each
winner then has minimal count among the other sample's maximisers,
so the counts agree. [RefreshTies.exchange](lean/Penalised/FastRefreshTies.lean)
also handles total-score-preserving exchanges of two subchains with
unchanged combined count. This convention is confined to the auxiliary
Gaussian experiment. The empirical estimator retains its original
observable one-unit near-maximiser assumption.

## Why the bound holds

Write $S_j$ for the sum of the original $Z_i^2-1$ assigned to $j$.
Each term has mean zero and second moment two by
[the Gaussian moment calculation](lean/Penalised/FastRefreshNormal.lean).
[Coordinate independence](lean/Penalised/FastRefreshBlind.lean) gives
cancellation against any measurable statistic that ignores the coordinate,
including when multiplied by its retention indicator. For two distinct
terms in a group, the earlier decision ignores the later coordinate.
This gives [exact orthogonality](lean/Penalised/FastRefreshMask.lean) and
$\mathbb E S_j^2=2w_j$.

Let $C=G(tZ)$ and let $R$ be the count per length after the group's
swap, set equal to $C$ if the group is empty. On each retained event
the swapped count ignores the corresponding original coordinate, so
$\mathbb E RS_j=0$. By the union bound and invariance of the law,
$$
 \mathbb E(C-R)^2\le2(16p_j+D_j^2q_j).
$$
[RefreshBound.Control.bound](lean/Penalised/FastRefreshBound.lean)
now bounds $|\mathbb E CS_j|$ by $2\sqrt{(16p_j+D_j^2q_j)w_j}$.
[Summing](lean/Penalised/FastRefreshSum.lean) uses Cauchy–Schwarz twice
and $\sum_jw_j=m$.

## Local estimates sufficient for decay

Take $p\to\infty$ and $t\in[(p+2)^{-1/2},(p-1)^{-1/2}]$.
The plan may change with $t$, while the grid and menu stay fixed.
Let $0<a\le1$ and $u=K(\log p)^d$ for fixed constants.
[RefreshPowers.Local](lean/Penalised/FastRefreshPowers.lean) asks for
$m$ and the number of groups each at most $p^{40}$, and $p_j\le p^{-120}$.
For some collection $I$ of at most $3H/k$ groups where $k$ is block length,
require
$$
 D_j\le u/H,\qquad q_jw_j\le k^2 u p^{-a}\quad(j\in I).
$$
All remaining groups must have zero cap and empty miss event.
Then for all sufficiently large $p$, uniformly on this interval,
$$
 |\rho(t)|\le 15p^{-a/5}.
$$
Indeed $r=p^{-a/5}$ eventually satisfies $u\le1/r$.
The first error $m\sum_jp_j$ is at most $r^2$ and the product of
the two sums in the second error is at most $9r^2$.
[RefreshRate.small_corr](lean/Penalised/FastRefreshRate.lean) checks
the constants. [RefreshPowers.Experiments.correlation](lean/Penalised/FastRefreshPowers.lean)
then supplies the uniform smallness needed for the slope bound.

The proposed application of the [tube argument](notes/response-tubes.md)
uses the following four types. The plan must still implement these
groups and verify the geometric and prediction hypotheses together.
Here $k\asymp p^{1/3}$, coarse cell size $A\asymp p^{-1/6}$, fine test
radius $\ell\asymp p^{-1/3}$ and pilot tolerance $b=p^{-1/200}$.

| Group | Intended control of $q_jw_j/k^2$ up to logarithms |
|---|---|
| Coarse increments | Take the miss event to be certain. There are $O(k/A)$ coordinates, giving $O(p^{-1/6})$. |
| Pilot-selected retained innovations | Take the miss event to be certain. A second-moment bound on retained counts gives $O(\sqrt b)=O(p^{-1/400})$. |
| Other retained innovations | Prediction gives $q_j=O(p^{-c})$ and the retention estimate gives $w_j=O(k/\ell)$ up to logarithms. |
| Discarded innovation, one group per coordinate | Redraw it only on a failed test. Use the empty miss event and zero cap. |

For the middle rows, [RefreshRetention.cells](lean/Penalised/FastRefreshRetention.lean)
proves $w_j^2\le B n V$ if at most $B$ of $n$ cells contribute and
each cell count has second moment at most $V$. Selection can depend on
the counts. [SurvivalScale.cell](lean/Penalised/FastSurvivalScale.lean)
gives $V=C(A/\ell)^2(\log p)^7$ for the aligned dyadic cells, and
[SurvivalSaving.saving](lean/Penalised/FastSurvivalSaving.lean) applies
this estimate to any plan covered by the selected cell counts.

## The deterministic pruning test

For $Y(s)=\sqrt6\,s^2/2+tW(s)$, let $c$ be a winning cut with neighbours
$l,r$. Suppose both adjacent lengths are at least $1/2$ and the absolute
increments of $tW$ on those bins are at most $1/8$. The two chord
slopes are then strictly increasing. Keeping both chord slopes as trial
heights gives a [supporting line](lean/Penalised/FastRefreshCut.lean)
at every feasible location for the moved cut.

Suppose $0<h\le\ell$, $|x-c|\le h$ and $|y-x|\le\ell$.
Require feasible moves to $c-\ell,c+\ell,y$ with all other bins fixed.
Assume $M\ge0$, $\sqrt6\,\ell^2/2\le tM\sqrt\ell$ and
$$
 W(c\pm\ell)-W(c)\le M\sqrt\ell,\qquad W(x)-W(c)\le M\sqrt h .
$$
[RefreshPrune.test](lean/Penalised/FastRefreshPrune.lean) gives
$$
 W(y)-W(x)\ge -7M\left(\sqrt h+\frac{|y-x|}{\sqrt\ell}\right).
$$
A failed test therefore excludes such a cut in the node.
The [full-menu result](PENALISED-SURVIVAL-LEAN.md) verifies the
simultaneous increment and length bounds, proves move feasibility,
and controls the second moment of the number of passing nodes.

## Verification

    lake build Penalised
    lake env lean oracle/lean/PenalisedRefreshAudit.lean
    lake env lean oracle/lean/PenalisedPressureAudit.lean

The refresh audit checks 94 declarations and the pressure audit checks
111. Both report only propext, Classical.choice and Quot.sound.
