# Local rigidity and prediction on the Gaussian grid

The [tube argument](notes/response-tubes.md) needs to control the cuts
chosen by the optimiser and to predict roughly where those cuts land
after the fine noise is refreshed. The first part is proved in Lean.
The second has a quantitative reduction to constructing the Gaussian
coordinates and a suitable shift of the revealed path.

## What holds for the full menu

Use $m$ independent standard normals $Z$, mesh $d$, horizon $H=md$
and the partial sum path $W$ with increments $\sqrt d\,Z_i$.
The draft uses $m$ for the horizon. For $p\ge125$ put
$k=\lceil p^{1/3}\rceil$ and $M=\sqrt{700\log p}$. Assume

* $1/d$ is an integer, $d\le1/k$, $H\ge2k$ and $m\le p^{40}$,
* the nonempty menu consists of all grid partitions with widths in $[1/2,2]$.

For $t\in[(p+2)^{-1/2},(p-1)^{-1/2}]$ put
$Y_t(u)=\sqrt6\,u^2/2+tW(u)$. Use the [finite selector](lean/Penalised/FastPressureGrid.lean)
maximising
$$
 \sum_{[u,v]}\left(\frac{(Y_t(v)-Y_t(u))^2}{v-u}-1\right)
$$
with the fewest bins among maximisers.

**Run theorem.** [RigidityTheorem.simultaneous and run_bound](lean/Penalised/FastRigidityTheorem.lean)
give one measurable exceptional set of probability at most $p^{-226}$.
Off it, simultaneously in $t$, any subfamily $B$ of selected bins
contained in a window of length at most $2k$ satisfies
$$
 \sum_{e\in B}|s_e-1|\le10000 M^2,\qquad
 k\sum_{e\in B}(s_e-1)^2\le303000 M^4,\qquad s_e=e_2-e_1.
$$
In particular every run of at most $k$ bins satisfies (2) with
$C=303000\cdot700^2$. The constants are deliberately loose.
Gaps and contact with either endpoint are allowed in the window bound.

**Consequences.** For all sufficiently large $p$, uniformly in the
eligible grids, [RigidityWinner.eventual](lean/Penalised/FastRigidityWinner.lean)
gives the following conclusions with the same exceptional set.

* Every selected width is in $[19/20,21/20]$. Every fitted chord slope
  differs from $\sqrt6$ times its bin midpoint by at most $1/4$.
* In a real interval of length $s\le2k$ inside the horizon, the number
  of complete bins differs from $s$ by at most $4+7000000\log p$.
  [Clamping the endpoint potential](lean/Penalised/FastRigidityTrim.lean)
  charges at most two partial bins. A comparison of **total** counts
  after refreshing a block still requires control on both exterior sides.
* Put $J=\lceil p^{1/60}\rceil$, $r=k/J$ and $b=p^{-1/200}$.
  Every segment of length $r$ contains an interior cut. For any two
  cuts $u,v$ in a segment of length at most $r$, [the displacement bound](lean/Penalised/FastRigidityPhase.lean)
  gives an integer $a$ with $J(v-u-a)^2\le606000 M^4$.
  This gives [phase error $o(b)$](lean/Penalised/FastRigidityRates.lean).
  Round any anchor cut to the midpoint of its cell in a circle grid
  of $\lceil1/b\rceil$ equal cells. [Every cut](lean/Penalised/FastRigidityLabels.lean)
  in that segment is within $b$ of the resulting label modulo one.

## How the proof controls a random partition

A union bound over the optimised partitions would be too expensive.
For $R_n(x)=\sum_{i<n}W(x+i)$, control the differences
$R_n(x+h)-R_n(x)$ at all mesh starts, mesh shifts $0\le h\le1$ and
$n\le m$. Continue $W$ constantly past the horizon. The mesh increments
in these $n$ strips are disjoint, so [the variance](lean/Penalised/FastRigidityRows.lean)
is at most $nh$. The [Gaussian union bound](lean/Penalised/FastRigidityUniform.lean)
costs $2(m+1)^3\exp(-M^2/2)$ for the threshold $M\sqrt{nh}$.

Write $F(x)=d\sum_{0\le i<x/d}W(id)$ at mesh points. After subtracting
an endpoint difference, the [exact score identity](lean/Penalised/FastRigidityScore.lean)
has a negative cubic loss $(s+2)(s-1)^2/2$, noise squares and
$\sqrt6\,t$ times the cross term
$$
 X(u,v)=2(F(v)-F(u))-(v-u)(W(u)+W(v)).
$$
On an $n$-bin unit chain the cross sum is
$2(F(x+n)-F(x))-R_n(x)-R_n(x+1)$. Averaging rows over one unit
controls the primitive. The [unit chain bound](lean/Penalised/FastRigidityTranslate.lean)
is $3M\sqrt n$, with translation cost at most $6M\sqrt{n|\delta|}$.

[Bisect a patch](lean/Penalised/FastRigidityChain.lean) by bin count.
Only the right reference chain moves at a split. Its shift is at most
the total absolute deviation in the left half. If $U=\sum |s_e-1|$,
Cauchy–Schwarz bounds the sum of $\sqrt{n_i U_i}$ over disjoint
children by $\sqrt{n U}$. The cross sum for a patch of $n\le 2^j$
bins is bounded in absolute value by
$$
 3M\sqrt n + 6M(j+1)\sqrt{nU}.
$$
This estimate works on the same event for the selected patch and its
[aligned comparator](lean/Penalised/FastRigidityRound.lean). On spans
in $[k/2,2k]$ the latter fills the exact endpoints with widths in
$[1,1+5/k]$. Optimality, $kt\sqrt k\le4$ and the scaled noise bounds
give $S=k\sum(s_e-1)^2\le3000M^3(1+\sqrt U)$ and $U^2\le4S$.
[Absorption](lean/Penalised/FastRigidityAbsorb.lean) gives both stated
bounds. [Extension](lean/Penalised/FastRigidityExtend.lean) encloses
short subfamilies in such a patch, extending inward at the boundary.

## A conditional prediction theorem

Fix a segment $[x,y]$ of length $r>8$ and a label $w$. Restrict
partitions to the narrow widths above, with all their cuts in this
segment within phase distance $b$ of $w$. Optimise also over heights
$h_e$ within $1/4$ of the prescribed midpoint value. The objective is
$$
 \sum_e(2h_e(Y(e_2)-Y(e_1))-h_e^2s_e-1).
$$
For every nonempty class the [maximum is attained and continuous](lean/Penalised/FastRigidityClass.lean)
in $Y$. For each partition, clip the fitted heights to their permitted
intervals. The winning class from the run theorem attains the original
score.

Two deterministic estimates apply to all candidates. Under a shift from
$Y$ to $Y-U$ with $U$ vanishing at the horizon ends, [telescoping](lean/Penalised/FastRigidityShift.lean)
rewrites the score change as
$$
 \sum_e \left[2(h_e-\sqrt6\,e_1)U(e_1)+2(\sqrt6\,e_2-h_e)U(e_2)\right].
$$
Both coefficients lie in $[1,4]$.

* **Directional gain.** Suppose $U$ is nonnegative, vanishes outside
  $(x,y)$ and is supported within phase distance $9b$ of $w$. Suppose
  $U\ge d_0\ge0$ on the $b$-band in $[x+2,y-2]$. Then the
  [target class gains at least $(r-8)d_0$](lean/Penalised/FastRigidityComb.lean).
  Classes farther than $10b$ from $w$ are unchanged. Complete bins in
  the central interval cover at least $r-8$ units of length.
* **Bridge changes.** For a block of length $k$, suppose the noise paths
  agree off the open block and every grid vertex has a preceding or equal
  shared mesh point within distance $A\le1/2$. Each cut's squared noise
  change can be charged to the [increments since its shared point](lean/Penalised/FastRigidityBridge.lean).
  These strips are disjoint for left endpoints, and separately for
  right endpoints. The [Lipschitz constant](lean/Penalised/FastRigidityLipschitz.lean)
  in the Euclidean norm of standardised increments is at most
  $L=8|t|\sqrt{2(k+8)A}$. This passes to any affine bridge
  parametrisation with nonexpansive increment map.

### Why a second moment suffices

Fix the other revealed data. Let $F$ be one constrained maximum as a
function of $n$ standard bridge coordinates. Its [attaining affine
candidate](lean/Penalised/FastRigidityConcentration.lean) gives a supporting
slope $a$ with $\sum a_i^2\le L^2$, by testing a displacement along $a$.
Clip each input to $[-M,M]$ and call the resulting score $F_M$. At a
fixed input, changing coordinate $i$ decreases $F_M$ by at most
$2M|a_i|$. Summing squared decreases and applying the repository's
[one-sided Efron–Stein theorem](lean/SampleMenu/Stein.lean) to $-F_M$
gives $\operatorname{Var} F_M\le4M^2 L^2$. The supporting slope need
never be chosen measurably. By [Chebyshev and a Gaussian tail bound](lean/Penalised/FastRigidityStein.lean),
$$
 \Pr\{|F-\mathbb EF_M|\ge D\}\le
 R(D)=2n\exp(-M^2/2)+4M^2L^2/D^2.
$$
The center here is the **clipped** mean. The shift acts on the revealed
coordinate, so the gain and flatness apply at every clipped bridge input
and pass directly to these means.

[**RigidityConditional.disagreement**](lean/Penalised/FastRigidityConditional.lean)
uses two nonempty classes separated by more than $10b$. Assume the
continuous family and affine bridge hypotheses in Pair and Frame.
Write $Z$ for the shared revealed standard normal. Each bridge vector
separately has product standard normal law jointly with $Z$. The two
vectors can depend on one another. Increasing $Z$ by $s\ge0$ must
give the downward shift above with $d_0=cs$, $c>0$. Write $g=(r-8)c$.
The probability that the first class beats or ties the second on path
one, with the reverse inequality on path two, is at most
$$
 4R(D)+\frac{4D}{g\sqrt{2\pi}} .
$$

[**RigiditySaving**](lean/Penalised/FastRigiditySaving.lean) checks the
power saving. With $n\le p^{40}$, $A\le Bp^{-1/6}$ and
$|t|\sqrt{rb}\le K g$ for fixed $B,K$, the lemma normalized gives
$L/g\le8K\sqrt{12B}\,p^{-29/400}$. Choose $D=g p^{-9/200}$.
The variance term is $O(p^{-11/200}\log p)$. The lemmas room and
single bound each event by $(8+4/\sqrt{2\pi})p^{-9/200}$ eventually.
There are at most $8p^{2/75}$ segment and ordered label pair choices.
The lemmas final_budget and union give an eventual bound $p^{-1/60}$
on the union when those event bounds hold on the common probability
space. The high-confidence failures for the two original winners
are separate.

## Outstanding steps

1. Construct the coarse and bridge coordinates and the revealed comb
   for each pair, with the stated height, support and norm bound.
   Apply the conditional result with all other revealed coordinates
   fixed and integrate over them. Connect the winning labels to the
   actual pilot and the selected-cell cover.
2. Control changes in the total count using interlacing on unchanged
   sides. Combine the count and prediction bounds with [pruning](PENALISED-SURVIVAL-LEAN.md)
   in a single [redraw plan](PENALISED-REFRESH-LEAN.md).
3. The [pressure comparison](PENALISED-PRESSURE-LEAN.md) still requires
   the Brownian endpoint and empirical transfer estimates. The proposed
   optimal coefficient $11/3$ remains conditional.

## Verification

    lake build Penalised
    lake env lean oracle/lean/PenalisedRigidityAudit.lean

The audit checks 167 declarations in 32 modules. Only propext,
Classical.choice and Quot.sound occur.
