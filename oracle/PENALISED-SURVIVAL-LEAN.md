# Pruning the Gaussian pressure grid

The [tube draft](notes/response-tubes.md) needs both a reliable test for
discarding a midpoint innovation and a bound on how many innovations pass.
Both estimates are now proved for the finite grid. The [refresh proof](PENALISED-REFRESH-LEAN.md)
still needs a joint plan that routes the coordinates, predicts the phases
and bounds changes in the count.

Here $m$ counts mesh increments, $d$ is the mesh, $H=md$ is the horizon
and $t$ is the noise amplitude. The draft uses $m$ for the horizon.
Write $q=A/a$ for the integer number of test radii per coarse cell in
this note. The pressure variable is $p$.

## Two theorem statements

**Cell second moment.** Take $p\ge2$, $1\le q$, $q2^J\le m\le p^{40}$,
$a=2^Jd$, $A=qa$ and $M=\sqrt{500\log p}$. For each level
$i=0,\ldots,J-1$ take $h=2^id$ and the $A/h$ nodes in a cell starting
at a nonnegative mesh vertex. Count a node at $x$ only when both
directions fit inside the horizon and
$$
 W(x\pm jh)-W(x)\ge-7M\left(\sqrt h+jh/\sqrt a\right),
 \qquad 0\le j\le a/h .
$$
Let $N_I$ be the sum of these counts plus $2q$ for the coarser levels.
[SurvivalScale.cell](lean/Penalised/FastSurvivalScale.lean) proves
$$
 \mathbb E N_I^2\le C q^2(\log p)^7
$$
with an absolute constant. The law is that of the finite independent
standard normals used in the pressure calculation. Extra pruning, such
as removing all fine nodes near a global endpoint, only decreases the
count. Safety of a separate boundary rule requires checking which cuts
can occur there.

**Discard safety.** Use the [full menu](lean/Penalised/FastSurvivalMenu.lean)
of all grid partitions of $[0,H]$ with lengths in $[1/2,2]$, with
$H\ge2050$, $1/1024$ a multiple of $d$ and $m\le p^{40}$. For all
sufficiently large $p$ and every $t$ in
$[(p+2)^{-1/2},(p-1)^{-1/2}]$,
[SurvivalScale.simultaneous](lean/Penalised/FastSurvivalScale.lean)
gives a measurable exceptional set of probability at most $p^{-168}$.
Off this set every winning bin has length in $[3/4,3/2]$.
For any [admissible test](lean/Penalised/FastSurvivalReject.lean)
that rejects a node, any change to a second good input that leaves
the noise unchanged outside the open node preserves the selected count.
The tie rule takes the least count among maximisers.

The test requires aligned start, width and radius, a parent within the
horizon, $0<h\le nh\le a\le1/8$ and
$\sqrt6\,a^2/2\le tM\sqrt a$. It checks the same inequalities through
step $n$ and rejects if either side overflows the horizon. The curvature
condition holds, for example, if $(p+2)a^3\le1$. The noise condition
$tM\sqrt{3/2}\le1/8$ follows from the large-price estimate.
The same exceptional set works for all the tests. The second input
may be dependent on the original.

## Counting successful starts

[SurvivalTail.tail](lean/Penalised/FastSurvivalTail.lean) handles the
more general event
$$
 E=\{W(jh)-W(0)\ge-u-bjh,\ 0\le j\le n\}
$$
for $h>0$, $b\ge0$, $u\le A_0\sqrt h$ with $A_0\ge0$ and
$b\sqrt{nh}\le B_0$. Write $V=\mathbb E\sup_{0\le s\le1}|W(s)-W(0)|$
and $\gamma=\Pr(Z\ge2)$ for a standard normal $Z$. Then
$$
 \sqrt n\Pr(E)\le 2(1+A_0)\left(1+\frac{2V+B_0}{\gamma}\right).
$$

Choose $\ell=\lceil(1+A_0)^2\rceil$, $D=\ell h$, $k=\lfloor n/\ell\rfloor$.
When $k=0$ use probability at most one. Otherwise, at each $iD$,
$0\le i<k$, require an upward Brownian increment at least $2\sqrt D$
on the next block and a fresh copy of $E$ starting at $(i+1)D$.
Each trial has probability $\gamma\Pr(E)$ by independent increments.
The trials can overlap. Work on an auxiliary Wiener path long enough to
run the tests in full.

For the drifted path $Y(s)=W(s)-W(0)+bs$, every success guarantees
$Y(jD)\ge Y(iD)+\sqrt D$ for every $i<j\le k$.
Indeed the later test can lose at most $u\le\sqrt D$ in drifted height.
Thus the [total charge](lean/Penalised/FastSurvivalRecords.lean)
of $\sqrt D$ per success is bounded by twice the absolute Brownian
oscillation from the origin up to $kD$, plus $bkD$.
[Taking expectations](lean/Penalised/FastSurvivalMoment.lean) gives
$$
 k\sqrt D\,\gamma\Pr(E)\le 2\sqrt{kD}\,V+bkD .
$$
The claimed estimate follows by rounding. This argument needs no
interpolation between sampled points.

For the fine test one may take $A_0=B_0=7M$ even for truncated
directions. [Reversal](lean/Penalised/FastSurvivalLaw.lean) and
[independence](lean/Penalised/FastSurvivalEvents.lean) apply on
disjoint increment spans, including spans sharing a single endpoint.
For a pair $j$ steps apart, use full outer directions and inner
directions of $\min(n,\lfloor j/2\rfloor)$ steps. For $j<2$ use one
node. The [pair bound](lean/Penalised/FastSurvivalKernel.lean) is
$$
 \frac{K^4}{n}\left(\frac1n+\frac4{j+1}\right),
 \qquad K=2(1+7M)\left(1+\frac{2V+7M}{\gamma}\right).
$$
The harmonic sum costs one logarithm. Cauchy–Schwarz across levels
costs two more. The other four come from $K^4$. The
[Wiener sampling identity](lean/Penalised/FastSurvivalSample.lean)
holds pointwise at the vertices, and the standardised increments have
exactly the product Gaussian law.

## Why a rejected node is safe

[SurvivalConfidence.simultaneous](lean/Penalised/FastSurvivalConfidence.lean)
bounds the probability of any increment exceeding $M$ standard deviations
over the ordered vertex pairs by $(m+1)^2 e^{-M^2/2}$.
This includes both signs. With $M^2=500\log p$ the resulting
$p^{-168}$ bound suffices for the Lean budget $p^{-120}$. The draft's
stronger $p^{-200}$ convention can use $M^2=600\log p$ in the same
finite bound.

The [fixed-window comparison](lean/Penalised/FastSurvivalMargin.lean)
uses $tM\sqrt{1026}\le10^{-6}$, which holds eventually uniformly in $t$.
Every selected bin belongs to a contiguous [window](lean/Penalised/FastSurvivalWindow.lean)
with endpoints at cuts and length $S\in[1024,1026]$. The winning
partition restricted to that window beats every feasible replacement.
There is a [competitor](lean/Penalised/FastSurvivalRound.lean) with
all lengths in $[1,1+1/1024]$.

Center $X(s)=t(W(s)-W(l))$ at the window start $l$. Subtract the
increment of $2s^3-3s/2+2\sqrt6\,sX(s)$ from each edge score.
For an edge of length $d'$ with centered noise endpoints $u,v$, the
[remainder after centering](lean/Penalised/FastSurvivalPenalty.lean) is
$$
 -\frac{d'+2}{2}(d'-1)^2+
 \frac{(v-u)^2}{d'}-\sqrt6\,d'(v+u).
$$
The last two terms together have magnitude at most $d'/10^5$.
The competitor's length penalty is also at most $d'/10^5$.
After telescoping, the [sum of squared deviations](lean/Penalised/FastSurvivalCompare.lean)
of the winner is at most $3S/10^5<1/16$. This gives the fixed
margin. The [run theorem](PENALISED-RIGIDITY-LEAN.md) gives the
sharper vanishing error for runs of $k\asymp p^{1/3}$ bins using
translated Gaussian sums.

With this margin all test moves are [feasible](lean/Penalised/FastSurvivalFeasible.lean).
A cut in the open parent therefore forces the deterministic inequalities,
and the test only uses vertices outside the open parent. A failed test
excludes all winning endpoints there. [SurvivalDiscard.pilot](lean/Penalised/FastSurvivalDiscard.lean)
constructs the singleton pilot whenever the rotation column is supported
in that open parent. [SurvivalMargin.discard](lean/Penalised/FastSurvivalMargin.lean)
verifies its refresh check, zero cap, empty miss event and failure budget
for a plan using that pilot.

## What remains for the score estimate

For a group covered by selected cell counts, a selected fraction at most
$\eta^2$ gives
$$
 \mathbb E\,\#\{\text{assigned coordinates}\}
 \le C\eta\,(\#\text{cells})\,q\,(\log p)^{7/2}.
$$
[SurvivalPilot.fraction](lean/Penalised/FastSurvivalPilot.lean)
works in any Gaussian frame. [SurvivalSaving.saving](lean/Penalised/FastSurvivalSaving.lean)
combines this with a miss probability. If the number of cells times $q$
is $O(k^2)$ and the product of $\eta$ and the miss probability is
at most $p^{-\alpha}$, this gives the weighted bound in
[RefreshPowers.Local](lean/Penalised/FastRefreshPowers.lean).
The pilot case uses $\eta=p^{-1/400}$ for a fraction $p^{-1/200}$.

The actual rotation and assignment still have to realize these supports
and count covers together. The [conditional prediction bound](PENALISED-RIGIDITY-LEAN.md#a-conditional-prediction-theorem)
needs a normalized comb and a Gaussian frame for the plan. The size of
the count change on a miss, Brownian tuple comparisons and empirical pressure transfer
also remain separate prerequisites for the proposed $11/3$ coefficient.

## Verification

    lake build Penalised
    lake env lean oracle/lean/PenalisedSurvivalAudit.lean

The audit checks 164 declarations in 28 modules. Only propext,
Classical.choice and Quot.sound occur.
