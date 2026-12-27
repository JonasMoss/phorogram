# Optimising the exterior of a tile in Lean

[OuterJoint.uniform](lean/Penalised/FastOuterJoint.lean) gives the two
comparisons in [equation (2)](notes/rare-exterior.md#a-proxy-for-all-exterior-choices)
for the empirical histogram on the conditional experiment. This is a
step towards the short-bin term in the [optimal price](notes/critical-optimum.md).
The names below are in `OracleCount.Penalised.Extreme.Fast`.

## Statement

Take the [fast-width regime](PENALISED-SHAPE-LEAN.md), a fixed fitting
power $\alpha\ge0$, and $\lambda=L+\tfrac53\log L+x$ with $x\ge0$
eventually and $x=o(L)$. Let $f$ be an $H^1$ density with average heights
in $[b,U]$ for $b>0$. The letter $b$ here denotes a density floor.
Use a deterministic tile $[y,y+h\tau]$ of fixed rescaled length $\tau>0$.
The hypotheses on its enlargement are the lower slope bound, the
Lipschitz and derivative bounds in `ShapeSpacing.Smooth`, the bounds in
`ScanActual.Smooth`, and the buffers displayed in `OuterJoint.uniform`.
The anchor scale $\rho$ satisfies
$$
 f'(y)^2\rho^3=6 f(y),\qquad
 \max(10\tau,10\eta,2r)\le\rho\le R
$$
for fixed spacing tolerance $\eta>0$, floor $r>0$ and upper bound $R$.

There is a deterministic $e_n\ge0$ tending to zero and a measurable
exception per tile of probability at most $(C+J)/L^6$ on the original
sample. On each good label slice use the [coupled sample and motion
pair](lean/Penalised/FastScanPooled.lean). Almost surely, off the sample
exception and the coupling failure, the following hold for **every**
one-unit near maximiser.

* The marked and empty core approximations hold with error $e_n$.
  [OuterEmpty](lean/Penalised/FastOuterEmpty.lean) also controls empty
  insertions on the entire closed tile, including its right endpoint.
* If no collapsed cut lies in the open tile, the best no-cut score
  is within $R_n$ of every competitor. If a collapsed cut lies in
  the closed tile, the row with its actual exterior is within $R_n$
  of every competitor. Competitors include all feasible exterior
  rows at all times of the closed tile and the no-cut option.

In units of $v^\alpha$ with $v=f(y)$, the proved allowance is
$$
 R_n=\frac1{v^\alpha}+2e_n+
       \frac{(2U)^\alpha(|C|+7)\log L}{v^\alpha}
     \le K\log L
$$
for a fixed $K$. The letter $C$ here denotes the window constant.
The first term is the global fitting slack. The event for the
[geometry and deletion bounds](lean/Penalised/FastOuterUniform.lean)
also works simultaneously over an $o(L)$ price window within $[L,2L]$.
The joint approximation is stated for a prescribed price sequence.

## How the comparison works

[OuterFrame](lean/Penalised/FastOuterFrame.lean) encodes a feasible
exterior by a partition containing a single bin spanning the gap between
the anchors. Subtract that bin's score, then add the score for the
proposed insertion. The resulting partition is feasible and cancellation
is exact. Keeping a row for every exterior avoids taking an argmax at
fixed anchors. [OuterDelete](lean/Penalised/FastOuterDelete.lean)
absorbs a short into its right neighbour, including a short straddling
the left edge when there is no collapsed cut in the open tile.
[OuterTile.Site.comparison](lean/Penalised/FastOuterTile.lean) combines
the two calculations.

[OuterCode](lean/Penalised/FastOuterCode.lean) parametrises partitions
by a standard Borel space. [OuterSkip](lean/Penalised/FastOuterSkip.lean)
proves the exact no-cut supremum admits a measurable version by projecting
strict superlevel sets. [OuterCondition](lean/Penalised/FastOuterCondition.lean)
proves equality of the tables whenever the left empirical CDFs agree
outside the open tile, including its endpoints. Consequently
[OuterLaw.params](lean/Penalised/FastOuterLaw.lean) supplies a version
on the exterior space alone, with the same endpoint correction as the
coupling. The proof allows ties.

## From competition to the probability bounds

* [OuterCompare](lean/Penalised/FastOuterCompare.lean) proves that a
  proxy win by more than the allowance forces an actual cut in the
  winning region, also for the replay of a revealed minimum.
* [OuterNoise](lean/Penalised/FastOuterNoise.lean) bounds the endpoint
  correction and controls all core oscillations on one additional
  motion event with failure probability at most $8(\tau+2)/L^7$.
  [OuterTrend](lean/Penalised/FastOuterTrend.lean) gives the trend bound
  for the full family of rows.
* [OuterVariation.candidate](lean/Penalised/FastOuterVariation.lean) and
  [OuterExposure.upper](lean/Penalised/FastOuterExposure.lean) supply the
  lower shift candidate and the upper revealed event under explicit
  empirical and motion bounds. [OuterGain](lean/Penalised/FastOuterGain.lean)
  verifies the eventual gain and asymptotic unit translation cost for
  shifts $(\log L)^j/\sqrt L$ with $j=3,4$.
* [OuterLocal.witness](lean/Penalised/FastOuterLocal.lean) gives both
  local score tests at an interface with the requisite local tolerance.
  [OuterPool](lean/Penalised/FastOuterPool.lean) transfers both shifted
  scan inequalities to the original sample given the indicated event
  inclusions on good outcomes. The probability estimates are uniform
  over the sample and exterior spaces, which change with the sample
  size and label set.

[EventTile.uniform](PENALISED-EVENT-LEAN.md) instantiates the two
pooled inequalities for the actual fit. It accounts for the ramp
increments and local optimality failures. The [loss and
localisation theorems](notes/critical-geometry.md#expected-short-bin-loss) transfer these results
to expected short-bin divergence, including tails and flats, and
prove a strict risk gap for bounded-above offsets near ratio one.

Run `lake build Penalised` and
`lake env lean oracle/lean/PenalisedOuterAudit.lean` from the project root.
