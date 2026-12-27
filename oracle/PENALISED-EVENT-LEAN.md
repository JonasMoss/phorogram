# Two-sided tile bounds for selected marks

[EventTile.uniform](lean/Penalised/FastEventTile.lean) proves a version of
[the tile inequalities (1)](notes/rare-exterior.md#tile-inequalities)
for the original sample. The theorem includes the probability estimates
and the optimisation over all exterior partitions. The names below are
in `OracleCount.Penalised.Extreme.Fast`.

## What is proved

Use the buffered smooth slope tiles and the density assumptions of
[OuterJoint.uniform](PENALISED-OUTER-LEAN.md#statement). Take a fixed
fitting power $\alpha\ge0$, minimum width $w$, $nh^3=L$,
$L\to\infty$, $nw/(\log n)^3\to\infty$ and
$$
 \lambda=L+\tfrac53\log L+x,\qquad x\to\infty,\qquad x=o(L).
$$
The estimator has to be a one-unit near maximiser almost surely. The
[observability condition](lean/Penalised/FastEventMeas.lean) asks for
a jointly Borel membership graph in the sample and the two bin endpoints,
up to a null set of samples. It follows from the project's coded selector
or an almost surely measurable code of the real endpoints. Testing
membership separately for each fixed bin is insufficient in general.

Use tile units with origin $y$ and physical scale $h$. Write
$T=(0,\tau)$, $p=L^{-9/10}$ and
$m=p/(100\lceil(\log L)^2\rceil)$. Take any deterministic packing
of length-$p$ cells in the tile with disjoint interiors. Use $S$ for
the union of their closed subintervals after removing $4m$ from each
end. Define $N(I)$ as the probability of at least one collapsed cut
in $I$ and $M(I)$ as the probability of a collapsed cut with a short
bin in $I$. These are [events of the fitted partition](lean/Penalised/FastEventMeas.lean)
even on the exceptional samples. A short has width at most $h/L^6$.
Its location is its left endpoint.

For spacing tolerance $\eta>0$ take the local spacing $r$ satisfying
$a^2r^3=6$ with $a=|f'(y)|/\sqrt{f(y)}$, $10\eta\le r$ and $10\tau\le r$.
Use any convergent bounds
$$
 l_n\le a(2r-3\eta),\qquad a(2r+3\eta)\le u_n
$$
with positive limits $l,u$. Choose $0<t<\gamma$ and
$0\le A_-<16c_*/u^2$, $A_+>16c_*/l^2$,
where $c_*=1/(2\sqrt{2\pi})$. Write $F$ for the probability that
some collapsed cut in $T$ admits an improvement greater than
$\delta=t b^\alpha$ on its two neighbouring longs and possible
short, with $b>0$ the population height floor. Then uniformly over
eligible tiles, eventually
$$
\begin{aligned}
 M(S)&\le A_+ e^{-(x-\gamma)/2}q_L^{-1}
          [N(T)+D/L^6]+F+D/L^6,\\
 M(T)&\ge A_- e^{-(x+\gamma)/2}q_L
          [N(S)-D/L^6]-F-D/L^6.
\end{aligned}
$$
The constant $D$ is fixed before choosing the tile, estimator and
packing. The shift cost $q_L$ tends to one by `EventTile.shift_one`.
The same theorem applies along subsequences. The parameter $\gamma$
here is a scan tolerance, unrelated to the loss power.

[EventSharp.uniform](lean/Penalised/FastEventSharp.lean) allows
the following coefficients at the **actual** local spacing, which
can vary from tile to tile:
$$
 A_\pm=\frac{r}{3\sqrt{2\pi}}\pm 6c_*\eta.
$$
The same $D$ works for every eligible tile. The proof uses a
[finite cover](lean/Penalised/FastEventCoeff.lean) of the compact
spacing range. In the lower bound, if $N(S)-D/L^6<0$, nonnegativity
of $M(T)$ suffices.

[EventSum.count and sum_prob](lean/Penalised/FastEventSum.lean)
show that across any finite family of disjoint open physical tiles
with a common fit and common tolerance, the sum of the failure
indicators is at most $2/\delta$ almost surely. Thus $\sum F\le2/\delta$.
The proof uses [simultaneous replacements](lean/Penalised/FastShapeCore.lean)
on a nonadjacent subset. `EventSum.aggregate` sums the two bounds
with this single allowance.

## Main proof steps

1. [EventBounds.prepare](lean/Penalised/FastEventBounds.lean) chooses the
   constants in the local balance and motion bounds. [EventRamp](lean/Penalised/FastEventRamp.lean)
   controls the increments at the margins and the full cell oscillations
   together within the original $8(\tau+2)/L^7$ motion budget.
2. [EventPoint.bridge](lean/Penalised/FastEventPoint.lean) derives all
   four implications on one realisation. A mark in the retained region
   supplies the upper test. A cut there supplies the inverse shift.
   A decisive win forces a cut, which either bears a mark or supplies
   the empty test. The no-cut option competes with every exterior.
3. [EventJoint.cover](lean/Penalised/FastEventJoint.lean) proves these
   implications almost surely on the good conditional experiments.
   [EventApply](lean/Penalised/FastEventApply.lean) applies the two
   pooled inequalities with the actual cut, mark and failure events.

## From probabilities to counts

[EventRaw.card_eq](lean/Penalised/FastEventRaw.lean) proves that on a
successful tile the event indicator equals the actual number of short
starts or the number of long right endpoints below one in the test
set. The test set may include the tile endpoints. The result uses
isolation and spacing of selected bins to rule out multiplicities.

[EventGrid](lean/Penalised/FastEventGrid.lean) packs every complete
cell, and [EventPhase](lean/Penalised/FastEventPhase.lean) averages
the translated grid over one physical period $h\tau$. Every fixed
location is retained with the same fraction
$$
 \theta=\lfloor\tau/p\rfloor(p-8m)/\tau\longrightarrow 1.
$$
The finite lattice formula includes the tile immediately to the left
of the zero index. The identity also holds in expectation for a
random location with an integrable signed weight.

[RawLaw.uniform](PENALISED-RAW-LEAN.md) sums over the fitted partition
and controls discarded tiles and boundary strips. [The endpoint limit](PENALISED-ENDPOINT-LEAN.md)
evaluates the interface and short counts on each slope. The [loss and
localisation theorems](notes/critical-geometry.md#expected-short-bin-loss) transfer these results
to expected short-bin divergence, including tails and flats, and
prove a strict risk gap for bounded-above offsets near ratio one.

Run `lake build Penalised` followed by
`lake env lean oracle/lean/PenalisedEventAudit.lean` from the project root.
