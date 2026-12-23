module

public import PhiFinite.KnotMean
public import PhiFinite.LongBin
public import PhiFinite.Increase
public import PhiFinite.ClusterMain

/-! # The limit on fine meshes with finite chains

Stages 1 to 4 of `oracle/notes/phi-law-finite.md`, section 10. The goal of all ten stages is the
hypothesis `PhiLaw c` of the library `ScoreWeight`. Stages 5 to 10 are not here.

`stay_side` and `stay_end` (OneSide): a normal walk with small drift stays on one side of a line
for J steps with probability of order (1+y)/√J. `increase_rare` (Increase): points of increase are
rare. `knot_shape` and `one_side` (Knot): the optimal chain at a knot and in a long bin.
`mean_price` (KnotMean) and `long_bin` (LongBin): the mean cost, and long bins are rare.
`flat_clusters_rare` (ClusterMain): isolated clusters of knots of small size and with small net
kink are rare on fine meshes, for every set of forbidden odd points. -/
