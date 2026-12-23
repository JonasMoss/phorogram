module

public import PhiFinite.KnotMean
public import PhiFinite.LongBin
public import PhiFinite.Increase
public import PhiFinite.ClusterMain
public import PhiFinite.Corollary

/-! # The limit on fine meshes with finite chains

Stages 1 to 5 of `oracle/notes/phi-law-finite.md`, section 10. The goal of all ten stages is the
hypothesis `PhiLaw c` of the library `ScoreWeight`. Stages 6 to 10 are not here.

`stay_side` and `stay_end` (OneSide): a normal walk with small drift stays on one side of a line
for J steps with probability of order (1+y)/√J. `increase_rare` (Increase): points of increase are
rare. `knot_shape` and `one_side` (Knot): the optimal chain at a knot and in a long bin.
`mean_price` (KnotMean) and `long_bin` (LongBin): the mean cost, and long bins are rare.
`flat_clusters_rare` (ClusterMain): isolated clusters of knots of small size and with small net
kink are rare on fine meshes, for every set of forbidden odd points.

`twin_of_cluster` (KinkPeak): a tight group of knots with a large kink forces two nearly equal
maxima or minima of the path. `twin_rare` (TwinRare): such pairs are rare. `short_len_rare`
(ShortMain): short bins cover little length. `start_rare`, `finish_rare` (EndRare): runs of short
bins at the ends. `short_kinks_rare` (Corollary): knots with a short bin carry little of the sum of
the kinks. -/
