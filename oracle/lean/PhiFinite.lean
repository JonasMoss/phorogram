module

public import PhiFinite.KnotMean
public import PhiFinite.LongBin
public import PhiFinite.Increase
public import PhiFinite.ClusterMain
public import PhiFinite.Corollary
public import PhiFinite.LawBeta
public import PhiFinite.LawMenu
public import PhiFinite.LossOver
public import PhiFinite.SlopesKinks

/-! # The limit on fine meshes with finite chains

Stages 1 to 7 and 10 of `oracle/notes/phi-law-finite.md`, section 10. The goal of all ten stages
is the hypothesis `PhiLaw c` of the library `ScoreWeight`. Stage 9 has to prove `LocalLaw`, which
is still a hypothesis here.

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
the kinks.

`loss_mean`, `loss_mean_drift` (LossEnd): the mean loss of the maximum of a normal walk, if only
every second time is allowed, is near the constant `gammaTwo`. `pass_mean` (LossOver): the same
above a threshold.

`slopes_agree` (Slopes): two partitions with nearly the least cost have nearly the same mean slopes.
`kinks_agree` (SlopesKinks): the sum of the kinks per unit length is nearly the same on all fine
meshes. `phi_law_of` (LawMain): `LocalLaw` and `KinksAgree` give `PhiLaw c` for some c > 0. The four
theorems in LawMenu are the results on long menus with these two in place of `PhiLaw`. -/
