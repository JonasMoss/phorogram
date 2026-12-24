module

public import PhiFinite.KnotMean
public import PhiFinite.LongBin
public import PhiFinite.Increase
public import PhiFinite.ClusterMain
public import PhiFinite.Corollary
public import PhiFinite.LawBeta
public import PhiFinite.LawFinal
public import PhiFinite.ConstZeta
public import PhiFinite.ConstPlain
public import PhiFinite.LawMenu
public import PhiFinite.LossOver
public import PhiFinite.SlopesKinks

/-! # The limit on fine meshes with finite chains

The proof in `oracle/notes/phi-law-finite.md`, all ten stages of section 10. The main result is
`phi_limit` (LawFinal): √r (φ(r) - C) tends to a constant `lawC`, and `lawC_pos`: it is positive.
This is the hypothesis `PhiLaw c` of the library `ScoreWeight`, so its results on long menus of
allowed knots hold without hypotheses: `menu_score_lower`, `menu_score_attains`,
`menu_score_unique` and `menu_sample_sharp`.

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
meshes. `phi_law_of` (LawMain): `LocalLaw` and `KinksAgree` give `PhiLaw c` for some c > 0.

`round_set` (RoundSet), `bad_round` (BadRound): the price of moving the knots off forbidden points.
`ends_small_all` (EndsSmall): the two ends of the interpolation between the meshes. `lev_bend`
(LevOutside): for each size u the level of a window depends on the path outside only.
`window_shape` (WedgeShape): the kink of a knot and the level of its window agree. `level_err`
(LevelErr): the mean loss in a window is `gammaTwo` times the chance of passing the level.
`window_sums` (SumsMain): the sum over the windows. `local_law` (SumsMain): halving the mesh costs
`gammaTwo` times the mean kink, to first order.

`lawC_eq_zeta` (ConstZeta): the constant is 2γβ with γ = -ζ(1/2)/√(2π). β is `kinkLim`
(ConstDensity), the limit of the mean sum of the kinks per unit length, for a penalty on short bins
that tends to 0 last. `plain_cells` (ConstPlain): β is also the limit of the mean variation of the
mean slopes on cells for every nearly optimal chain without a penalty. -/
