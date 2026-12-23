module

public import AlmostSure.OracleLoss
public import AlmostSure.LocalPrice
public import AlmostSure.FewBins
public import AlmostSure.FewMoving
public import AlmostSure.Upgrade
public import AlmostSure.FinalSpline

/-! # Almost sure laws

One infinite iid sequence from f, and the histograms of its first n observations.

`oracle_loss_ae` (OracleLoss): n^{2/3} times the oracle's loss tends to C ∫ (f |f'|)^{2/3} almost
surely, for every density f in H¹[0,1].

`upgrade` (Upgrade): if a local count of near-optimal partitions is at most s n^{2/3} with probability
at least about 1/2 for large n, it is at most (s+ε) n^{2/3} almost surely for all large n.

`oracle_count_ae`, `oracle_contents_ae` (FinalMain): along almost every sequence, every sequence of
histograms within o(n^{-7/3}) of the best loss has the sharp number of bins and Borel contents.
`pilot_count_ae`, `pilot_contents_ae`: the same for histograms fitted to an estimate that is close to
f along the sequence (`PathClose`). `spline_pathClose` (FinalSpline): linear splines. -/
