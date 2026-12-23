module

public import AlmostSure.OracleLoss
public import AlmostSure.LocalPrice
public import AlmostSure.FewBins
public import AlmostSure.FewMoving
public import AlmostSure.Upgrade

/-! # Almost sure laws

One infinite iid sequence from f, and the histograms of its first n observations.

`oracle_loss_ae` (OracleLoss): n^{2/3} times the oracle's loss tends to C ∫ (f |f'|)^{2/3} almost
surely, for every density f in H¹[0,1].

`upgrade` (Upgrade): if a local count of near-optimal partitions is at most s n^{2/3} with probability
at least about 1/2 for large n, it is at most (s+ε) n^{2/3} almost surely for all large n.

In progress: the number of bins and their contents, from `upgrade`. -/
