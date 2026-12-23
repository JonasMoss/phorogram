module

public import AlmostSure.OracleLoss
public import AlmostSure.LocalPrice
public import AlmostSure.FewBins
public import AlmostSure.FewMoving

/-! # Almost sure laws

One infinite iid sequence from f, and the histograms of its first n observations.

`oracle_loss_ae` (OracleLoss): n^{2/3} times the oracle's loss tends to C ∫ (f |f'|)^{2/3} almost
surely, for every density f in H¹[0,1].

In progress: the number of bins and their contents. `price_tail` (LocalPrice), `few_bins` and
`few_moving` prepare them. -/
