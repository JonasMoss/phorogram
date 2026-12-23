module

public import Threshold.Final

/-! # n^{1/3} is the exact threshold for the number of bins

f is a density in H¹[0,1] that is not uniform. L_K is the least loss over histograms of the sample
with at most K bins, and L_* the least loss over all histograms.

`threshold_iff` (Final): L_{K_n} / L_* → 1 in probability if and only if K_n / n^{1/3} → ∞.
`bin_threshold` (Final) has the three parts.
* `bins_enough` (Enough): more than any multiple of n^{1/3} bins is enough.
* `bins_not_enough` (Final): for every l there is η > 0 such that every histogram with at most
  l n^{1/3} bins has loss at least (1+η) L_*. `bins_not_enough_sure` has failure probability C/n²,
  `bins_not_enough_ae` is the almost sure form.
* `count_many` (Enough): histograms close enough to L_* have at least c n^{2/3} occupied bins.

* `Shift`, `FewCells`, `QuietSum`, `Gain`, `Cells`, `BadCells`, `QuietCells`, `FewBins`: near fits
  have more than l n^{1/3} bins, with probability at least 1/2.
* `PinVal`, `PinPaste`, `PinClip`, `PinCut`: block values with a price per bin. -/
