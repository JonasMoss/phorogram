module

public import SharpCount.ContentsRules
public import SharpCount.TubeDensity
public import SharpCount.LowerCount
public import SharpCount.InnerStep
public import SharpCount.Perturbed
public import SharpCount.TwoBlocks
public import SharpCount.ThinFlat
public import SharpCount.FewWindows

/-! # Contents and sharp count of oracle histograms on [0,1]

`contents_law` (Contents): for every density f in H¹[0,1] that is not uniform, the shares of the bin
sizes tend to the Borel law in total variation, for all near fits to a pilot at once.
`oracle_contents`, `cv_contents` and `data_driven_contents` (ContentsRules) are the cases of the true
density, of the cross-validated spline, and of one rule computed from the sample.

* `Completion*`, `ContactGain`, `LocalFit*`: split bins at contacts of the empirical and the fitted
  distribution function until the bins are first returns.
* `Borel*`: the law of the first return sizes, for all curves with bounded energy at once.
* `Envelope`, `Window*`, `FewWindows`, `Region*`, `Thin*`: up-crossings in windows, and in the
  regions where f is near zero or flat.
* `Unit*`, `Sample*`: up-crossings are n^{1/3} times the tube mass (`unit_tube`, `sample_tube`).
* `Lower*`: at least c n^{2/3} up-crossings for every near fit (`ups_lower`).
* `Deficit*`, `Contents*`: few contacts are missed by a near fit (`deficit`), and the contents law.
* `Chains` to `Rigidity`, `GridLimit`, `Refine`, `TubeDensity`: near optimal partitions in the
  Gaussian model share most of their tube mass (`rigidity`), and the tube density.
* `InnerStep`, `Perturbed*`, `TwoBlocks*`: the comparison with blocks when the tube mass is added as
  a small penalty (`perturbed_compare`), and the limit of the blocks (`tilt_limit`). -/
