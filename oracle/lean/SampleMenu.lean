module

public import SampleMenu.Main
public import SampleMenu.Sharp

/-! # The menu computed from the same sample as the histogram

* `menu_uniform` (Near), `menu_crude` (Uniform): one random error for all placements close to r.
* `random_menu` (Random): the limit for placements that depend on the sample.
* `sample_menu` (Pilot): the best histogram for f on the menu of the cross-validated spline.
* `exists_menuRule`, `menuRule_risk` (Rule): the histogram fitted to the spline on this menu.
* `sample_menu_order` (Main): the excess over free knots has order l^{-1/2}, and no menu fixed in
  advance has a smaller order. -/
