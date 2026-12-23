module

public import NoUniform.Main

/-! # No histogram rule is uniformly sharp on a Lipschitz class

There is an absolute c > 0 with the following property. For each L > 0 there is η > 0 such that,
for large n, every map from samples to histograms has a density f with Lipschitz constant L,
f ≥ 1/2 and sup f ≥ 1 + η for which its risk is at least 1 + c times the oracle's risk.

* `no_uniform_lipschitz` (Main): for the upper integral of the loss, with no measurability.
* `no_uniform_mean` (Main): for the usual mean.

One rule is uniformly sharp if f' is also Hölder continuous, see `uniform_holder` in `Uniform`. -/
