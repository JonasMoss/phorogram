module

public import Uniform.Rule

/-! # Uniform sharpness

One rule computed from the sample, a histogram fitted to the cross-validated linear spline, has a
risk of at most 1 + ε times the oracle's risk, with one sample size for all densities of a class.

* `uniform_holder` (Holder): the class |f'| ≤ L, |f' x - f' y| ≤ L |x - y|^α, sup f ≥ 1 + η.
* `uniform_compact` (Compact): every compact set in H¹[0,1] that does not contain the uniform
  density. `uniform_along`: the ratio tends to one along f_k → f in H¹.
* `uniform_sharp` (Sharp): every set with bounded ∫ f'², sup f ≥ 1 + η, and derivatives that are
  uniformly close to their means over the cells of fine dyadic grids.
* `uniform_rule` (Rule): one rule has these properties and is also, for every fixed density in
  H¹[0,1], almost surely as good as the oracle in loss, number of bins and contents.
* `oracle_lower` (Lower): the oracle's risk is at least c n^{-2/3}, uniformly. -/
