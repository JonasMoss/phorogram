module

public import PriceLaw.Shape
public import PriceLaw.Few

/-! # Exact constants for few bins

Hypothesis `PriceLaw c`: (P(s) - C) / s^{5/6} tends to c as the price s tends to zero. The
library `PriceLimit` proves it for some c > 0 (`exists_priceLaw`) and states the theorems below
without it (`few_bins`). Let Q = ∫ |f'|^{2/3} f^{-1/6} be finite.

* `few_limit` (Few): the excess of the best loss with λ n^{1/3} bins is 5^5/6^6 c^6 Q^6 λ^{-5}.
* `few_shape` (Shape): the density of these bins tends to |f'|^{2/3} f^{-1/6} / Q in L¹.
* `needed_limit` (Few): the number of bins needed for a loss within δ n^{-2/3} of the oracle. -/
