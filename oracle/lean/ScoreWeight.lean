module

public import ScoreWeight.Main

/-! # The best density of allowed knots for long menus

A menu has about l n^{1/3} allowed knots with density ρ on [0,1], and f is a density in H¹[0,1] that
is not uniform. The excess of its limit constant over free knots is compared for large l.

`score_lower`, `score_attains`, `score_unique` (Main): if √r (φ(r) - `sharpC`) → c > 0, then no ρ
has a smaller excess than c J^{3/2}/√l, up to o(1/√l), with J = ∫ f^{1/3}|f'|^{2/3}. The score
weight f^{1/3}|f'|^{2/3}/J with a uniform share l^{-1/2} attains it. Every other
fixed ρ is strictly worse. The hypothesis (`PhiLaw`) is proved in the library `PhiFinite`.

`score_order` (Main): the same with two constants, from two-sided bounds of the order r^{-1/2}
(`PhiOrder`).

* `Phi`: the bounds for φ - `sharpC`, extended to all r > 0.
* `Base`: integrability, J > 0.
* `Point`: the bounds at one point, by Young's inequality.
* `Lower`: the lower bound, uniform in ρ. `Upper`: the score weight. `Unique`: a fixed ρ. -/
