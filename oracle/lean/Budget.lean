module

public import Budget.Main
public import Budget.LimitFacts

/-! # The exact loss with at most l n^{1/3} bins

f is a density in H¹[0,1]. P(s) is the least mean cost per unit length of the Gaussian model with a
price s per bin (`priceP`), and P(0) is the constant of the oracle (`priceP_zero`).

* `priced_tendsto` (PriceLimit): inf_B (n L(B) + t |B|) / n^{1/3} → G*(t) = ∫ (f|f'|)^{2/3} P(t/f).
* `budget_tendsto` (LimitBudget): n^{2/3} L_K → G(l) = sup_t (G*(t) - l t) for K = ⌊l n^{1/3}⌋, in the
  mean and outside events of probability C/n².
* `budget_small` (LimitFun): G(l) is (∫|f'|^{2/3})³ / (12 l²) up to a bounded term.
* `priceP_order` (SmallOrder): P(s) - P(0) has order s^{5/6} for small s.
* `budget_order`, `budget_slow` (Main): G(l) minus the constant of the oracle has order Q⁶ l^{-5}
  with Q = ∫|f'|^{2/3} f^{-1/6}, and falls more slowly if Q is infinite.
* `budgetQ_of_pos`, `budgetQ_of_variation`, `budgetQ_of_pieces` (OrderFinite): Q is finite.
  `exists_budgetQ_top` (OrderWave): Q can be infinite.
* `bins_place` (OrderPlace): where the bins of a near-optimal histogram with this budget are. -/
