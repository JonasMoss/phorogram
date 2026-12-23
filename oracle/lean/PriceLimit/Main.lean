module

public import PriceLimit.Limit
public import PriceLimit.Sandwich

/-! # The limit of the price of a bin, from Lemmas C and F

Lemmas A2 and A3 are proved in `Sandwich`. So only Lemma C, Lemma F and a bound for the constants
remain as hypotheses. -/

@[expose] public section
namespace OracleCount.PriceLimit

theorem priceLaw_of_two (hC : LemC 4) {a : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : ∀ N p, 0 ≤ a N p ∧ a N p ≤ K) (hF : LemF a 4) : ∃ c, 0 < c ∧ PriceLaw c :=
  priceLaw_of lemA2 lemA3 hC ha hF

end OracleCount.PriceLimit
