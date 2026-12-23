module

public import PriceLimit.Main
public import PriceLimit.OneScale
public import PriceLimit.AllCurves

/-! # Theorem P: the price of a bin has an exact order

`exists_priceLaw` has no hypotheses: s^{-5/6} (P(s) - C) has a positive limit as the price s tends
to zero. The proof puts together Lemma B (`lemB`), Lemma C (`lemC`), Lemma D (`lemD`), Lemma E
(`lemE`), the visited blocks (`lemV`) and Lemma F (`lemF`). -/

@[expose] public section
namespace OracleCount.PriceLimit

/-- **Theorem P.** The cost of a small price per bin has an exact asymptotic order. -/
theorem exists_priceLaw : ∃ c, 0 < c ∧ PriceLaw c := by
  have hΛ : (1:ℝ) ≤ 4 := by norm_num
  have hB := lemB hΛ
  have hC := lemC hΛ hB
  exact priceLaw_of_two hC lemD.1 (lemF hΛ hB hC lemD lemE lemV)

end OracleCount.PriceLimit
