module

public import GridMiddle.Conditional
public import GridFine.FineOrder

open MeasureTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- The supply event at probability at least 3/4 suffices for the mean order.
The upper estimate is unconditional. -/
theorem grid_order_of_active {l κ : ℝ} (hl : 6 ≤ l) (hκ : 0 < κ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → Room n G →
      (ActiveSupply n G l κ (1/4) →
        c*gridOrder n G ≤ ∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤ C*gridOrder n G := by
  obtain ⟨c,hc,lower⟩ := grid_min_lower_of_active hl hκ (δ := 1/2) (by norm_num)
  obtain ⟨C,hC,N,upper⟩ := grid_min_upper_fine
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [lower,eventually_ge_atTop (max N 1)] with n hn hN G hG hGn
  constructor
  · intro hs
    have hp := hn G hG hGn (by norm_num; exact hs)
    rw [div_mul_eq_mul_div]
    exact mean_of_half (mul_nonneg hc.le gridOrder_nonneg) hp
  · obtain ⟨hnN,hn1⟩ := max_le_iff.mp hN
    refine upper n G hnN ?_ ?_
    · refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
      exact_mod_cast hG
    · have hsq : G ≤ n^2 := hGn.1
      exact_mod_cast hsq

end OracleCount.GridMiddle
