import EdgePlaces.Share
import EdgePlaces.ConjEnd
import PriceLimit.FewBins
import PriceLaw.Gain
import Mathlib.Tactic

/-! # The two ends of the curve E(r)

E(r) is the least loss per natural length with r bins per natural length. With few bins it is the
bias: 1/(12r²) ≤ E(r) ≤ r + 1/(12r²), so r² E(r) → 1/12 as r → 0 (`curve_start`). With many bins it
is close to C: r⁵(E(r) - C) → 5⁵/6⁶ c⁶ as r → ∞, with the constant c of `few_bins` (`curve_end`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace OracleCount.SmallClaims
open Budget EdgePlaces PriceLimit

/-- **The curve for few bins.** -/
theorem curve_bounds {r : ℝ} (hr : 0 < r) : ENNReal.ofReal (1/(12*r^2)) ≤ freeE r ∧
    freeE r ≤ ENNReal.ofReal (r + 1/(12*r^2)) := by
  constructor
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_conj priceP r (s := 1/(6*r^3)) (by positivity))
    have h1 := priceP_ge (s := 1/(6*r^3)) (by positivity)
    have h2 : (6*(1/(6*r^3)))^(2/3:ℝ) = 1/r^2 := by
      rw [show 6*(1/(6*r^3)) = (1/r)^(3:ℕ) by field_simp, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2] at h1
    have h3 : 1/(12*r^2) = 1/r^2/4 - r*(1/(6*r^3)) := by field_simp; norm_num
    linarith
  · exact conj_bias (fun s h => price_bin) hr

theorem curve_real {r : ℝ} (hr : 0 < r) : 1/(12*r^2) ≤ (freeE r).toReal ∧
    (freeE r).toReal ≤ r + 1/(12*r^2) := by
  obtain ⟨h1, h2⟩ := curve_bounds hr
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (h2.trans_lt ENNReal.ofReal_lt_top).ne).1 h1,
    ENNReal.toReal_le_of_le_ofReal (by positivity) h2⟩

/-- **The curve starts like the bias.** r² E(r) → 1/12 as r → 0. -/
theorem curve_start : Tendsto (fun r : ℝ => r^2 * (freeE r).toReal) (𝓝[>] 0) (𝓝 (1/12)) := by
  have h1 : Tendsto (fun r : ℝ => r^3 + 1/12) (𝓝[>] 0) (𝓝 (1/12)) := by
    have : Tendsto (fun r : ℝ => r^3 + 1/12) (𝓝 0) (𝓝 (0^3 + 1/12)) :=
      (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  · calc (1/12:ℝ) = r^2*(1/(12*r^2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (curve_real hr).1 (by positivity)
  · calc _ ≤ r^2*(r + 1/(12*r^2)) := mul_le_mul_of_nonneg_left (curve_real hr).2 (by positivity)
      _ = _ := by field_simp

theorem curve_tail {c : ℝ} (hP : PriceLaw c) :
    Tendsto (fun r : ℝ => r^5 * ((freeE r).toReal - SharpRisk.sharpC)) atTop
      (𝓝 (5^5/6^6 * c^6)) := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  exact conj_tail (priceP_zero ▸ priceP_nonneg le_rfl) priceP_zero hP.pos hP hK fun r hr =>
    ((curve_bounds hr).2.trans_lt ENNReal.ofReal_lt_top).ne

/-- **The curve ends at C.** There is one c > 0 with P(s) - C ~ c s^(5/6) as s → 0, and then
r⁵ (E(r) - C) → 5⁵/6⁶ c⁶ as r → ∞. -/
theorem curve_end : ∃ c : ℝ, 0 < c ∧ PriceLaw c ∧
    Tendsto (fun r : ℝ => r^5 * ((freeE r).toReal - SharpRisk.sharpC)) atTop
      (𝓝 (5^5/6^6 * c^6)) := by
  obtain ⟨c, hc, hP⟩ := exists_priceLaw
  exact ⟨c, hc, hP, curve_tail hP⟩

end OracleCount.SmallClaims
