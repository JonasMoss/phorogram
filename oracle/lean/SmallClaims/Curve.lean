import EdgePlaces.Share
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

/-- One bin of length h per stretch h. -/
theorem price_bin {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) : priceP s ≤ h^2/12 + (1+s)/h := by
  have h3 := (priceP_mul_le hs hh one_pos).trans (priceRisk_one s 1 1 h one_pos)
  rw [Nat.cast_one, one_mul, one_pow, one_mul] at h3
  refine le_of_mul_le_mul_right (h3.trans_eq ?_) hh
  field_simp; ring

theorem freeE_le {r a : ℝ} (h : ∀ s, 0 ≤ s → priceP s - r*s ≤ a) : freeE r ≤ ENNReal.ofReal a :=
  iSup_le fun s => ENNReal.ofReal_le_ofReal (h s.1 s.2)

theorem le_freeE (r : ℝ) {s : ℝ} (hs : 0 ≤ s) : ENNReal.ofReal (priceP s - r*s) ≤ freeE r :=
  le_iSup (fun s : {s : ℝ // 0 ≤ s} => ENNReal.ofReal (priceP s - r * s)) ⟨s, hs⟩

/-- **The curve for few bins.** -/
theorem curve_bounds {r : ℝ} (hr : 0 < r) : ENNReal.ofReal (1/(12*r^2)) ≤ freeE r ∧
    freeE r ≤ ENNReal.ofReal (r + 1/(12*r^2)) := by
  constructor
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_freeE r (s := 1/(6*r^3)) (by positivity))
    have h1 := priceP_ge (s := 1/(6*r^3)) (by positivity)
    have h2 : (6*(1/(6*r^3)))^(2/3:ℝ) = 1/r^2 := by
      rw [show 6*(1/(6*r^3)) = (1/r)^(3:ℕ) by field_simp, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2] at h1
    have h3 : 1/(12*r^2) = 1/r^2/4 - r*(1/(6*r^3)) := by field_simp; norm_num
    linarith
  · refine freeE_le fun s hs => ?_
    have h1 := price_bin hs (one_div_pos.2 hr)
    have h2 : (1/r)^2/12 + (1+s)/(1/r) = r + 1/(12*r^2) + r*s := by field_simp; ring
    linarith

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

/-- Small prices. -/
theorem price_near {c κ κ' : ℝ} (h : PriceLaw c) (hκ : κ < c) (hκ' : c < κ') :
    ∃ η : ℝ, 0 < η ∧ ∀ s, 0 < s → s ≤ η → κ * s^(5/6:ℝ) ≤ priceP s - SharpRisk.sharpC ∧
      priceP s - SharpRisk.sharpC ≤ κ' * s^(5/6:ℝ) := by
  obtain ⟨η, hη, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((h.eventually_const_lt hκ).and (h.eventually_lt_const hκ'))
  refine ⟨η, hη, fun s hs hsη => ?_⟩
  obtain ⟨h2, h3⟩ := h1 ⟨hs, hsη⟩
  have h4 : s^(-(5/6):ℝ) * (priceP s - SharpRisk.sharpC) * s^(5/6:ℝ) =
      priceP s - SharpRisk.sharpC := by
    rw [mul_right_comm, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
  have h5 : 0 ≤ s^(5/6:ℝ) := by positivity
  rw [← h4]
  exact ⟨mul_le_mul_of_nonneg_right h2.le h5, mul_le_mul_of_nonneg_right h3.le h5⟩

theorem curve_tail {c : ℝ} (hP : PriceLaw c) :
    Tendsto (fun r : ℝ => r^5 * ((freeE r).toReal - SharpRisk.sharpC)) atTop
      (𝓝 (5^5/6^6 * c^6)) := by
  have hc := hP.pos
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  have hF : Tendsto (fun κ : ℝ => 5^5/6^6 * κ^6) (𝓝 c) (𝓝 (5^5/6^6 * c^6)) :=
    (tendsto_id.pow 6).const_mul _
  have hs {κ l : ℝ} (hl : 0 < l) : l^5 * (5^5*κ^6/(6^6*l^5)) = 5^5/6^6 * κ^6 := by field_simp
  have hC : 0 ≤ SharpRisk.sharpC := by rw [← priceP_zero]; exact priceP_nonneg le_rfl
  refine tendsto_order.2 ⟨fun b hba => ?_, fun b hba => ?_⟩
  · obtain ⟨κ, h1, h2, h3⟩ := (((hF.eventually_const_lt hba).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hc)).exists
    obtain ⟨η, hη, h4⟩ := price_near hP h3 (lt_add_one c)
    have hlim : Tendsto (fun l : ℝ => (5*κ/6/l)^6) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 5*κ/6)).div_atTop tendsto_id).pow 6
    filter_upwards [hlim.eventually_le_const hη, eventually_gt_atTop 0] with r h5 hr
    rw [div_div] at h5
    have ht : 0 < (5*κ/(6*r))^6 := by positivity
    have h6 := (ENNReal.ofReal_le_iff_le_toReal
      ((curve_bounds hr).2.trans_lt ENNReal.ofReal_lt_top).ne).1 (le_freeE r ht.le)
    have h7 := max_five_six h2.le hr
    refine h1.trans_le ?_
    rw [← hs hr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [(h4 _ ht h5).1]
  · obtain ⟨κ, h1, h2⟩ := (((hF.eventually_lt_const hba).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi c))).exists
    have hκ : 0 < κ := hc.trans h2
    obtain ⟨η, hη, h4⟩ := price_near hP (sub_one_lt c) h2
    filter_upwards [eventually_ge_atTop (K / η^(1/6:ℝ)), eventually_gt_atTop 0] with r h5 hr
    refine lt_of_le_of_lt ?_ h1
    rw [← hs hr]
    have h6 : 0 ≤ 5^5*κ^6/(6^6*r^5) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sub_le_iff_le_add]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (freeE_le fun s hs0 => ?_)
    rcases hs0.eq_or_lt with rfl | ht0
    · rw [priceP_zero]; linarith
    rcases le_total s η with h7 | h7
    · linarith [(h4 s ht0 h7).2, sup_five_six hκ.le hr hs0]
    · linarith [hK s ht0, large_price hr hη h7 h5]

/-- **The curve ends at C.** There is one c > 0 with P(s) - C ~ c s^(5/6) as s → 0, and then
r⁵ (E(r) - C) → 5⁵/6⁶ c⁶ as r → ∞. -/
theorem curve_end : ∃ c : ℝ, 0 < c ∧ PriceLaw c ∧
    Tendsto (fun r : ℝ => r^5 * ((freeE r).toReal - SharpRisk.sharpC)) atTop
      (𝓝 (5^5/6^6 * c^6)) := by
  obtain ⟨c, hc, hP⟩ := exists_priceLaw
  exact ⟨c, hc, hP, curve_tail hP⟩

end OracleCount.SmallClaims
