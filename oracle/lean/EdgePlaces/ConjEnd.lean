module

public import EdgePlaces.Ends
public import PriceLimit.Law
import PriceLaw.Gain
import Mathlib.Tactic

/-! # The end of the curve of a budget, from the price of one item

Let P(s) be the least cost per natural length when each charged item costs s. If P(s) - P(0) is about
c s^(5/6) for small s, then r^5 (`conj P r` - P(0)) → 5^5/6^6 c^6 (`conj_tail`), and `conj P` is a
curve as in `ends_limit` with p = 5 (`conj_end`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.EdgePlaces
open Budget
variable {P : ℝ → ℝ} {ψ : ℝ → ℝ≥0∞} {c C K a p r : ℝ}

theorem conj_le (h : ∀ s, 0 ≤ s → P s - r*s ≤ a) : conj P r ≤ ENNReal.ofReal a :=
  iSup_le fun s => ENNReal.ofReal_le_ofReal (h s.1 s.2)

theorem le_conj (P : ℝ → ℝ) (r : ℝ) {s : ℝ} (hs : 0 ≤ s) : ENNReal.ofReal (P s - r*s) ≤ conj P r :=
  le_iSup (fun s : {s : ℝ // 0 ≤ s} => ENNReal.ofReal (P s - r * s)) ⟨s, hs⟩

/-- One bin of length h per stretch h. -/
theorem price_bin {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) : priceP s ≤ h^2/12 + (1+s)/h := by
  have h3 := (priceP_mul_le hs hh one_pos).trans (priceRisk_one s 1 1 h one_pos)
  rw [Nat.cast_one, one_mul, one_pow, one_mul] at h3
  refine le_of_mul_le_mul_right (h3.trans_eq ?_) hh
  field_simp; ring

/-- Equal bins with r items per natural length. -/
theorem conj_bias (hP : ∀ s h, 0 ≤ s → 0 < h → P s ≤ h^2/12 + (1+s)/h) (hr : 0 < r) :
    conj P r ≤ ENNReal.ofReal (r + 1/(12*r^2)) := by
  refine conj_le fun s hs => ?_
  have h1 := hP s (1/r) hs (one_div_pos.2 hr)
  have h2 : (1/r)^2/12 + (1+s)/(1/r) = r + 1/(12*r^2) + r*s := by field_simp; ring
  linarith

/-- The bound by equal bins is enough for `EndLaw.below`. -/
theorem below_of_bias (hC : 0 ≤ C)
    (lim : Tendsto (fun r : ℝ => r^p * ((ψ r).toReal - C)) atTop (𝓝 c))
    (h : ∀ r, 0 < r → ψ r ≤ ENNReal.ofReal (r + 1/(12*r^2))) :
    ∃ A : ℝ, ∀ r, 0 < r → ψ r ≤ ENNReal.ofReal (C + A * (r^(-p) + r^(-2:ℝ))) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (lim.eventually_lt_const (lt_add_one c))
  set M := max R 0
  refine ⟨|c+1| + (M^3 + 1), fun r hr => ?_⟩
  have h0 : r^(-2:ℝ) = 1/r^2 := by
    rw [Real.rpow_neg hr.le, one_div]; norm_num
  have h1 : 0 ≤ r^(-p) := by positivity
  have h2 : 0 ≤ r^(-2:ℝ) := by positivity
  have h3 : 0 ≤ M := le_max_right _ _
  have h4 : 0 ≤ (M^3+1) * r^(-p) := by positivity
  have h5 : 0 ≤ |c+1| * r^(-2:ℝ) := by positivity
  have h6 : 0 ≤ (M^3+1) * r^(-2:ℝ) := by positivity
  have h7 : 0 ≤ |c+1| * r^(-p) := by positivity
  rcases le_total M r with h8 | h8
  · rw [← ENNReal.ofReal_toReal ((h r hr).trans_lt ENNReal.ofReal_lt_top).ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have h9 := mul_le_mul_of_nonneg_right (hR r ((le_max_left _ _).trans h8)).le h1
    rw [mul_right_comm, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul] at h9
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (c+1)) h1]
  · refine (h r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have h9 : r + 1/(12*r^2) ≤ (M^3+1) * r^(-2:ℝ) := by
      rw [h0]
      have h10 : r^3 ≤ M^3 := pow_le_pow_left₀ hr.le h8 3
      have e : r + 1/(12*r^2) = (r^3 + 1/12) * (1/r^2) := by field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- Small prices. -/
theorem price_near {κ κ' : ℝ} (h : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (P s - C)) (𝓝[>] 0) (𝓝 c))
    (hκ : κ < c) (hκ' : c < κ') : ∃ η : ℝ, 0 < η ∧ ∀ s, 0 < s → s ≤ η →
      κ * s^(5/6:ℝ) ≤ P s - C ∧ P s - C ≤ κ' * s^(5/6:ℝ) := by
  obtain ⟨η, hη, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((h.eventually_const_lt hκ).and (h.eventually_lt_const hκ'))
  refine ⟨η, hη, fun s hs hsη => ?_⟩
  obtain ⟨h2, h3⟩ := h1 ⟨hs, hsη⟩
  have h4 : s^(-(5/6):ℝ) * (P s - C) * s^(5/6:ℝ) = P s - C := by
    rw [mul_right_comm, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
  have h5 : 0 ≤ s^(5/6:ℝ) := by positivity
  rw [← h4]
  exact ⟨mul_le_mul_of_nonneg_right h2.le h5, mul_le_mul_of_nonneg_right h3.le h5⟩

/-- **The end of the curve.** -/
theorem conj_tail (hC : 0 ≤ C) (h0 : P 0 = C) (hc : 0 < c)
    (law : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (P s - C)) (𝓝[>] 0) (𝓝 c))
    (hK : ∀ s, 0 < s → P s - C ≤ K * s^(5/6:ℝ)) (hf : ∀ r, 0 < r → conj P r ≠ ⊤) :
    Tendsto (fun r : ℝ => r^5 * ((conj P r).toReal - C)) atTop (𝓝 (5^5/6^6 * c^6)) := by
  have hF : Tendsto (fun κ : ℝ => 5^5/6^6 * κ^6) (𝓝 c) (𝓝 (5^5/6^6 * c^6)) :=
    (tendsto_id.pow 6).const_mul _
  have hs {κ l : ℝ} (hl : 0 < l) : l^5 * (5^5*κ^6/(6^6*l^5)) = 5^5/6^6 * κ^6 := by field_simp
  refine tendsto_order.2 ⟨fun b hba => ?_, fun b hba => ?_⟩
  · obtain ⟨κ, h1, h2, h3⟩ := (((hF.eventually_const_lt hba).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hc)).exists
    obtain ⟨η, hη, h4⟩ := price_near law h3 (lt_add_one c)
    have hlim : Tendsto (fun l : ℝ => (5*κ/6/l)^6) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 5*κ/6)).div_atTop tendsto_id).pow 6
    filter_upwards [hlim.eventually_le_const hη, eventually_gt_atTop 0] with r h5 hr
    rw [div_div] at h5
    have ht : 0 < (5*κ/(6*r))^6 := by positivity
    have h6 := (ENNReal.ofReal_le_iff_le_toReal (hf r hr)).1 (le_conj P r ht.le)
    have h7 := max_five_six h2.le hr
    refine h1.trans_le ?_
    rw [← hs hr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [(h4 _ ht h5).1]
  · obtain ⟨κ, h1, h2⟩ := (((hF.eventually_lt_const hba).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi c))).exists
    have hκ : 0 < κ := hc.trans h2
    obtain ⟨η, hη, h4⟩ := price_near law (sub_one_lt c) h2
    filter_upwards [eventually_ge_atTop (K / η^(1/6:ℝ)), eventually_gt_atTop 0] with r h5 hr
    refine lt_of_le_of_lt ?_ h1
    rw [← hs hr]
    have h6 : 0 ≤ 5^5*κ^6/(6^6*r^5) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sub_le_iff_le_add]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (conj_le fun s hs0 => ?_)
    rcases hs0.eq_or_lt with rfl | ht0
    · rw [h0]; linarith
    rcases le_total s η with h7 | h7
    · linarith [(h4 s ht0 h7).2, sup_five_six hκ.le hr hs0]
    · linarith [hK s ht0, PriceLimit.large_price hr hη h7 h5]

/-- **From the price of one item to a curve with p = 5.** -/
theorem conj_end (hC : 0 ≤ C) (h0 : P 0 = C) (hc : 0 < c)
    (law : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (P s - C)) (𝓝[>] 0) (𝓝 c))
    (hK : ∀ s, 0 < s → P s - C ≤ K * s^(5/6:ℝ))
    (hP : ∀ s h, 0 ≤ s → 0 < h → P s ≤ h^2/12 + (1+s)/h) :
    EndLaw (conj P) C (5^5/6^6 * c^6) 5 := by
  have hf (r : ℝ) (hr : 0 < r) : conj P r ≠ ⊤ := ((conj_bias hP hr).trans_lt ENNReal.ofReal_lt_top).ne
  have hlim : Tendsto (fun r : ℝ => r^(5:ℝ) * ((conj P r).toReal - C)) atTop
      (𝓝 (5^5/6^6 * c^6)) := by
    refine (conj_tail hC h0 hc law hK hf).congr fun r => ?_
    rw [← Real.rpow_natCast]; norm_num
  have hc' : 0 < 5^5/6^6 * c^6 := by positivity
  refine ⟨hC, hc', by norm_num, hlim, fun R => ?_, below_of_bias hC hlim fun r hr => conj_bias hP hr⟩
  obtain ⟨r, h1, h2, h3⟩ := ((hlim.eventually_const_lt hc').and
    ((eventually_ge_atTop R).and (eventually_gt_atTop 0))).exists
  have h4 : 0 < (conj P r).toReal - C := pos_of_mul_pos_right h1 (by positivity)
  refine ⟨_, h4, fun s _ hs => ?_⟩
  rw [add_sub_cancel, ENNReal.ofReal_toReal (hf r h3)]
  exact conj_anti (hs.trans h2)

end OracleCount.EdgePlaces
