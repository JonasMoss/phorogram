module

public import PseudoRegular.RunLaw
public import PriceLaw.Gain
import Mathlib.Tactic

/-! # From the run price law to the exact fifth power coefficient

The domination and duality arguments follow PriceLaw.Gain. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk Budget Tolerance PriceLimit

variable {f : ℝ → ℝ} {c : ℝ}

/-- The gain at x, scaled by t^{-5/6}. -/
theorem extraD_scaled {x : ℝ} (hx : 0 ≤ f x) (ht : 0 < t) : t^(-(5/6):ℝ) * extraD f t x =
    qDens f x * ((t / f x)^(-(5/6):ℝ) * (priceU (t / f x) - SharpRisk.sharpC)) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [extraD, qDens, ← h0, zero_mul, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  have hs : 0 < t / f x := div_pos ht h0
  have h1 := weight_eq (abs_nonneg (deriv f x)) h0 ht.le
  have h2 : (t / f x)^(5/6:ℝ) * (t / f x)^(-(5/6):ℝ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  have h3 : t^(-(5/6):ℝ) * t^(5/6:ℝ) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  rw [extraD, qDens]
  linear_combination (-(f x * |deriv f x|)^(2/3:ℝ) * t^(-(5/6):ℝ) *
    (priceU (t / f x) - SharpRisk.sharpC)) * h2 + (t^(-(5/6):ℝ) * (t / f x)^(-(5/6):ℝ) *
    (priceU (t / f x) - SharpRisk.sharpC)) * h1 + (|deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ) *
    (t / f x)^(-(5/6):ℝ) * (priceU (t / f x) - SharpRisk.sharpC)) * h3

/-- **The gain of a small price**: G*(t) - G*(0) is about c Q t^{5/6}. -/
theorem RunLaw.gain (hP : RunLaw c) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => t^(-(5/6):ℝ) * (runG f t - oracleC f)) (𝓝[>] 0)
      (𝓝 (c * (budgetQ f).toReal)) := by
  unfold oracleC
  rw [← runG_free]
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  have hq := (budgetQ_finite h).1 hQ
  have h1 : Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, t^(-(5/6):ℝ) * extraD f t x) (𝓝[>] 0)
      (𝓝 (∫ x in (0:ℝ)..1, qDens f x * c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => qDens f x * K) ?_ ?_ (hq.mul_const K) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have h2 := ((run_integrable h ht'.le).sub (run_integrable h le_rfl)).const_mul
        (t^(-(5/6):ℝ))
      rw [uIoc_of_le zero_le_one]
      refine h2.1.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
      simp only [extraD, zero_div, priceU_zero, mul_sub]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      refine ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx' := h.nonneg x (Ioc_subset_Icc_self hx)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (extraD_nonneg ht'.le hx')),
        extraD_scaled hx' ht']
      rcases hx'.eq_or_lt with h0 | h0
      · rw [qDens, ← h0, Real.zero_rpow (by norm_num)]; simp
      refine mul_le_mul_of_nonneg_left ?_ (qDens_nonneg hx')
      have hs : 0 < t / f x := div_pos ht' h0
      refine (mul_le_mul_of_nonneg_left (hK _ hs) (by positivity)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, mul_one]
    · refine ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx' := h.nonneg x (Ioc_subset_Icc_self hx)
      have h3 : Tendsto (fun t : ℝ => qDens f x * ((t / f x)^(-(5/6):ℝ) *
          (priceU (t / f x) - SharpRisk.sharpC))) (𝓝[>] 0) (𝓝 (qDens f x * c)) := by
        rcases hx'.eq_or_lt with h0 | h0
        · have h4 : qDens f x = 0 := by rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero]
          simp [h4]
        · exact (hP.comp (div_right_tendsto h0)).const_mul _
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (extraD_scaled hx' ht).symm
  rw [intervalIntegral.integral_mul_const, ← budgetQ_integral h, mul_comm] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [intervalIntegral.integral_const_mul, runG_gain h (le_of_lt ht)]
  rfl

/-! ### The supremum -/

/-- The bound for all prices, with a constant that does not depend on f. -/
theorem run_gain_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → ℝ, H1Density f → budgetQ f ≠ ⊤ → ∀ t, 0 ≤ t →
    runG f t - runG f 0 ≤ K * (budgetQ f).toReal * t^(5/6:ℝ) := by
  obtain ⟨-, K, -, -, hK⟩ := priceU_order
  exact ⟨max K 0, le_max_right _ _, fun f h hQ t ht => extra_le (fun s hs => (hK s hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (le_max_right _ _) h hQ ht⟩

/-- The bounds for small prices that follow from `RunLaw.gain`. -/
theorem run_gain_near {a κ κ' : ℝ} (h : Tendsto (fun t : ℝ => t^(-(5/6):ℝ) *
    (runG f t - runG f 0)) (𝓝[>] 0) (𝓝 a)) (hκ : κ < a) (hκ' : a < κ') :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t ≤ r → κ * t^(5/6:ℝ) ≤ runG f t - runG f 0 ∧
      runG f t - runG f 0 ≤ κ' * t^(5/6:ℝ) := by
  obtain ⟨r, hr, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((h.eventually_const_lt hκ).and (h.eventually_lt_const hκ'))
  refine ⟨r, hr, fun t ht htr => ?_⟩
  obtain ⟨h2, h3⟩ := h1 ⟨ht, htr⟩
  have h4 : t^(-(5/6):ℝ) * (runG f t - runG f 0) * t^(5/6:ℝ) = runG f t - runG f 0 := by
    rw [mul_right_comm, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
  have h5 : 0 ≤ t^(5/6:ℝ) := by positivity
  rw [← h4]
  exact ⟨mul_le_mul_of_nonneg_right h2.le h5, mul_le_mul_of_nonneg_right h3.le h5⟩

/-- **Many runs, the exact limit.** If U(s) - U(0) is about c s^{5/6} and Q is finite, then the loss
constant capG(l) with l n^{1/3} runs exceeds the constant O of the oracle by about
5^5/6^6 c^6 Q^6 l^{-5}. -/
theorem RunLaw.fifth (hP : RunLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) : Tendsto (fun l : ℝ => l^5 * (capG f l - oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (budgetQ f).toReal^6)) := by
  have ha : 0 < c * (budgetQ f).toReal := mul_pos hP.pos (q_pos h hne hQ)
  have hg := RunLaw.gain hP h hQ
  unfold oracleC at hg
  rw [← runG_free] at hg
  obtain ⟨K, hK, hb⟩ := run_gain_bound
  rw [show 5^5/6^6 * c^6 * (budgetQ f).toReal^6 = 5^5/6^6 * (c * (budgetQ f).toReal)^6 by ring]
  set a := c * (budgetQ f).toReal
  have hF : Tendsto (fun κ : ℝ => 5^5/6^6 * κ^6) (𝓝 a) (𝓝 (5^5/6^6 * a^6)) :=
    (tendsto_id.pow 6).const_mul _
  have hs {κ l : ℝ} (hl : 0 < l) : l^5 * (5^5*κ^6/(6^6*l^5)) = 5^5/6^6 * κ^6 := by field_simp
  refine tendsto_order.2 ⟨fun b hba => ?_, fun b hba => ?_⟩
  · obtain ⟨κ, h1, h2, h3⟩ := (((hF.eventually_const_lt hba).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ha)).exists
    obtain ⟨r, hr, h4⟩ := run_gain_near hg h3 (lt_add_one a)
    have hlim : Tendsto (fun l : ℝ => (5*κ/6/l)^6) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 5*κ/6)).div_atTop tendsto_id).pow 6
    filter_upwards [hlim.eventually_le_const hr, eventually_gt_atTop 0] with l h5 hl
    rw [div_div] at h5
    have ht : 0 < (5*κ/(6*l))^6 := by positivity
    have h6 := capG_gain_ge h hl ht.le
    have h7 := max_five_six h2.le hl
    refine h1.trans_le ?_
    rw [← hs hl]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold oracleC
    linarith [(h4 _ ht h5).1]
  · obtain ⟨κ, h1, h2⟩ := (((hF.eventually_lt_const hba).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi a))).exists
    have hκ : 0 < κ := ha.trans h2
    obtain ⟨r, hr, h4⟩ := run_gain_near hg (sub_one_lt a) h2
    filter_upwards [eventually_ge_atTop (K * (budgetQ f).toReal / r^(1/6:ℝ)),
      eventually_gt_atTop 0] with l h5 hl
    refine lt_of_le_of_lt ?_ h1
    rw [← hs hl]
    refine mul_le_mul_of_nonneg_left (capG_gain_le fun t ht => ?_) (by positivity)
    have h6 : 0 ≤ 5^5*κ^6/(6^6*l^5) := by positivity
    rcases ht.eq_or_lt with rfl | ht0
    · simpa using h6
    rcases le_total t r with h7 | h7
    · linarith [(h4 t ht0 h7).2, sup_five_six hκ.le hl ht]
    · linarith [hb f h hQ t ht, PriceLimit.large_price hl hr h7 h5]

end OracleCount.PseudoRegular
