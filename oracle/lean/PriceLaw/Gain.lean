module

public import PriceLaw.Slope
public import Tolerance.Needed
import Mathlib.Tactic

/-! # The exact order of G(l) - O for many bins

Q = ∫ |f'|^{2/3} f^{-1/6} is `(budgetQ f).toReal`, the integral of `qDens f` (`budgetQ_integral`).
If Q is finite and `PriceLaw c` holds, then G*(t) - G*(0) is c Q t^{5/6} for small t (`gain_law`).
So l^5 (G(l) - O) tends to 5^5/6^6 (c Q)^6 (`few_limit`), and the number of bins needed for the
tolerance δ is 5/6^{6/5} (c Q)^{6/5} δ^{-1/5} (`needed_limit`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open GeneralPilot SharpRisk Budget Tolerance

variable {f : ℝ → ℝ} {c l t K : ℝ}

/-! ### Q as an integral -/

theorem qDens_ae_nonneg (h : H1Density f) :
    0 ≤ᵐ[volume.restrict (Ioc 0 1)] qDens f :=
  (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    qDens_nonneg (h.nonneg x (Ioc_subset_Icc_self hx))

theorem qDens_meas (h : H1Density f) :
    AEStronglyMeasurable (qDens f) (volume.restrict (Ioc 0 1)) :=
  (((continuous_abs.measurable.comp (measurable_deriv f)).aemeasurable.pow_const _).mul
    ((dens_ae h).pow_const _)).aestronglyMeasurable

/-- Q is finite if and only if its integrand is integrable. -/
theorem budgetQ_finite (h : H1Density f) :
    budgetQ f ≠ ⊤ ↔ IntervalIntegrable (qDens f) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, budgetQ_eq h,
    lintegral_ofReal_ne_top_iff_integrable (qDens_meas h) (qDens_ae_nonneg h), IntegrableOn]

theorem budgetQ_integral (h : H1Density f) :
    (budgetQ f).toReal = ∫ x in (0:ℝ)..1, qDens f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, budgetQ_eq h,
    integral_eq_lintegral_of_nonneg_ae (qDens_ae_nonneg h) (qDens_meas h)]

theorem q_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hQ : budgetQ f ≠ ⊤) :
    0 < (budgetQ f).toReal := ENNReal.toReal_pos (budgetQ_pos h hne).ne' hQ

/-! ### The gain -/

/-- The gain at x, scaled by t^{-5/6}. -/
theorem gainD_scaled {x : ℝ} (hx : 0 ≤ f x) (ht : 0 < t) : t^(-(5/6):ℝ) * gainD f t x =
    qDens f x * ((t / f x)^(-(5/6):ℝ) * (priceP (t / f x) - SharpRisk.sharpC)) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [gainD, qDens, ← h0, zero_mul, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  have hs : 0 < t / f x := div_pos ht h0
  have h1 := weight_eq (abs_nonneg (deriv f x)) h0 ht.le
  have h2 : (t / f x)^(5/6:ℝ) * (t / f x)^(-(5/6):ℝ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  have h3 : t^(-(5/6):ℝ) * t^(5/6:ℝ) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  rw [gainD, qDens]
  linear_combination (-(f x * |deriv f x|)^(2/3:ℝ) * t^(-(5/6):ℝ) *
    (priceP (t / f x) - SharpRisk.sharpC)) * h2 + (t^(-(5/6):ℝ) * (t / f x)^(-(5/6):ℝ) *
    (priceP (t / f x) - SharpRisk.sharpC)) * h1 + (|deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ) *
    (t / f x)^(-(5/6):ℝ) * (priceP (t / f x) - SharpRisk.sharpC)) * h3

theorem div_right_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => t / b) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ => t / b) (𝓝 0) (𝓝 (0/b)) := tendsto_id.div_const b
    rw [zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hb

/-- **The gain of a small price**: G*(t) - G*(0) is about c Q t^{5/6}. -/
theorem gain_law (hP : PriceLaw c) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => t^(-(5/6):ℝ) * (priceG f t - priceG f 0)) (𝓝[>] 0)
      (𝓝 (c * (budgetQ f).toReal)) := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  have hq := (budgetQ_finite h).1 hQ
  have h1 : Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, t^(-(5/6):ℝ) * gainD f t x) (𝓝[>] 0)
      (𝓝 (∫ x in (0:ℝ)..1, qDens f x * c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => qDens f x * K) ?_ ?_ (hq.mul_const K) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have h2 := ((price_integrable h ht'.le).sub (price_integrable h le_rfl)).const_mul
        (t^(-(5/6):ℝ))
      rw [uIoc_of_le zero_le_one]
      refine h2.1.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
      simp only [gainD, zero_div, priceP_zero, mul_sub]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      refine ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx' := h.nonneg x (Ioc_subset_Icc_self hx)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gainD_nonneg ht'.le hx')),
        gainD_scaled hx' ht']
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
          (priceP (t / f x) - SharpRisk.sharpC))) (𝓝[>] 0) (𝓝 (qDens f x * c)) := by
        rcases hx'.eq_or_lt with h0 | h0
        · have h4 : qDens f x = 0 := by rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero]
          simp [h4]
        · exact (hP.comp (div_right_tendsto h0)).const_mul _
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (gainD_scaled hx' ht).symm
  rw [intervalIntegral.integral_mul_const, ← budgetQ_integral h, mul_comm] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [intervalIntegral.integral_const_mul, priceG_gain h (le_of_lt ht)]
  rfl

/-! ### The supremum -/

/-- The bound for all prices, with a constant that does not depend on f. -/
theorem gain_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → ℝ, H1Density f → budgetQ f ≠ ⊤ → ∀ t, 0 ≤ t →
    priceG f t - priceG f 0 ≤ K * (budgetQ f).toReal * t^(5/6:ℝ) := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  exact ⟨max K 0, le_max_right _ _, fun f h hQ t ht => gain_le (fun s hs => (hK s hs).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (le_max_right _ _) h hQ ht⟩

/-- Prices that are not small lose for large l. -/
theorem large_price {A r : ℝ} (hl0 : 0 < l) (hr : 0 < r) (hrt : r ≤ t) (hl : A / r^(1/6:ℝ) ≤ l) :
    A * t^(5/6:ℝ) ≤ l*t := by
  have ht0 : 0 < t := hr.trans_le hrt
  rw [div_le_iff₀ (by positivity)] at hl
  have h1 : r^(1/6:ℝ) ≤ t^(1/6:ℝ) := Real.rpow_le_rpow hr.le hrt (by norm_num)
  have h2 : l*t = l * t^(1/6:ℝ) * t^(5/6:ℝ) := by
    rw [mul_assoc, ← Real.rpow_add ht0]; norm_num
  rw [h2]
  exact mul_le_mul_of_nonneg_right (hl.trans (mul_le_mul_of_nonneg_left h1 hl0.le)) (by positivity)

/-- The bounds for small prices that follow from `gain_law`. -/
theorem gain_near {a κ κ' : ℝ} (h : Tendsto (fun t : ℝ => t^(-(5/6):ℝ) *
    (priceG f t - priceG f 0)) (𝓝[>] 0) (𝓝 a)) (hκ : κ < a) (hκ' : a < κ') :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t ≤ r → κ * t^(5/6:ℝ) ≤ priceG f t - priceG f 0 ∧
      priceG f t - priceG f 0 ≤ κ' * t^(5/6:ℝ) := by
  obtain ⟨r, hr, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((h.eventually_const_lt hκ).and (h.eventually_lt_const hκ'))
  refine ⟨r, hr, fun t ht htr => ?_⟩
  obtain ⟨h2, h3⟩ := h1 ⟨ht, htr⟩
  have h4 : t^(-(5/6):ℝ) * (priceG f t - priceG f 0) * t^(5/6:ℝ) = priceG f t - priceG f 0 := by
    rw [mul_right_comm, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
  have h5 : 0 ≤ t^(5/6:ℝ) := by positivity
  rw [← h4]
  exact ⟨mul_le_mul_of_nonneg_right h2.le h5, mul_le_mul_of_nonneg_right h3.le h5⟩

/-- **Few bins, the exact limit.** If P(s) - P(0) is about c s^{5/6} and Q is finite, then the loss
constant G(l) with l n^{1/3} bins exceeds the constant O of the oracle by about
5^5/6^6 c^6 Q^6 l^{-5}. -/
theorem few_limit (hP : PriceLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) : Tendsto (fun l : ℝ => l^5 * (budgetG f l - oracleC f)) atTop
      (𝓝 (5^5/6^6 * c^6 * (budgetQ f).toReal^6)) := by
  have ha : 0 < c * (budgetQ f).toReal := mul_pos hP.pos (q_pos h hne hQ)
  have hg := gain_law hP h hQ
  obtain ⟨K, hK, hb⟩ := gain_bound
  rw [show 5^5/6^6 * c^6 * (budgetQ f).toReal^6 = 5^5/6^6 * (c * (budgetQ f).toReal)^6 by ring]
  set a := c * (budgetQ f).toReal
  have hF : Tendsto (fun κ : ℝ => 5^5/6^6 * κ^6) (𝓝 a) (𝓝 (5^5/6^6 * a^6)) :=
    (tendsto_id.pow 6).const_mul _
  have hs {κ l : ℝ} (hl : 0 < l) : l^5 * (5^5*κ^6/(6^6*l^5)) = 5^5/6^6 * κ^6 := by field_simp
  refine tendsto_order.2 ⟨fun b hba => ?_, fun b hba => ?_⟩
  · obtain ⟨κ, h1, h2, h3⟩ := (((hF.eventually_const_lt hba).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ha)).exists
    obtain ⟨r, hr, h4⟩ := gain_near hg h3 (lt_add_one a)
    have hlim : Tendsto (fun l : ℝ => (5*κ/6/l)^6) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := 5*κ/6)).div_atTop tendsto_id).pow 6
    filter_upwards [hlim.eventually_le_const hr, eventually_gt_atTop 0] with l h5 hl
    rw [div_div] at h5
    have ht : 0 < (5*κ/(6*l))^6 := by positivity
    have h6 := budgetG_gain_ge h hl ht.le
    have h7 := max_five_six h2.le hl
    refine h1.trans_le ?_
    rw [← hs hl]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold oracleC
    linarith [(h4 _ ht h5).1]
  · obtain ⟨κ, h1, h2⟩ := (((hF.eventually_lt_const hba).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi a))).exists
    have hκ : 0 < κ := ha.trans h2
    obtain ⟨r, hr, h4⟩ := gain_near hg (sub_one_lt a) h2
    filter_upwards [eventually_ge_atTop (K * (budgetQ f).toReal / r^(1/6:ℝ)),
      eventually_gt_atTop 0] with l h5 hl
    refine lt_of_le_of_lt ?_ h1
    rw [← hs hl]
    refine mul_le_mul_of_nonneg_left (budgetG_gain_le fun t ht => ?_) (by positivity)
    have h6 : 0 ≤ 5^5*κ^6/(6^6*l^5) := by positivity
    rcases ht.eq_or_lt with rfl | ht0
    · simpa using h6
    rcases le_total t r with h7 | h7
    · linarith [(h4 t ht0 h7).2, sup_five_six hκ.le hl ht]
    · linarith [hb f h hQ t ht, large_price hl hr h7 h5]

/-- **The number of bins for a small tolerance**, the exact limit. Here n^{1/3} `needL f δ` bins are
needed for a loss within δ n^{-2/3} of the least loss (`needed_sure`). -/
theorem needed_limit (hP : PriceLaw c) (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    (hQ : budgetQ f ≠ ⊤) : Tendsto (fun δ : ℝ => δ^(1/5:ℝ) * needL f δ) (𝓝[>] 0)
      (𝓝 (5/6^(6/5:ℝ) * (c * (budgetQ f).toReal)^(6/5:ℝ))) := by
  have hq : 0 ≤ c * (budgetQ f).toReal := mul_nonneg hP.pos.le ENNReal.toReal_nonneg
  have h1 := ((few_limit hP h hne hQ).comp (needL_top h hne)).rpow_const
    (p := 1/5) (Or.inr (by norm_num))
  have e1 : (5^5/6^6 * c^6 * (budgetQ f).toReal^6 : ℝ)^(1/5:ℝ) =
      5/6^(6/5:ℝ) * (c * (budgetQ f).toReal)^(6/5:ℝ) := by
    rw [show (5^5/6^6 * c^6 * (budgetQ f).toReal^6 : ℝ) =
        5^5 * (c * (budgetQ f).toReal)^6 / 6^6 by ring,
      fifth_root (by positivity) hq (by positivity), fifth_pow (by norm_num),
      ← Real.rpow_natCast 6 6, ← Real.rpow_mul (by norm_num),
      show ((6:ℕ):ℝ) * -(1/5) = -(6/5) by norm_num, Real.rpow_neg (by norm_num)]
    ring
  rw [e1] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  obtain ⟨hl, h2, -⟩ := needL_spec h hne hδ'
  simp only [Function.comp_apply]
  rw [h2, add_sub_cancel_left, Real.mul_rpow (by positivity) hδ'.le, fifth_pow hl.le, mul_comm]

end OracleCount.PriceLimit
