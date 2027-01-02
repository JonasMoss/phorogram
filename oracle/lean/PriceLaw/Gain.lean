module

public import PriceLaw.Slope
public import Tolerance.Needed
import Mathlib.Tactic

/-! # The gain of a small price

Q = ∫ |f'|^{2/3} f^{-1/6} is `(budgetQ f).toReal`, the integral of `qDens f` (`budgetQ_integral`).
If Q is finite and `PriceLaw c` holds, then G*(t) - G*(0) is c Q t^{5/6} for small t (`gain_law`).
`dens_gain_law` says this for any price. `Few` has the number of bins that follows. -/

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

/-- A gain at x for any price P, scaled by t^{-5/6}. -/
theorem dens_scaled (P : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ f x) (ht : 0 < t) :
    t^(-(5/6):ℝ) * ((f x * |deriv f x|)^(2/3:ℝ) * (P (t / f x) - SharpRisk.sharpC)) =
    qDens f x * ((t / f x)^(-(5/6):ℝ) * (P (t / f x) - SharpRisk.sharpC)) := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [qDens, ← h0, zero_mul, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  have hs : 0 < t / f x := div_pos ht h0
  have h1 := weight_eq (abs_nonneg (deriv f x)) h0 ht.le
  have h2 : (t / f x)^(5/6:ℝ) * (t / f x)^(-(5/6):ℝ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  have h3 : t^(-(5/6):ℝ) * t^(5/6:ℝ) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  rw [qDens]
  linear_combination (-(f x * |deriv f x|)^(2/3:ℝ) * t^(-(5/6):ℝ) *
    (P (t / f x) - SharpRisk.sharpC)) * h2 + (t^(-(5/6):ℝ) * (t / f x)^(-(5/6):ℝ) *
    (P (t / f x) - SharpRisk.sharpC)) * h1 + (|deriv f x|^(2/3:ℝ) * f x^(-(1/6):ℝ) *
    (t / f x)^(-(5/6):ℝ) * (P (t / f x) - SharpRisk.sharpC)) * h3

theorem div_right_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => t / b) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ => t / b) (𝓝 0) (𝓝 (0/b)) := tendsto_id.div_const b
    rw [zero_div] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos ht hb

/-- **The gain of a small price**, for any price P with P(s) - P(0) about c s^{5/6}. -/
theorem dens_gain_law {P : ℝ → ℝ} {K : ℝ}
    (hP : Tendsto (fun s : ℝ => s^(-(5/6):ℝ) * (P s - SharpRisk.sharpC)) (𝓝[>] 0) (𝓝 c))
    (h0 : ∀ s, 0 ≤ s → SharpRisk.sharpC ≤ P s)
    (hK : ∀ s, 0 < s → P s - SharpRisk.sharpC ≤ K * s^(5/6:ℝ)) (h : H1Density f)
    (hi : ∀ t, 0 < t → IntervalIntegrable
      (fun x => (f x * |deriv f x|)^(2/3:ℝ) * (P (t / f x) - SharpRisk.sharpC)) volume 0 1)
    (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => t^(-(5/6):ℝ) * ∫ x in (0:ℝ)..1,
      (f x * |deriv f x|)^(2/3:ℝ) * (P (t / f x) - SharpRisk.sharpC)) (𝓝[>] 0)
      (𝓝 (c * (budgetQ f).toReal)) := by
  have hq := (budgetQ_finite h).1 hQ
  have h1 : Tendsto (fun t : ℝ => ∫ x in (0:ℝ)..1, t^(-(5/6):ℝ) * ((f x * |deriv f x|)^(2/3:ℝ) * (P (t / f x) - SharpRisk.sharpC))) (𝓝[>] 0)
      (𝓝 (∫ x in (0:ℝ)..1, qDens f x * c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => qDens f x * K) ?_ ?_ (hq.mul_const K) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      rw [uIoc_of_le zero_le_one]
      exact ((hi t ht').const_mul _).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      refine ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le zero_le_one] at hx
      have hx' := h.nonneg x (Ioc_subset_Icc_self hx)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (sub_nonneg.2 (h0 _ (div_nonneg ht'.le hx'))))),
        dens_scaled P hx' ht']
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
          (P (t / f x) - SharpRisk.sharpC))) (𝓝[>] 0) (𝓝 (qDens f x * c)) := by
        rcases hx'.eq_or_lt with h0 | h0
        · have h4 : qDens f x = 0 := by rw [qDens, ← h0, Real.zero_rpow (by norm_num), mul_zero]
          simp [h4]
        · exact (hP.comp (div_right_tendsto h0)).const_mul _
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using (dens_scaled P hx' ht).symm
  rw [intervalIntegral.integral_mul_const, ← budgetQ_integral h, mul_comm] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact intervalIntegral.integral_const_mul _ _

/-- **The gain of a small price**: G*(t) - G*(0) is about c Q t^{5/6}. -/
theorem gain_law (hP : PriceLaw c) (h : H1Density f) (hQ : budgetQ f ≠ ⊤) :
    Tendsto (fun t : ℝ => t^(-(5/6):ℝ) * (priceG f t - priceG f 0)) (𝓝[>] 0)
      (𝓝 (c * (budgetQ f).toReal)) := by
  obtain ⟨-, K, -, -, hK⟩ := priceP_order
  refine (dens_gain_law hP (fun s hs => priceP_zero ▸ priceP_mono (mem_Ici.2 le_rfl) hs hs) hK h
    (fun t ht => ?_) hQ).congr' ?_
  · refine ((price_integrable h ht.le).sub (price_integrable h le_rfl)).congr fun x _ => ?_
    simp only [zero_div, priceP_zero, mul_sub]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [priceG_gain h (le_of_lt ht)]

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

end OracleCount.PriceLimit
