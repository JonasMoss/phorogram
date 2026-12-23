module

public import SharpCount.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The triangular kernel: size, slope, support and total mass. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {a x y : ℝ}

theorem bump_nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ tri a x := div_nonneg (le_max_left _ _) ha.le

theorem bump_le (ha : 0 < a) (x : ℝ) : tri a x ≤ 1/a := by
  refine div_le_div_of_nonneg_right (max_le zero_le_one ?_) ha.le
  linarith [div_nonneg (abs_nonneg x) ha.le]

theorem bump_abs (ha : 0 < a) (x : ℝ) : |tri a x| ≤ 1/a := by
  rw [abs_of_nonneg (bump_nonneg ha x)]; exact bump_le ha x

theorem bump_eq_zero (ha : 0 < a) (h : a ≤ |x|) : tri a x = 0 := by
  have : 1 ≤ |x|/a := (one_le_div ha).mpr h
  rw [tri, max_eq_left (by linarith), zero_div]

theorem bump_continuous (a : ℝ) : Continuous (tri a) := by unfold tri; fun_prop

theorem bump_lipschitz (ha : 0 < a) (x y : ℝ) : |tri a x - tri a y| ≤ |x-y|/a^2 := by
  unfold tri
  rw [← sub_div, abs_div, abs_of_pos ha, sq, ← div_div]
  rw [max_comm 0, max_comm 0]
  refine div_le_div_of_nonneg_right ((abs_max_sub_max_le_abs _ _ _).trans ?_) ha.le
  rw [show 1 - |x|/a - (1 - |y|/a) = (|y| - |x|)/a by ring, abs_div, abs_of_pos ha, abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) ha.le

theorem bump_integrable (ha : 0 < a) : Integrable (tri a) := by
  refine (bump_continuous a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) ?_)
  intro x hx
  by_contra hn
  refine hx (bump_eq_zero ha ?_)
  by_contra! h
  exact hn ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

theorem bump_integral (ha : 0 < a) : ∫ x, tri a x = 1 := by
  have h0 : ∫ x, tri a x = 2 * ∫ x in Ioi (0:ℝ), tri a x := by
    have := integral_comp_abs (f := tri a)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [tri]
  have h1 : ∫ x in Ioi (0:ℝ), tri a x = ∫ x in Ioc 0 a, (1 - x/a)/a := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [indicator, mem_Ioi, mem_Ioc]
    by_cases h : 0 < x
    · by_cases h' : x ≤ a
      · simp only [h, h', and_self, ite_true, tri, abs_of_pos h]
        rw [max_eq_right]; linarith [(div_le_one ha).mpr h']
      · simp only [h, h', and_false, ite_true, ite_false]
        exact bump_eq_zero ha (by rw [abs_of_pos h]; linarith)
    · simp [h]
  rw [h0, h1, ← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.div_const a),
    intervalIntegral.integral_div, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

/-- The mass on a short interval is its length times the value at the left end. -/
theorem bump_short (ha : 0 < a) {ε : ℝ} (he : 0 ≤ ε) (x : ℝ) :
    |(∫ h in Ico x (x+ε), tri a h) - ε * tri a x| ≤ ε^2/a^2 := by
  have h1 : ε * tri a x = ∫ _ in Ico x (x+ε), tri a x := by
    rw [setIntegral_const, volume_real_Ico, smul_eq_mul, max_eq_left (by linarith)]; ring
  rw [h1, ← integral_sub (bump_integrable ha).integrableOn (integrableOn_const (by simp))]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico x (x+ε))
    (f := fun h => tri a h - tri a x) (C := ε/a^2) (by simp) (fun h hh => by
      rw [norm_eq_abs]
      refine (bump_lipschitz ha _ _).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg a))
      rw [abs_of_nonneg (by linarith [hh.1])]; linarith [hh.2])
  rw [volume_real_Ico, norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [max_eq_left (by linarith)]; ring

end OracleCount.SharpCount
