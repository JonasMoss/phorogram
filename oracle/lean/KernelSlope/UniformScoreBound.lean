module

public import KernelSlope.UniformScore
import Mathlib.Tactic

/-! # Uniform size and second moment of a slope contribution

For oracle/notes/ratio-one-general.md, §1. Parseval gives order
b⁻³ for the second moment. A bound of the same order for the
absolute value suffices for a fixed-accuracy exponential tail.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b : ℝ}

/-- A uniform envelope obtained by decreasing the bandwidth in the squared weights. -/
theorem slopeScore_abs (hb : 0 < b) (x t : ℝ) : |slopeScore b x t| ≤ 64/b^3 := by
  obtain ⟨hs,hsum⟩ := weight_power (half_pos hb) 0
  norm_num [powC] at hs hsum
  have hle (k : ℕ) : Real.pi * k * weight b k ≤
      (Real.pi * k)^2 * weight (b/2) k ^ 2 := by
    have hk : Real.pi * k ≤ (Real.pi * k)^2 := by
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · simp
      have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hpi := Real.pi_gt_three
      nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
    have hw : weight b k ≤ weight (b/2) k ^ 2 := by
      rw [weight_sq,weight,Real.exp_le_exp]
      nlinarith [sq_nonneg (Real.pi * k * b)]
    exact mul_le_mul hk hw (weight_pos _ _).le (sq_nonneg _)
  rw [slopeScore, slopeSum, ← Real.norm_eq_abs]
  refine le_trans (tsum_of_norm_bounded (hs.mul_right 4).hasSum fun k => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,abs_mul (weight b k),
      abs_of_pos (weight_pos _ _),abs_of_nonneg (by positivity : 0 ≤ Real.pi * k)]
    have hw := weight_pos b k
    calc
      _ ≤ Real.pi * k * (weight b k * 2) * 2 := by
        gcongr
        · exact cosB_abs k t
        · exact sinB_abs k x
      _ = Real.pi * k * weight b k * 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hle k) (by norm_num)
  · rw [tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    ring

theorem slopeScore_energy (hb : 0 < b) (x : ℝ) :
    (∫ t in (0:ℝ)..1, slopeScore b x t ^ 2) ≤ 8/b^3 := by
  obtain ⟨hs,hsum⟩ := weight_power hb 0
  norm_num [powC] at hs hsum
  rw [slopeScore_eq]
  have hc := scoreCoef_fast hb x
  have hp := parseval hc.cos_cont
  rw [← hp.tsum_eq]
  refine (hp.summable.tsum_le_tsum (fun k => ?_) (hs.mul_right 4)).trans ?_
  · rw [hc.cos_coef,scoreCoef,neg_sq,mul_pow,mul_pow (weight b k),← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [abs_le.mp (sinB_abs k x)]
  · rw [tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    ring

theorem uniform_score {f : ℝ → ℝ} (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ x : ℝ,
      Continuous (slopeScore b x) ∧ (∀ t, |slopeScore b x t| ≤ C/b^3) ∧
      (∫ t, (slopeScore b x t)^2 ∂densLaw f) ≤ C/b^3 := by
  obtain ⟨F,hF⟩ := density_bound h
  refine ⟨64 + |F| * 8,by positivity,?_⟩
  intro b hb _ x
  have hc := slopeScore_cont hb x
  refine ⟨hc,fun t => (slopeScore_abs hb x t).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)),?_⟩
  have hf : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hq : Continuous fun t => slopeScore b x t ^ 2 := hc.pow 2
  rw [law_int h]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, |F| * (slopeScore b x t)^2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hf.mul hq.continuousOn).intervalIntegrable_of_Icc zero_le_one)
        ((hq.const_mul _).intervalIntegrable _ _) fun t ht => ?_
      have hle := hF t
      rw [ext_eq ht] at hle
      exact mul_le_mul_of_nonneg_right (hle.trans (le_abs_self _)) (sq_nonneg _)
    _ ≤ |F| * (8/b^3) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (slopeScore_energy hb x) (abs_nonneg _)
    _ ≤ (64 + |F| * 8)/b^3 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

end OracleCount.KernelSlope
