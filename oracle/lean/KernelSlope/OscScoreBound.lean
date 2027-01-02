module

public import KernelSlope.OscScore
import Mathlib.Tactic

/-! # Size and second moment of the kernel's second derivative

For oracle/notes/ratio-one-general.md, §1, (1.1). Parseval gives a
second moment of order b⁻⁵, uniformly in x. Multiplying the score
by b restores the b⁻³ bounds used in the slope concentration proof.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.KernelSlope
open GeneralPilot FrequencyRule SlopeRule

variable {b : ℝ} {f : ℝ → ℝ}

theorem bendScore_abs (hb : 0 < b) (x t : ℝ) : |bendScore b x t| ≤ 64/b^3 := by
  obtain ⟨hs,hsum⟩ := weight_power (half_pos hb) 0
  norm_num [powC] at hs hsum
  rw [bendScore,cosSum,← Real.norm_eq_abs]
  refine le_trans (tsum_of_norm_bounded (hs.mul_right 4).hasSum fun k => ?_) ?_
  · have hw : weight b k ≤ weight (b/2) k ^ 2 := by
      rw [weight_sq,weight,Real.exp_le_exp]
      nlinarith [sq_nonneg (Real.pi*k*b)]
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),
      abs_mul,abs_of_pos (weight_pos b k)]
    calc
      _ ≤ (Real.pi*k)^2 * (weight (b/2) k^2 * 2) * 2 := by
        gcongr
        · exact cosB_abs k x
        · exact cosB_abs k t
      _ = _ := by ring
  · rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem bendScore_energy (hb : 0 < b) (x : ℝ) :
    (∫ t in (0:ℝ)..1, bendScore b x t ^ 2) ≤ 32/b^5 := by
  obtain ⟨hs,hsum⟩ := weight_power hb 1
  norm_num [powC,Nat.factorial] at hs hsum
  have hc := bendScore_fast hb x
  have hp := parseval hc.cos_cont
  unfold bendScore
  rw [← hp.tsum_eq]
  refine (hp.summable.tsum_le_tsum (fun k => ?_) (hs.mul_right 4)).trans ?_
  · rw [hc.cos_coef,neg_sq,mul_pow,mul_pow (weight b k),← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [abs_le.mp (cosB_abs k x)]
  · rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right hsum (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

theorem bendScore_second_moment (h : H1Density f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : ℝ}, 0 < b → ∀ x : ℝ,
      (∫ t, (bendScore b x t)^2 ∂densLaw f) ≤ C/b^5 := by
  obtain ⟨F,hF⟩ := density_bound h
  refine ⟨|F| * 32,by positivity,?_⟩
  intro b hb x
  have hf : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hq : Continuous fun t => bendScore b x t ^ 2 := (bendScore_cont hb x).pow 2
  rw [law_int h]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, |F| * (bendScore b x t)^2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hf.mul hq.continuousOn).intervalIntegrable_of_Icc zero_le_one)
        ((hq.const_mul _).intervalIntegrable _ _) fun t ht => ?_
      have hle := hF t
      rw [ext_eq ht] at hle
      exact mul_le_mul_of_nonneg_right (hle.trans (le_abs_self _)) (sq_nonneg _)
    _ ≤ |F| * 32/b^5 := by
      rw [intervalIntegral.integral_const_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (bendScore_energy hb x) (abs_nonneg _)

theorem bend_score_bound (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℝ}, 0 < b → b ≤ 1 → ∀ x : ℝ,
      (∀ t, |b * bendScore b x t| ≤ C/b^3) ∧
      (∫ t, (b * bendScore b x t)^2 ∂densLaw f) ≤ C/b^3 := by
  obtain ⟨C,hC,hm⟩ := bendScore_second_moment h
  refine ⟨64+C,by positivity,?_⟩
  intro b hb hb1 x
  constructor
  · intro t
    rw [abs_mul,abs_of_pos hb]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans ((bendScore_abs hb x t).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity)))
  · simp only [mul_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hm hb x) (sq_nonneg _)).trans ?_
    rw [show b^2 * (C/b^5) = C/b^3 by field_simp]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

end OracleCount.KernelSlope
