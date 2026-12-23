module

public import PhiFinite.LevelDefs
import Mathlib.Tactic

/-! # Large steps are rare

Stage 9, part C, in `oracle/notes/phi-law-finite.md`. A path has a step above δ^(-1/16) near a
given window with probability at most δ⁴ (`quiet_prob`). There are at most K/δ steps, and the
moment of order 96 gives δ⁶ for each of them. -/

open MeasureTheory ProbabilityTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk

/-- The moment of order 96 of a step. -/
def stepMoment : ℝ := ∫ x, x^96 ∂gaussianReal 0 1

theorem stepMoment_nonneg : 0 ≤ stepMoment :=
  integral_nonneg fun x => (show Even 96 by decide).pow_nonneg x

theorem step_high {r : ℝ} (hr : 0 < r) (k : ℕ) :
    gaussLaw.real {g | r < |g k|} ≤ stepMoment / r^96 := by
  have hl : HasLaw (fun g : ℕ → ℝ => g k) (gaussianReal 0 1) gaussLaw :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have h1 : Integrable (fun x : ℝ => x^96) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 96).integrable_norm_pow (by norm_num)
    refine h.congr (ae_of_all _ fun x => ?_)
    exact (show Even 96 by decide).pow_abs x
  have h2 : Integrable (fun g : ℕ → ℝ => (g k)^96) gaussLaw := by
    rw [← hl.map_eq] at h1
    exact h1.comp_aemeasurable hl.aemeasurable
  have h3 : ∫ g : ℕ → ℝ, (g k)^96 ∂gaussLaw = stepMoment := by
    rw [stepMoment, ← hl.map_eq]
    exact (integral_map (f := fun x : ℝ => x^96) hl.aemeasurable
      (measurable_id.pow_const 96).aestronglyMeasurable).symm
  have h4 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun g : ℕ → ℝ => (show Even 96 by decide).pow_nonneg (g k)) h2 (r^96)
  rw [le_div_iff₀' (by positivity), ← h3]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun g hg => ?_) (by positivity)) h4
  change r^96 ≤ (g k)^96
  rw [← (show Even 96 by decide).pow_abs (g k)]
  exact pow_le_pow_left₀ hr.le (le_of_lt hg) 96

theorem quiet_prob : ∀ Y : ℝ, 0 < Y → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (a : ℕ), 0 < δ → δ ≤ δ₀ →
    gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4 := by
  intro Y hY
  have hC := stepMoment_nonneg
  set C := stepMoment
  refine ⟨min 1 (1/((4*Y+3)*C+1)), by positivity, fun δ a hδ hδ₀ => ?_⟩
  have d1 := hδ₀.trans (min_le_left _ _)
  have d2 := hδ₀.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at d2
  set r := δ^(-(1/16) : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hδ _
  have hr6 : r^96 = (δ^6)⁻¹ := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_natCast, ← Real.rpow_neg hδ.le]
    norm_num
  set n := ⌊(2*Y+1)/δ⌋₊
  have hn : (n:ℝ) ≤ (2*Y+1)/δ := Nat.floor_le (by positivity)
  let A := Finset.Icc (a-n) (a+n)
  have hsub : {g | ¬ Quiet δ Y a g} ⊆ ⋃ k ∈ A, {g : ℕ → ℝ | r < |g k|} := by
    intro g hg
    have hg' : ¬ ∀ k : ℕ, δ * |(k:ℝ) - a| ≤ 2*Y + 1 → |g k| ≤ r := hg
    push Not at hg'
    obtain ⟨k, h1, h2⟩ := hg'
    refine mem_iUnion₂.2 ⟨k, ?_, h2⟩
    rw [← le_div_iff₀' hδ] at h1
    have h3 := abs_le.1 h1
    have h4 : k ≤ a + n := by
      rcases le_total k a with h | h
      · omega
      · have h5 : ((k-a : ℕ):ℝ) ≤ (2*Y+1)/δ := by rw [Nat.cast_sub h]; exact h3.2
        have h6 : k-a ≤ n := Nat.le_floor h5
        omega
    have h5 : a - n ≤ k := by
      rcases le_total a k with h | h
      · omega
      · have h5 : ((a-k : ℕ):ℝ) ≤ (2*Y+1)/δ := by rw [Nat.cast_sub h]; linarith [h3.1]
        have h6 : a-k ≤ n := Nat.le_floor h5
        omega
    exact Finset.mem_Icc.2 ⟨h5, h4⟩
  have hcard : (A.card : ℝ) ≤ (4*Y+3)/δ := by
    have h1 : A.card ≤ 2*n+1 := by rw [Nat.card_Icc]; omega
    have h2 : (A.card : ℝ) ≤ 2*n+1 := by exact_mod_cast h1
    have h3 : 1 ≤ 1/δ := by rw [le_div_iff₀ hδ]; linarith
    have h4 : (4*Y+3)/δ = 2*((2*Y+1)/δ) + 1/δ := by ring
    linarith
  calc _ ≤ gaussLaw.real (⋃ k ∈ A, {g : ℕ → ℝ | r < |g k|}) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ A, gaussLaw.real {g : ℕ → ℝ | r < |g k|} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ A, C/r^96 := Finset.sum_le_sum fun k _ => step_high hr0 k
    _ = A.card * (C*δ^6) := by
      rw [Finset.sum_const, nsmul_eq_mul, hr6, div_inv_eq_mul]
    _ ≤ (4*Y+3)/δ * (C*δ^6) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = δ*((4*Y+3)*C) * δ^4 := by field_simp
    _ ≤ 1 * δ^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = δ^4 := one_mul _

end OracleCount.PhiFinite
