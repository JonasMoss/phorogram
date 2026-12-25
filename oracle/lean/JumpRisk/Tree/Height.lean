module

public import JumpRisk.Tree.Smooth
public import JumpRisk.Tree.Line
public import JumpRisk.Measurable

/-! # The least integer bound of a density of bounded variation

`exists_box`: f equals almost everywhere a measurable density g with values in [0,M], where M ≥ 1
is an integer. M is the least one, so f > M - 1 near some point, since f is continuous almost
everywhere. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {f : ℝ → ℝ}

theorem exists_box (h : BVDensity f) : ∃ (M : ℕ) (g : ℝ → ℝ), 1 ≤ M ∧ Box M g ∧
    (∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x) ∧ densLaw g = densLaw f ∧
    ∃ x ∈ Ioc (0:ℝ) 1, ∃ r > 0, ∀ y ∈ Ioc (0:ℝ) 1, |y - x| < r → (M:ℝ) - 1 < f y := by
  classical
  have hex : ∃ m : ℕ, ∀ᵐ x ∂unitVol, f x ≤ m := by
    obtain ⟨B, -, hB⟩ := h.bounded
    refine ⟨⌈B⌉₊, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (le_abs_self _).trans ((hB x (Ioc_subset_Icc_self hx)).trans (Nat.le_ceil B))
  have hM := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (H := hex) (m := m)
  set M := Nat.find hex
  have hM1 : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · exfalso
      have h1 : ∫ x, f x ∂unitVol ≤ 0 := integral_nonpos_of_ae (hM.mono fun x hx => by
        simpa [h0] using hx)
      have h2 := h.mass
      rw [intervalIntegral.integral_of_le zero_le_one] at h2
      unfold unitVol at h1
      linarith
    · exact h0
  let m := h.aemeasurable.mk f
  let g : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator fun x => max 0 (min M (m x))
  have hg : ∀ᵐ x, x ∈ Ioc (0:ℝ) 1 → g x = f x := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h.aemeasurable.ae_eq_mk, hM, ae_restrict_mem measurableSet_Ioc]
      with x h1 h2 h3
    simp only [g, indicator_of_mem h3, m, ← h1]
    rw [min_eq_right h2, max_eq_right (h.nonneg x (Ioc_subset_Icc_self h3))]
  have hl : densLaw g = densLaw f := by
    refine withDensity_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mpr hg] with x hx
    rw [hx]
  have hm : Measurable m := h.aemeasurable.measurable_mk
  refine ⟨M, g, hM1, ⟨?_, fun x => ?_, fun x => ?_, fun x hx => by simp [g, hx], hl ▸ h.prob⟩,
    hg, hl, ?_⟩
  · exact Measurable.indicator (by fun_prop) measurableSet_Ioc
  · exact indicator_nonneg (fun _ _ => le_max_left _ _) x
  · by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp only [g, indicator_of_mem hx]
      exact max_le (Nat.cast_nonneg _) (min_le_left _ _)
    · simp [g, hx]
  · have h1 : ∃ᵐ x ∂unitVol, ¬ f x ≤ ((M - 1 : ℕ) : ℝ) :=
      not_eventually.mp (hmin (M-1) (by omega))
    have h2 : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 ∧ DifferentiableWithinAt ℝ f (Icc 0 1) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
        h.bv.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem] with x h3 h4
      exact ⟨h3, h4 (Ioc_subset_Icc_self h3)⟩
    obtain ⟨x, h3, h4, h5⟩ := (h1.and_eventually h2).exists
    rw [not_le, Nat.cast_sub hM1, Nat.cast_one] at h3
    obtain ⟨r, hr, h6⟩ := Metric.mem_nhdsWithin_iff.mp
      (h5.continuousWithinAt.eventually (lt_mem_nhds h3))
    exact ⟨x, h4, r, hr, fun y hy hyx => h6 ⟨by rwa [Metric.mem_ball, Real.dist_eq],
      Ioc_subset_Icc_self hy⟩⟩

end OracleCount.JumpRisk
