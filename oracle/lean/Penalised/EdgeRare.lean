module
public import Penalised.GlueExpected
import Mathlib.Tactic

/-! A second moment envelope absorbs an exceptional set of small outer probability. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

theorem edge_rare {M ε : ℝ} (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {Y Z F : Ω → ℝ} {S : Set Ω},
      RiskBounds μ Z M M → Measurable Y → (∀ x, 0 ≤ Y x ∧ Y x ≤ Z x) →
      Integrable F μ → (∀ x, 0 ≤ F x) → μ.real S ≤ η →
      (∀ᵐ x ∂μ, x ∉ S → Y x ≤ F x) → (∫ x, Y x ∂μ) ≤ (∫ x, F x ∂μ) + ε := by
  let R := (M+1)/(ε/2)
  have hr : 0 < R := by unfold R; positivity
  have hR : M/R ≤ ε/2 := by
    rw [div_le_iff₀ hr,mul_comm (ε/2)]
    unfold R
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  refine ⟨ε/2/R,by positivity,?_⟩
  intro Ω _ μ _ Y Z F S hZ hY hy hF hf hbad hgood
  let s := toMeasurable μ S
  have hs : MeasurableSet s := measurableSet_toMeasurable μ S
  have hmS : μ.real s = μ.real S := by simp [s,measureReal_def]
  have hi : Integrable (s.indicator fun _ => R) μ := (integrable_const _).indicator hs
  have hY' : Integrable Y μ := hZ.int.mono' hY.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hy x).1).le.trans (hy x).2)
  have hk := integral_mono_ae hY' ((hF.add hi).add (hZ.int_sq.div_const R))
  simp only [Pi.add_apply] at hk
  refine (hk ?_).trans ?_
  · filter_upwards [hgood] with x hx
    simp only [Pi.add_apply]
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
      have hd : Z x ≤ R + Z x^2/R := by
        rw [← sub_le_iff_le_add',le_div_iff₀ hr]
        nlinarith [sq_nonneg (Z x - R)]
      linarith only [hd,(hy x).2,hf x]
    · rw [indicator_of_notMem h]
      have hh := hx (fun hu => h (subset_toMeasurable μ S hu))
      linarith only [hh,show 0 ≤ Z x ^ 2 / R by positivity]
  · have hf' : Integrable (fun x => F x + s.indicator (fun _ => R) x) μ := hF.add hi
    rw [integral_add hf' (hZ.int_sq.div_const R),integral_add hF hi,
      integral_indicator_const _ hs,integral_div,smul_eq_mul,hmS]
    have h₁ := (le_div_iff₀ hr).mp hbad
    have h₂ := (div_le_div_of_nonneg_right hZ.second hr.le).trans hR
    linarith

end OracleCount.Penalised
