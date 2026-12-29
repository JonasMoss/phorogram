module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Transferring the clipped near-tie count through a coupling

For oracle/notes/ratio-one-general.md, §5, Step 3a(e).
Only the ideal count needs a mean bound. Clipping on the original side
limits the cost of disagreements without assuming a measurable diagonal.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Measure (α × α)} {Y : Ω → α} {τ : α → ℝ} {δ U C : ℝ}

omit [IsProbabilityMeasure Q] in
theorem tie_clip_integrable (hY : Measurable Y) (ht : Measurable τ)
    (ht₀ : ∀ x, 0 ≤ τ x) (hC : 0 ≤ C) :
    Integrable (fun ω => min C (τ (Y ω))) P := by
  have hm : Measurable (fun ω => min C (τ (Y ω))) := measurable_const.min (ht.comp hY)
  refine (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hC (ht₀ _))]
  exact min_le_left _ _

theorem tie_clip_transfer (hY : Measurable Y)
    (h₁ : L.map Prod.fst = P.map Y) (h₂ : L.map Prod.snd = Q)
    (hδ : L.real {z | z.1 ≠ z.2} ≤ δ)
    (ht : Measurable τ) (ht₀ : ∀ x, 0 ≤ τ x) (hti : Integrable τ Q)
    (hU : (∫ x, τ x ∂Q) ≤ U) (hC : 0 ≤ C) :
    Integrable (fun ω => min C (τ (Y ω))) P ∧
      (∫ ω, min C (τ (Y ω)) ∂P) ≤ U + C*δ := by
  have : IsProbabilityMeasure L := by
    rw [← Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable, h₂]
    infer_instance
  let f := fun x => min C (τ x)
  have hf : Measurable f := measurable_const.min ht
  let F := {z : α × α | τ z.2 < f z.1}
  have hF : MeasurableSet F := measurableSet_lt (ht.comp measurable_snd) (hf.comp measurable_fst)
  have hp : L.real F ≤ δ := by
    refine (measureReal_mono ?_).trans hδ
    intro z hz he
    change τ z.2 < min C (τ z.1) at hz
    rw [he] at hz
    exact (min_le_right _ _).not_gt hz
  have hi₂ : Integrable (fun z : α × α => τ z.2) L :=
    (show Integrable τ (L.map Prod.snd) by rwa [h₂]).comp_measurable measurable_snd
  have hiF : Integrable (F.indicator (fun _ => C)) L := (integrable_const C).indicator hF
  refine ⟨tie_clip_integrable hY ht ht₀ hC,?_⟩
  change (∫ ω, f (Y ω) ∂P) ≤ _
  rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable, ← h₁,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  refine (integral_mono (tie_clip_integrable measurable_fst ht ht₀ hC) (hi₂.add hiF) ?_).trans ?_
  · intro z
    change f z.1 ≤ τ z.2 + F.indicator (fun _ => C) z
    by_cases hz : z ∈ F
    · rw [indicator_of_mem hz]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (ht₀ _))
    · rw [indicator_of_notMem hz,add_zero]
      exact le_of_not_gt hz
  · simp only [Pi.add_apply]
    rw [integral_add hi₂ hiF, integral_indicator_const C hF, smul_eq_mul, mul_comm (L.real F),
      ← integral_map measurable_snd.aemeasurable ht.aestronglyMeasurable, h₂]
    exact add_le_add hU (mul_le_mul_of_nonneg_left hp hC)

end OracleCount.GridCone
