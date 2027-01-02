module

public import CountClt.Efron
public import RegularSecond.Variance.Replacement

/-! # One-sided Efron–Stein for the sample law -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Influence
open OracleCount.CLT

variable {n : ℕ} {f : ℝ → ℝ}

theorem variance_le (hf : WeakDensity f) {T : (Fin n → ℝ) → ℝ} (hT : MemLp T 2 (sampleLaw f n))
    {B : (Fin n → ℝ) → ℝ} (hb : Integrable B (sampleLaw f n))
    (hc : ∀ X, ∑ i, ∫ Y, cost T i X Y ∂sampleLaw f n ≤ B X) :
    Var[T; sampleLaw f n] ≤ ∫ X, B X ∂sampleLaw f n := by
  let μ := fun _ : Fin n => volume.withDensity fun x => ENNReal.ofReal (f x)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ => hf.isProbability
  have : IsProbabilityMeasure (Measure.pi μ) := hf.isProbability_sample n
  let P := (Measure.pi μ).prod (Measure.pi μ)
  let U := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) => T p.1
  have hu : MemLp U 2 P := hT.comp_measurePreserving measurePreserving_fst
  let w (i : Fin n) (p : (Fin n → ℝ) × (Fin n → ℝ)) := max (U (swapOn {i} p) - U p) 0 ^ 2
  have hw (i) : Integrable (w i) P := by
    have hv : MemLp (U ∘ swapOn {i}) 2 P := hu.comp_measurePreserving (@swapOn_preserving _ _ _ _ _ μ hμ _)
    have hd := (hv.sub hu).integrable_sq
    refine hd.mono' ((hv.aestronglyMeasurable.sub hu.aestronglyMeasurable).sup
      aestronglyMeasurable_const |>.pow 2) (ae_of_all _ fun p => ?_)
    simp only [w,Real.norm_eq_abs,Pi.sub_apply,Function.comp_apply]
    rw [abs_of_nonneg (sq_nonneg _)]
    by_cases h : U (swapOn {i} p) - U p ≤ 0
    · rw [max_eq_right h]; simp [sq_nonneg]
    · rw [max_eq_left (le_of_not_ge h)]
  have he (i : Fin n) :
      1/2 * (∫ p, (T p.1 - T (Function.update p.1 i (p.2 i)))^2 ∂P) =
      ∫ X, ∫ Y, cost T i X Y ∂sampleLaw f n ∂sampleLaw f n := by
    have hs := @swapOn_preserving _ _ _ _ _ μ hμ {i}
    have hws : Integrable (fun p => w i (swapOn {i} p)) P := hs.integrable_comp_of_integrable (hw i)
    have hr : ∫ p, w i (swapOn {i} p) ∂P = ∫ p, w i p ∂P := by
      exact (integral_map hs.aemeasurable
        (by rw [hs.map_eq]; exact (hw i).aestronglyMeasurable)).symm.trans (by rw [hs.map_eq])
    have heq : (∫ p, (T p.1 - T (Function.update p.1 i (p.2 i)))^2 ∂P) =
        (∫ p, w i p ∂P) + ∫ p, w i (swapOn {i} p) ∂P := by
      rw [← integral_add (hw i) hws]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have e : swapOn {i} (swapOn {i} p) = p := by
        rw [swapOn_comp (u := ∅) (by simp)]
        simp [swapOn]
      simp only [w,e]
      simp only [U,swapOn_singleton]
      rcases le_total (T p.1) (T (Function.update p.1 i (p.2 i))) with h|h
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    rw [heq,hr,← two_mul,← mul_assoc,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]
    rw [integral_prod _ (hw i)]
    simp only [w,U,swapOn_singleton,cost]
    rfl
  have hi (i : Fin n) : Integrable
      (fun X => ∫ Y, cost T i X Y ∂sampleLaw f n) (sampleLaw f n) := by
    simpa only [w,U,swapOn_singleton,cost,μ,sampleLaw] using (hw i).integral_prod_left
  refine (@efron_stein _ _ _ _ _ μ hμ _ hT).trans ?_
  rw [Finset.sum_congr rfl (fun i _ => he i),
    ← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hb hc

end OracleCount.RegularSecond.Influence
