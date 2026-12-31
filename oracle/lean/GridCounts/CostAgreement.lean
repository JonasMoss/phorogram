module
public import GridCounts.CostData
import Mathlib.Tactic

/-! # The path and score drawn in the cost comparison

For oracle/notes/ratio-one-general.md, §5, step 1. Retaining the entire
sample when attaching a path gives exactly the joint path and slope
law in (4.1) when the score is computed from that sample.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem stepData_pair {l r : ℝ} (f : ℝ → ℝ) [IsProbabilityMeasure (densLaw f)] (n : ℕ)
    (J : Measure (LocalPoints × WindowPath l r)) [IsProbabilityMeasure J]
    {S : (Fin n → ℝ) → ℝ} (hs : Measurable S) :
    (stepData f n J).map (fun z => (z.2,S z.1)) =
      (J.condKernel ∥ₖ (Kernel.id : Kernel ℝ ℝ)) ∘ₘ
        ((iidLaw (densLaw f) n).map (fun X => (localRecord (Ico l r) (draw n X),S X))) := by
  have hm : Measurable (fun X => localRecord (Ico l r) (draw n X)) :=
    (measurable_localRecord measurableSet_Ico).comp (measurable_draw n)
  have h : Measurable (fun z : (Fin n → ℝ) × WindowPath l r => (z.2,S z.1)) :=
    measurable_snd.prodMk (hs.comp measurable_fst)
  let K := J.condKernel ∥ₖ (Kernel.id : Kernel ℝ ℝ)
  ext E he
  rw [stepData,Measure.map_apply h he,Measure.compProd_apply (he.preimage h),
    Measure.bind_apply he K.aemeasurable,lintegral_map (K.measurable_coe he) (hm.prodMk hs)]
  apply lintegral_congr
  intro X
  unfold K
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,
    Measure.map_apply measurable_prodMk_right he]
  rfl

end OracleCount.GridCone
