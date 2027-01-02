module

public import PseudoRegular.TrialAmplify
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular


variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional success from an independent fresh sample. The test may use
any measurable part of the exterior information. -/
theorem exterior_success {y : Ω → Y} {z : Ω → Z}
    (hy : Measurable y) (hz : Measurable z) (hi : IndepFun y z P)
    {A E : Set Ω} (ha : MeasurableSet[MeasurableSpace.comap y inferInstance] A)
    {B : Set (Y × Z)} (hb : MeasurableSet B)
    {p : ℝ} (hp : 0 ≤ p)
    (hl : ∀ᵐ ω ∂P, ω ∈ A → p ≤ (P.map z).real (Prod.mk (y ω) ⁻¹' B))
    (hs : ∀ᵐ ω ∂P, (y ω,z ω) ∈ B → ω ∈ E) :
    p * P.real A ≤ P.real (A ∩ E) := by
  obtain ⟨S,hS,rfl⟩ := ha
  let T := {u | u ∈ S ∧ p ≤ (P.map z).real (Prod.mk u ⁻¹' B)}
  have hm : Measurable (fun u => (P.map z).real (Prod.mk u ⁻¹' B)) :=
    (measurable_measure_prodMk_left hb).ennreal_toReal
  have ht : MeasurableSet T := hS.inter (measurableSet_le measurable_const hm)
  have he : (P.map y).real T = P.real (y ⁻¹' S) := by
    rw [measureReal_def,Measure.map_apply hy ht,measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hl] with ω hw
    exact ⟨fun h => h.1, fun h => ⟨h,hw h⟩⟩
  have ht' : MeasurableSet ((S ×ˢ (univ : Set Z)) ∩ B) :=
    (hS.prod MeasurableSet.univ).inter hb
  have hb' : (P.map y).real T * p ≤ ((P.map y).prod (P.map z)).real ((S ×ˢ univ) ∩ B) := by
    apply exterior_lower ht ht' hp
    intro u hu
    refine hu.2.trans (measureReal_mono ?_)
    exact fun _ hh => ⟨⟨hu.1,mem_univ _⟩,hh⟩
  rw [he,mul_comm,← hi.map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable,
    measureReal_def,measureReal_def,Measure.map_apply (hy.prodMk hz) ht'] at hb'
  refine hb'.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hs] with ω hw h
  exact ⟨h.1.1,hw h.2⟩

end OracleCount.PseudoRegular
