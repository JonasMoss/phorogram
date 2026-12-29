module
public import GridCounts.PathGaussian
public import GridCounts.PathDense
import Mathlib.Tactic

/-! # The Brownian window as a continuous random path

For oracle/notes/ratio-one-general.md, §4, the Gaussian approximation.
A measurable version of the countable grid vector lifts to the whole
window. On the continuity event one common null set suffices for all times.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem path_continuous {l r T : ℝ} {f : ℝ → ℝ} (hf : H1Density f)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hw : IsBrownianReal W μ) :
    ∃ V : Ω → C(↥(Icc l r),ℝ), Measurable V ∧ ∀ᵐ ω ∂μ, ∀ x : Icc l r,
      V ω x = √T * (W (probClock f x.val).toNNReal ω - W (probClock f l).toNNReal ω) := by
  by_cases hlr : l ≤ r
  · obtain ⟨d,_,_,hd⟩ := path_dense hlr
    obtain ⟨g,hg,hg'⟩ := path_lift hd
    let u := fun i => probClock f (d i).val
    let A := fun ω i => √T * (W (u i).toNNReal ω - W (probClock f l).toNNReal ω)
    have hm : AEMeasurable A μ := path_gaussian_meas hw u _ _
    refine ⟨g ∘ hm.mk A,hg.comp hm.measurable_mk,?_⟩
    filter_upwards [hw.cont,hm.ae_eq_mk] with ω hc hω
    have ht : Continuous (fun x : Icc l r => (probClock f x.val).toNNReal) :=
      continuous_real_toNNReal.comp ((prim_cont hf.dens.cont).comp continuous_subtypeVal)
    let v : C(↥(Icc l r),ℝ) :=
      ⟨fun x => √T * (W (probClock f x.val).toNNReal ω - W (probClock f l).toNNReal ω),
        continuous_const.mul ((hc.comp ht).sub continuous_const)⟩
    intro x
    rw [Function.comp_apply,← hω,show g (A ω) = v from hg' v]
    rfl
  · exact ⟨fun _ => 0,measurable_const,Eventually.of_forall fun _ x =>
      (hlr (x.property.1.trans x.property.2)).elim⟩

end OracleCount.GridCone
