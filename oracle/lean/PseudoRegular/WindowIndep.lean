module

public import PseudoRegular.BrownianSegments
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}


theorem indep_of_sum {ι κ A : Type*} [MeasurableSpace A] {f : ι ⊕ κ → Ω → A}
    (hf : iIndepFun f P) (hm : ∀ i, Measurable (f i)) :
    IndepFun (fun ω i => f (.inl i) ω) (fun ω j => f (.inr j) ω) P := by
  let S := range (Sum.inl : ι → ι ⊕ κ)
  let T := range (Sum.inr : κ → ι ⊕ κ)
  have hst : Disjoint S T := by
    rw [disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    cases hj
  let l := fun (x : S → A) (i : ι) => x ⟨.inl i, i,rfl⟩
  let r := fun (x : T → A) (j : κ) => x ⟨.inr j, j,rfl⟩
  exact (hf.indepFun_set S T hst hm).comp
    (show Measurable l from Measurable.of_eval fun _ => measurable_pi_apply _)
    (show Measurable r from Measurable.of_eval fun _ => measurable_pi_apply _)

theorem window_endpoint (h : IsBrownianReal W P) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    P.map (fun ω => windowMk h a d ω 1) = gaussianReal 0 d.toNNReal := by
  refine (Measure.map_congr ?_).trans ((h.toIsPreBrownianReal.shift a.toNNReal).hasLaw_eval
    d.toNNReal).map_eq
  filter_upwards [windowMk_ae h a d] with ω hw
  simpa [Real.toNNReal_add ha hd] using hw 1

end OracleCount.PseudoRegular
