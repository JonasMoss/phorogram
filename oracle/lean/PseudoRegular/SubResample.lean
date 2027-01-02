module

public import PseudoRegular.SubBridge
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

local notation "I" => unitInterval
local notation "Path" => C(I, ℝ)
variable {ι : Type*} [Fintype ι]

/-- Resample the child bridges independently of the outer paths. Any event
using those paths only through their endpoint data has unchanged probability. -/
theorem subBridge_resample (κ : Type*) [Fintype κ] (h : IsBrownianReal W P)
    (l r : ι → I) {d : ℝ} (hd : 0 < d) (hr : ∀ i, (r i).val = (l i).val + d)
    (hs : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    {B : Set ((κ → (ℝ × ℝ) × (ι → ℝ × ℝ)) × (κ → ι → Path))} (hb : MeasurableSet B) :
    ((Measure.pi fun _ : κ => P.map (windowMk h 0 1)).prod
      (Measure.pi fun _ : κ =>
        Measure.pi fun _ : ι => (P.map (windowMk h 0 1)).map unitBridge)).real
          {p | ((fun j => endpointData l r (p.1 j)),p.2) ∈ B} =
      (Measure.pi fun _ : κ => P.map (windowMk h 0 1)).real
        {x | ((fun j => endpointData l r (x j)),fun j i => subBridge (l i) d (x j)) ∈ B} := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  let μ := P.map (windowMk h 0 1)
  let Q := Measure.pi fun _ : κ => Measure.pi fun _ : ι => μ.map unitBridge
  let Y := fun x : κ → Path => fun j => endpointData l r (x j)
  let Z := fun x : κ → Path => fun j i => subBridge (l i) d (x j)
  have hm : Measurable Y :=
    Measurable.of_eval fun j => (endpointData_meas _ _).comp (measurable_pi_apply j)
  have hn : Measurable Z := Measurable.of_eval fun j => Measurable.of_eval fun i =>
    (subBridge_meas _ _).comp (measurable_pi_apply j)
  have hp : MeasurePreserving Y (Measure.pi fun _ : κ => μ)
      (Measure.pi fun _ : κ => μ.map (endpointData l r)) :=
    measurePreserving_pi _ _ (fun _ => ⟨endpointData_meas _ _,rfl⟩)
  have hq := hp.prod (MeasurePreserving.id Q)
  have hc : MeasurePreserving (fun x => (Y x,Z x)) (Measure.pi fun _ : κ => μ)
      ((Measure.pi fun _ : κ => μ.map (endpointData l r)).prod Q) :=
    ⟨hm.prodMk hn,subBridge_rows κ h l r hd hr hs⟩
  exact congrArg ENNReal.toReal ((hq.measure_preimage hb.nullMeasurableSet).trans
    (hc.measure_preimage hb.nullMeasurableSet).symm)

end OracleCount.PseudoRegular
