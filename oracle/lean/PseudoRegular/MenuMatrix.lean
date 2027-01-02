module

public import PseudoRegular.MenuJoint
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

def gridMat (m w q : ℕ) (a b : Fin m) : ℝ :=
  ∑ i ∈ Finset.range q, (if a.val ∈ Finset.Ico (i*w) ((i+1)*w) ∧
    b.val ∈ Finset.Ico (i*w) ((i+1)*w) then (w:ℝ)⁻¹ else 0)

end OracleCount.PseudoRegular
