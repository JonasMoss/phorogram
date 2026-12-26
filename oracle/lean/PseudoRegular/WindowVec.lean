module

public import PseudoRegular.BrownianWindow
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The paths in a finite list of windows, relative to their respective starting values. -/
def windowVec (h : IsBrownianReal W P) (a d : Fin n → ℝ) (ω : Ω) : Fin n → C(unitInterval, ℝ) :=
  fun i => windowMk h (a i) (d i) ω

theorem windowVec_meas (h : IsBrownianReal W P) (a d : Fin n → ℝ) :
    Measurable (windowVec h a d) := Measurable.of_eval fun i => windowMk_meas h (a i) (d i)

theorem windowVec_ae (h : IsBrownianReal W P) (a d : Fin n → ℝ) :
    ∀ᵐ ω ∂P, ∀ i, ∀ u : unitInterval, windowVec h a d ω i u =
      W (a i+d i*u.val).toNNReal ω - W (a i).toNNReal ω :=
  ae_all_iff.mpr fun i => windowMk_ae h (a i) (d i)

end OracleCount.PseudoRegular
