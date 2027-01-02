module

public import PseudoRegular.RunWidths
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

def LocalGood (θ : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ {n N J T k K : ℕ} {X : Fin n → ℝ} {ε η W ρ d ω₁ ω₂ ω₃ ω R : ℝ},
    0 < n → J < N → 5 ≤ T → 0 < k → 0 < ε → ε ≤ 1/3 → η ≤ 1 →
    Widths T k K ε η W ρ d →
    0 ≤ ω₁ → 0 ≤ ω₂ → 0 ≤ ω₃ →
    BlockBounds f X N T k J ω R →
    OscOn f X ((J:ℝ)/N) (((J:ℝ)+1)/N) (1/((N:ℝ)*T)) (2*ρ) ω₁ →
    OscOn f X ((J:ℝ)/N) (((J:ℝ)+1)/N) (1/((N:ℝ)*T)) (2*d) ω₂ →
    OscOn f X ((J:ℝ)/N) (((J:ℝ)+1)/N) (1/((N:ℝ)*T)) (1/k) ω₃ →
    BlockGood θ f g X N T (k*K.factorial) J ε η
      (oscCost ε W ρ d ω₁ ω₂ ω₃ * T) R

end OracleCount.PseudoRegular
