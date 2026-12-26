module
public import RegularSecond.Split.Packet

/-! # The localized perturbation favoring half-integer inverse widths -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineFormula LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

structure Lens (N : ℕ) (D ε η κ : ℝ) (P : Curve) : Prop where
  top : ∀ h, Win N h → P h 0 ≤ 2*D*LineValues.scale N
  near : ∀ h, Win N h → band N η h → P h 0 ≤ (D+ε)*LineValues.scale N
  high : ∀ h, Win N h → band N η h → phase (1/2) 0 h →
    (D-ε)*LineValues.scale N ≤ P h 0
  miss : ∀ h, Win N h → band N η h → ¬ phase (1/2) κ h → P h 0 = 0

def LensLemma := ∀ ρ τ D ε κ : ℝ, 0 < ρ → ρ ≤ 1/8 → 0 < τ → 0 < D → 0 < ε → 0 < κ →
  ∃ η > (0:ℝ), η ≤ κ ∧ ∀ᶠ N : ℕ in atTop, ∃ r r' : ℝ → ℝ,
    Piece 1 ρ τ r r' ∧ Lens N D ε η κ (proj r)

end OracleCount.RegularSecond.Split
