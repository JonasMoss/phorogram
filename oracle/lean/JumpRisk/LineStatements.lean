module

public import LineRisk.Risk
public import HalfRisk.Risk

/-! # The oracle risk of densities of bounded variation on the line and the half-line

The statements. No condition on the support, the tails or the moments. The definitions of the
oracle's loss and of the limit are those of `line_sharp_risk` and `half_sharp_risk`. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open LineRisk HalfRisk

/-- A density of bounded variation on the line. -/
structure LineBV (f : ℝ → ℝ) : Prop where
  bv : BoundedVariationOn f univ
  nonneg : ∀ x, 0 ≤ f x
  total : ∫ x, f x = 1

/-- A density of bounded variation on [0,∞). The values at negative arguments do not matter. -/
structure HalfBV (f : ℝ → ℝ) : Prop where
  bv : BoundedVariationOn f (Ici 0)
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  total : ∫ x in Ici 0, f x = 1

/-- **The oracle's loss on the line.** -/
def LineOracleLimit : Prop := ∀ f : ℝ → ℝ, LineBV f →
  Integrable (fun x => (f x * |deriv f x|)^(2/3:ℝ)) ∧
  (∀ n : ℕ, 1 ≤ n → Integrable (lineOracle f (n := n)) (sampleLaw n (tailLaw f))) ∧
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineOracle f X ∂sampleLaw n (tailLaw f)) atTop
    (𝓝 (lineLimit f))

/-- **The oracle's loss on the half-line**, with bins in [0,∞). -/
def HalfOracleLimit : Prop := ∀ f : ℝ → ℝ, HalfBV f →
  IntegrableOn (fun x => (f x * |deriv f x|)^(2/3:ℝ)) (Ici 0) ∧
  (∀ n : ℕ, 1 ≤ n → Integrable (halfOracle f (n := n)) (sampleLaw n (halfLaw f))) ∧
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfOracle f X ∂sampleLaw n (halfLaw f)) atTop
    (𝓝 (halfLimit f))

end OracleCount.JumpRisk
