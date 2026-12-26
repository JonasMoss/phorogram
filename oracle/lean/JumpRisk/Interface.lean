module

public import FrequencyRule.Rule

/-! # The oracle risk of densities of bounded variation on [0,1]

The statements. Jumps and singular parts do not enter the limit. Written proofs:
`oracle/notes/bounded-variation.md`.

* `OracleLimit`: the oracle's loss has the limit of the H¹ theorem for every density of bounded
  variation. `deriv f` is the derivative almost everywhere.
* `OnePilot`: one estimate, computed from the sample, has risk o(n^{-2/3}) for all of them.
* `OneRule`: one histogram rule has the oracle's limit for all of them. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot FrequencyRule

/-- A density of bounded variation on [0,1]. The values outside of [0,1] do not matter. -/
structure BVDensity (f : ℝ → ℝ) : Prop where
  bv : BoundedVariationOn f (Icc 0 1)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1

/-- **The oracle's loss.** -/
def OracleLimit : Prop := ∀ f : ℝ → ℝ, BVDensity f →
  Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, oracleLoss f X ∂sampleLaw f n) atTop
    (𝓝 (limitRisk f))

/-- **One estimate for all densities of bounded variation.** -/
def OnePilot : Prop := ∃ q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ, ∀ f : ℝ → ℝ, BVDensity f → PilotRisk f q

/-- **One histogram rule for all densities of bounded variation.** -/
def OneRule : Prop := ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n, CountableRule (B n)) ∧
  (∀ n X, FreePartition (B n X)) ∧ ∀ f : ℝ → ℝ, BVDensity f →
    (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
      (𝓝 (limitRisk f))

end OracleCount.JumpRisk
