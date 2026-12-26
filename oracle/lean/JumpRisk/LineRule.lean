module

public import JumpRisk.LineStatements

/-! # One rule for densities of bounded variation on the line: the statements

Written proofs: `oracle/notes/bounded-variation.md`.

* `LineOnePilot`: one estimate has risk o(n^{-2/3}) for every density of bounded variation on ℝ.
* `LineOneRule`: one histogram rule has the oracle's limit for all of them.
* `HalfOneRule`: the same on [0,∞), with bins in [0,∞). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open LineRisk HalfRisk

/-- An estimate computed from the sample, jointly measurable, integrable and in L². -/
structure LinePilot {n : ℕ} (q : (Fin n → ℝ) → ℝ → ℝ) : Prop where
  meas : Measurable fun p : (Fin n → ℝ) × ℝ => q p.1 p.2
  int : ∀ X, Integrable (q X)
  memLp : ∀ X, MemLp (q X) 2 volume

/-- **One estimate for all densities of bounded variation on the line.** -/
def LineOnePilot : Prop := ∃ q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ, (∀ n, LinePilot (q n)) ∧
  ∀ f : ℝ → ℝ, LineBV f → LinePilotRisk f q

/-- **One histogram rule for all densities of bounded variation on the line.** -/
def LineOneRule : Prop := ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins, (∀ n X, LineFit X (B n X)) ∧
  ∀ f : ℝ → ℝ, LineBV f →
    (∀ᶠ n in atTop, Integrable (fun X => lineLoss f X (B n X)) (sampleLaw n (tailLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, lineLoss f X (B n X) ∂sampleLaw n (tailLaw f))
      atTop (𝓝 (lineLimit f))

/-- **One histogram rule for all densities of bounded variation on the half-line.** -/
def HalfOneRule : Prop := ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
  (∀ n X, (∀ i, 0 ≤ X i) → HalfFit X (B n X)) ∧
  ∀ f : ℝ → ℝ, HalfBV f →
    (∀ᶠ n in atTop, Integrable (fun X => halfLoss f X (B n X)) (sampleLaw n (halfLaw f))) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, halfLoss f X (B n X) ∂sampleLaw n (halfLaw f))
      atTop (𝓝 (halfLimit f))

end OracleCount.JumpRisk
