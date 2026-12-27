module
public import Penalised.FastWienerTheorem
import Mathlib.Tactic

/-! The histogram criterion with all Brownian inputs proved. See oracle/notes/response-profile.md, Pressure comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerCriterion
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureTuple PressureScale PressureScore PressureGrid PressureRepair PressurePrice ScanSampleRate MarkedPieces AttainedPrice AttainedFamily AttainedInfimum
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {f : ℝ → ℝ} {b U α γ : ℝ} {D S : Bins}
  {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}

/-- The two signs of the empirical comparison suffice for sharp optimality. -/
theorem optimal (r : Family N L h W f α E) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/L i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y L) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, Repair (F WienerPool.pool) f S α γ N W h L y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y L) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, Repair (F WienerPool.pool) f S α γ N W h L y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Tendsto (scaledGap γ f h L E z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  obtain ⟨_,G,hm,he⟩ := WienerTheorem.realized
  exact FlankCriterion.optimal r hf P hs hg G he hm hpos hneg hz

end OracleCount.Penalised.Extreme.Fast.WienerCriterion
