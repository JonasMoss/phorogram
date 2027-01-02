module
public import Penalised.FastPressureGrid
public import Penalised.FastPressureRepair
import Mathlib.Tactic

/-! A conditional criterion for optimal deterministic penalties in terms of finite Gaussian experiments and empirical comparison partitions. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureCriterion
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureTuple PressureScale PressureScore PressureGrid PressureRepair PressurePrice ScanSampleRate MarkedPieces AttainedPrice AttainedFamily AttainedInfimum
open scoped Classical

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {f : ℝ → ℝ} {b U α γ : ℝ} {D S : Bins}
  {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins} {d : ℝ → ℕ} {R : Pool}

/-- The two experiments at the endpoints use a common menu and horizon.
Both empirical comparison hypotheses use the same cost F R. -/
theorem optimal (r : Family N L h W f α E) (hf : H1Density f) (P : Conditions f D S b U)
    (hs : S.Nonempty) (hg : 0 ≤ γ) (G : ∀ p, Grid (d p))
    (he : Endpoints R (fun p => PressureGaussian.mean (PressureGrid.rate (G p))))
    (hc : ∀ ε > (0:ℝ), ∀ᶠ p in atTop, ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
      |corr (PressureGrid.rate (G p)) t| ≤ ε)
    (hpos : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (fun i => y i/L i) atTop (𝓝 1) → Tendsto (LocateProbe.offset y L) atTop atTop →
      ∀ a ∈ Ioc (0:ℝ) 1, Repair (F R) f S α γ N W h L y a)
    (hneg : ∀ y : ℕ → ℝ, (∀ᶠ i in atTop, 0 ≤ y i) →
      Tendsto (LocatePrice.correction y L) atTop (𝓝 (star γ f S)) →
      ∀ a ∈ Ioc (0:ℝ) 1, Repair (F R) f S α γ N W h L y (-a))
    (hz : ∀ᶠ i in atTop, 0 ≤ z i) :
    Tendsto (scaledGap γ f h L E z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction z L) atTop (𝓝 (star γ f S)) := by
  apply PressurePrice.optimal r hf P hs hg (of_grid G he hc) _ _ hz
  · intro y hy ht hu a ha
    exact (repair_iff r.reg hf P hs r.power hg).mpr (hpos y hy ht hu a ha)
  intro y hy ht a ha
  exact (repair_iff r.reg hf P hs r.power hg).mpr (hneg y hy ht a ha)

end OracleCount.Penalised.Extreme.Fast.PressureCriterion
