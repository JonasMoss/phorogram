module
public import Penalised.FastSlopeSumScanMatch
import Mathlib.Tactic

/-! Sharp deterministic histogram price. See oracle/notes/critical-optimum.md, Which deterministic price minimises expected loss? -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumOptimal
open Real Set MeasureTheory Filter Topology ScanSampleRate MarkedPieces SlopeSumRunCore
open scoped Classical

variable {f : ℝ → ℝ} {D S : Bins} {l U α γ v : ℝ}
    {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}

/-- Both short-count estimates on the same events. No hypotheses about the
frequency of selected marks or the shape of an optimiser are needed. -/
theorem counts (reg : Regime atTop N V W A) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1) :
    InteriorTests f S α γ U N A W V Z v := by
  obtain ⟨d,M,a₀,hi,B₀⟩ := SlopeSumScanWindow.limits hf P hs
  refine ((eventually_ge_atTop (0:ℝ)).mono ?_).frequently
  intro K hk
  obtain ⟨I,T,hT,c,hc,δ,hδ,R,hR,M₀,hM,J,hJ,H,O⟩ :=
    SlopeSumRunKeep.prepare reg hf P hs ha hg hk
  have win := SlopeSumScanSite.uniform reg hf P ha hg hk hc hR hT hp ho H O B₀ hs
  exact ⟨I,T,hT,c,hc,δ,hδ,R,M₀,J,H,
    SlopeSumScanPoolUpper.upper reg hf P hs ha hg hk hR hδ hp ho hv H B₀ win,
    SlopeSumScanMatch.matching reg hf P ha hg hk hc hR hT hp ho H O B₀ hs hδ hv win⟩

open AttainedFamily AttainedPrice AttainedInfimum

/-- Optimality among deterministic nonnegative prices, for the actual
observable family of one-unit fits. -/
theorem optimal {F : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
    (r : Family N V W A f α F) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ) (hz : ∀ᶠ i in atTop, 0 ≤ Z i) :
    Tendsto (scaledGap γ f W V F Z) atTop (𝓝 0) ↔
      Tendsto (LocatePrice.correction Z V) atTop (𝓝 (star γ f S)) := by
  refine SlopeSumRunCore.optimal r hf P hs hg ?_ ?_ hz
  · intro y _ hp ho a ha
    exact counts r.reg hf P hs r.power hg hp ho (by rw [abs_of_pos ha.1];exact ha.2)
  intro y _ hc a ha
  obtain ⟨hp,ho⟩ := AttainedPrice.shift r.reg.level hc
  exact counts r.reg hf P hs r.power hg hp ho (by rw [abs_neg,abs_of_pos ha.1];exact ha.2)

end OracleCount.Penalised.Extreme.Fast.SlopeSumOptimal
