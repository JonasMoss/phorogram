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

/-- The deterministic price in the original sample size and width, for arbitrary
observable one-unit fits in doubled score. The left side measures regret against
the infimum at the same sample size, in units of h²/L. -/
theorem sharp {w : ℕ → ℝ} {E : (n : ℕ) → ℝ → (Fin n → ℝ) → Bins}
    (hf : H1Density f) (P : Conditions f D S l U) (hs : S.Nonempty)
    (ha : 0 ≤ α) (hg : 0 ≤ γ)
    (hL : Tendsto (gap w) atTop atTop) (hw : ∀ᶠ n in atTop, 0 < w n)
    (hd : Tendsto (fun n : ℕ => (n:ℝ)*w n/(log (n:ℝ))^3) atTop atTop)
    (hfit : ∀ᶠ n in atTop, ∀ p, 0 ≤ p →
      EventMeas.Observable (E n p) (ScanPooled.data f n) ∧
      ∀ᵐ X ∂ScanPooled.data f n, NearMax (w n) 1 (criterion α p X) (E n p X))
    (hz : ∀ᶠ n in atTop, 0 ≤ Z n) :
    let L := gap w
    let R := riskAt (N := id) γ f (fun n => (countScale L n)⁻¹) E
    let A := MarkedRisk.amplitude γ f S
    let b := LocateLong.target f γ S / 3
    Tendsto (fun n => L n*(R n (Z n) - sInf (R n '' Ici 0))) atTop (𝓝 0) ↔
      Tendsto (fun n => Z n - (L n + 11/3*log (L n))) atTop (𝓝 (2*log (A/(2*b)))) := by
  have hr := ScanSampleRate.Regime.of_gap (v := w) (n := id) tendsto_id hL hw hd
  have hfamily : Family id (gap w) (fun n => (countScale (gap w) n)⁻¹) w f α E :=
    ⟨hr,ha,hfit⟩
  have H := optimal hfamily hf P hs hg hz
  unfold scaledGap best LocatePrice.correction EndpointPrice.price at H
  simpa only [add_zero,AttainedPrice.star,CurveAudit.offsetStar] using H

/-- In particular such a family exists, and the stated price attains the
infimum to the prescribed order. -/
theorem attainable (reg : Regime atTop N V W A) (hf : H1Density f)
    (P : Conditions f D S l U) (hs : S.Nonempty) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∃ E, Family N V W A f α E ∧
      Tendsto (scaledGap γ f W V E (atStar γ f S V)) atTop (𝓝 0) := by
  obtain ⟨E,hE⟩ := exists_family reg ha f
  refine ⟨E,hE,(optimal hE hf P hs hg (prices_nn reg.level (star γ f S))).mpr ?_⟩
  unfold LocatePrice.correction prices EndpointPrice.price
  simp only [add_zero,add_sub_cancel_left]
  exact tendsto_const_nhds

end OracleCount.Penalised.Extreme.Fast.SlopeSumOptimal
