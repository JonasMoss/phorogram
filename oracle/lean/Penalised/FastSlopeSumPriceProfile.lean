module
public import Penalised.FastSlopeSumOptimal
import Mathlib.Tactic

/-! Risk differences at deterministic prices. See oracle/notes/critical-optimum.md, How the constants arise. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumPriceProfile
open Real Set Filter Topology MarkedPieces AttainedFamily AttainedPrice AttainedInfimum CurveAudit
open scoped Classical

variable {f : ℝ → ℝ} {D S : Bins} {l U α γ v : ℝ}
    {N : ℕ → ℕ} {A W V Z : ℕ → ℝ}
    {E : (i : ℕ) → ℝ → (Fin (N i) → ℝ) → Bins}
variable (r : Family N V W A f α E) (hf : H1Density f) (P : Conditions f D S l U)
    (hs : S.Nonempty) (hg : 0 ≤ γ)
include r hf P hs hg

theorem test (hz : ∀ᶠ i in atTop, 0 ≤ Z i)
    (hp : Tendsto (fun i => Z i/V i) atTop (𝓝 1))
    (ho : Tendsto (LocateProbe.offset Z V) atTop atTop) (hv : |v| ≤ 1) :
    SlopeSumTest.Test f S α γ W V E Z v := by
  have mark := SlopeSumOptimal.counts r.reg hf P hs r.power hg hp ho hv
  have rare := SlopeSumRunCore.reduce r.reg hf P hs r.power hg hp ho hv mark
  have hi := SlopeSumLongMean.inputs r.reg hf P hs r.power hg hp ho hv rare
  have small := SlopeSumResponse.small r.reg hf P hs r.power hg hp ho hv hi
  have summed := SlopeSumGain.summed r.reg hf P hs r.power hg hp hv small
  exact SlopeSumReduction.test r hf P hs hg hz hp hv summed
    (fun _ => SlopeSumFlats.tail r hf P hg hz hp)

/-- The two-sided long-loss estimate holds throughout the first-order
optimal region, including unbounded offsets. -/
theorem responses : Responses γ f S W V E := by
  intro z hz hp ho
  change Tendsto (AttainedLower.err γ f S W V E z) atTop (𝓝 0)
  have hn := prices_nn r.reg.level (star γ f S)
  obtain ⟨hr,hx⟩ := AttainedPrice.shift r.reg.level (PressurePrice.at_star γ f S V)
  have hdir (σ : ℝ) (hσ : |σ| = 1) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, -ε < σ * AttainedLower.err γ f S W V E z i := by
    refine SlopeSumTest.directed hf P hs r.power hg ⟨r.reg.level,hp⟩ hσ he ?_ ?_
    · intro a ha
      apply test r hf P hs hg hz hp ho
      rw [abs_mul,hσ,one_mul,abs_of_pos ha.1]
      exact ha.2
    intro a ha
    apply test r hf P hs hg hn hr hx
    rw [abs_neg,abs_mul,hσ,one_mul,abs_of_pos ha.1]
    exact ha.2
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    simpa only [one_mul,neg_neg] using hdir 1 (by simp) _ (neg_pos.mpr ha)
  intro a ha
  simpa only [neg_one_mul,neg_lt_neg_iff] using hdir (-1) (by simp) a ha

theorem fixed_gap (t : ℝ) :
    let a := MarkedRisk.amplitude γ f S
    let c := LocateLong.target f γ S/3
    Tendsto (scaledGap γ f W V E (prices V t)) atTop
      (𝓝 (offsetRisk a c t - offsetRisk a c (star γ f S))) :=
  AttainedInfimum.fixed_gap r hf P hs hg (responses r hf P hs hg) t

theorem infimum_shift :
    let a := MarkedRisk.amplitude γ f S
    let c := LocateLong.target f γ S/3
    Tendsto (fun i => V i * (best γ f W E i - riskAt γ f W E i (prices V 0 i)))
      atTop (𝓝 (offsetRisk a c (star γ f S))) :=
  AttainedInfimum.infimum_shift r hf P hs hg (responses r hf P hs hg)

end OracleCount.Penalised.Extreme.Fast.SlopeSumPriceProfile
