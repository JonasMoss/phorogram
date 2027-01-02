module
public import Penalised.FastSlopeSumOptimum
import Mathlib.Tactic

/-! Pass from pathwise comparisons to the actual expected tile optima, including discarded samples. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumMean
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate SlopeSumBounds SlopeSumDensity SlopeSumTiling SlopeSumBudget PressureValue SlopeSumPatch SlopeSumBundle SlopeSumTheorem SlopeSumFrame SlopeSumGlue SlopeSumCrude SlopeSumEnvelope SlopeSumSample SlopeSumFit OuterCode SlopeSumCode SlopeSumValue SlopeSumOptimum
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}
variable {G : Finset ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
  {X : Ω → Fin n → ℝ} {Y : Fin n → ℝ}
variable {P Q : ℝ → Bins} {z : ℝ}
variable {k : ℕ} {u : ℝ}
variable {ν : Measure (Fin n → ℝ)}

theorem remove [IsProbabilityMeasure μ] {A B Z : Ω → ℝ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hZ : Integrable Z μ)
    (he : MeasurableSet E) (hb : ∀ ω ∈ E, A ω - B ω ≤ M) (hn : ∀ ω ∈ E, 0 ≤ Z ω)
    (hs : ∀ᵐ ω ∂μ, ω ∉ E → A ω ≤ B ω + Z ω) :
    (∫ ω, A ω ∂μ) - (∫ ω, B ω ∂μ) ≤ (∫ ω, Z ω ∂μ) + μ.real E * M := by
  have hi := (integrable_const (μ := μ) M).indicator he
  have hm := integral_mono_ae (hA.sub hB) (hZ.add hi) (by
    filter_upwards [hs] with ω hω
    simp only [Pi.sub_apply,Pi.add_apply]
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      exact (hb _ hw).trans (le_add_of_nonneg_left (hn _ hw))
    rw [indicator_of_notMem hw,add_zero]
    linarith only [hω hw])
  rw [integral_sub' hA hB,integral_add' hZ hi,integral_indicator he,
    setIntegral_const,smul_eq_mul] at hm
  exact hm

theorem mean_bound [IsProbabilityMeasure μ] (hf : H1Density f)
    (hx : MeasurePreserving X μ (ScanPooled.data f n)) (he : MeasurableSet E)
    (Rv : SlopeSumOptimum.Ready n k G f α γ w h L p v) (R₀ : SlopeSumOptimum.Ready n k G f α γ w h L p 0)
    (hp : Bundle μ E X S G f α γ w h L p v) :
    SlopeSumOptimum.mean G f n α γ h L p v - SlopeSumOptimum.mean G f n α γ h L p 0 +
      totalInc poolCurve f α γ L p v S ≤
        SlopeSumBudget.budget S h L + μ.real E * (2*SlopeSumEnvelope.ceiling n k) := by
  have := hf.prob
  obtain ⟨ht,Z,hi,hz,hcomp,hm⟩ := hp
  have hA := Rv.integrable (ν := ScanPooled.data f n)
  have hB := R₀.integrable (ν := ScanPooled.data f n)
  have h := remove (hx.hasLaw.integrable_comp hA) (hx.hasLaw.integrable_comp hB) hi he
    (M := 2*SlopeSumEnvelope.ceiling n k) (by
      intro ω _
      simp only [Function.comp_apply]
      linarith only [(abs_le.mp (Rv.bound ht (X ω))).2,(abs_le.mp (R₀.bound ht (X ω))).1])
    hz (hcomp.mono fun _ hw hout => SlopeSumOptimum.exchange Rv R₀ (hw hout))
  rw [hx.hasLaw.integral_comp hA.aestronglyMeasurable,
    hx.hasLaw.integral_comp hB.aestronglyMeasurable] at h
  unfold SlopeSumOptimum.mean
  linarith only [h,hm]

end OracleCount.Penalised.Extreme.Fast.SlopeSumMean
