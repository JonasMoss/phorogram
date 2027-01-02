module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Comparing exact expected optimism to hindsight for an arbitrary family of fits. -/
open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The samplewise test minus training contrast. Common random score
offsets can be removed before applying this theorem. -/
def gap (D S : Ω → ι → ℝ) (i : ι) (ω : Ω) := D ω i - S ω i

def corrected (μ : Measure Ω) (D S : Ω → ι → ℝ) (ω : Ω) (i : ι) :=
  S ω i + ∫ y, gap D S i y ∂μ

/-- No independence or distributional assumption. The envelope is simultaneous
over candidate counts, and may refer to any deterministic calibration c. -/
theorem exact_regret {D S : Ω → ι → ℝ} {c : ι → ℝ} {U : Ω → ℝ}
    (hi : ∀ i, Integrable (gap D S i) μ) (hu : Integrable U μ)
    (henv : ∀ᵐ ω ∂μ, ∀ i, |gap D S i ω - c i| ≤ U ω)
    (a o : Ω → ι)
    (ha : ∀ᵐ ω ∂μ, ∀ i, corrected μ D S ω (a ω) ≤ corrected μ D S ω i)
    (ho : ∀ᵐ ω ∂μ, ∀ i, D ω (o ω) ≤ D ω i)
    (ia : Integrable (fun ω => D ω (a ω)) μ)
    (io : Integrable (fun ω => D ω (o ω)) μ) :
    (∫ ω, D ω (a ω) ∂μ) - (∫ ω, D ω (o ω) ∂μ) ∈
      Set.Icc 0 (4 * ∫ ω, U ω ∂μ) := by
  have hb (i : ι) : |(∫ ω, gap D S i ω ∂μ) - c i| ≤ ∫ ω, U ω ∂μ := by
    have h := (hi i).sub (integrable_const (c i))
    have h' := integral_mono_ae h.abs hu (henv.mono fun _ h => h i)
    apply le_trans _ h'
    simp only [Pi.sub_apply]
    have hn := abs_integral_le_integral_abs (μ := μ) (f := fun ω => gap D S i ω - c i)
    rwa [integral_sub (hi i) (integrable_const _),integral_const,probReal_univ,one_smul] at hn
  refine ⟨sub_nonneg.mpr (integral_mono_ae io ia (ho.mono fun ω h => h (a ω))),?_⟩
  have h : ∀ᵐ ω ∂μ, D ω (a ω) - D ω (o ω) ≤ 2 * U ω + 2 * (∫ y, U y ∂μ) := by
    filter_upwards [henv,ha] with ω he hs
    have he₁ := (abs_le.mp (he (a ω))).2
    have he₂ := (abs_le.mp (he (o ω))).1
    have hh := hs (o ω)
    unfold gap at he₁ he₂
    unfold corrected at hh
    linarith only [he₁,he₂,hh,(abs_le.mp (hb (a ω))).1,(abs_le.mp (hb (o ω))).2]
  have hm := integral_mono_ae (ia.sub io) ((hu.const_mul 2).add (integrable_const _)) h
  simp only [Pi.sub_apply,Pi.add_apply] at hm
  rw [integral_sub ia io,integral_add (hu.const_mul 2) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hm
  linarith

end OracleCount.HistogramAIC
