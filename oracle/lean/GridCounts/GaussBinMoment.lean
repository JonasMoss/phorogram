module
public import GridCounts.GaussBins
public import GridCounts.GaussMean
import Mathlib.Tactic

/-! # Moments of the normalized bin count

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). At any given
mesh all moments are finite and decrease with the price. The change of
slope preserves each moment at the adjusted price.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {Λ s σ ε B M : ℝ} {P Q : Measure (Fin (k+1) → ℝ)}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def binMoment (P : Measure (Fin (k+1) → ℝ)) (Λ s p : ℝ) (j : ℕ) :=
  ∫ z, gaussBins Λ s p z ^ j ∂P

theorem binMoment_antitone (hk : 0 < k) (hΛ : 0 < Λ) (s : ℝ) (j : ℕ) :
    Antitone (fun p => binMoment P Λ s p j) := by
  intro p q hp
  exact integral_mono (gaussBins_integrable hk hΛ s q P j) (gaussBins_integrable hk hΛ s p P j)
    fun z => pow_le_pow_left₀ (gaussBins_nonneg hΛ s q z) (gaussBins_antitone hk hΛ s z hp) j

omit [IsProbabilityMeasure P] in
theorem binMoment_scale (hk : 0 < k) (hΛ : 0 < Λ) (hs : s ≠ 0) (hσ : σ ≠ 0)
    (p : ℝ) (j : ℕ) :
    binMoment (P.map (fun z => |σ/s| • z)) Λ σ ((σ/s)^2 * p) j = binMoment P Λ s p j := by
  have hm : Measurable (fun z : Fin (k+1) → ℝ => |σ/s| • z) := by fun_prop
  unfold binMoment
  rw [integral_map hm.aemeasurable
    ((measurable_gaussBins hk hΛ σ _).pow_const j).aestronglyMeasurable]
  simp only [gaussBins_scale hs hσ]

theorem binMoment_tv (hk : 0 < k) (hΛ : 0 < Λ) (s p : ℝ)
    (htv : ∀ E, MeasurableSet E → |P.real E - Q.real E| ≤ ε)
    (bp : binMoment P Λ s p 2 ≤ B) (bq : binMoment Q Λ s p 2 ≤ B) (hM : 0 < M) :
    |binMoment P Λ s p 1 - binMoment Q Λ s p 1| ≤ M*ε + B/M := by
  simp only [binMoment,pow_one]
  exact gauss_mean htv (measurable_gaussBins hk hΛ s p) (gaussBins_nonneg hΛ s p)
    (gaussBins_integrable hk hΛ s p P 2) (gaussBins_integrable hk hΛ s p Q 2) bp bq hM

end OracleCount.GridCone
