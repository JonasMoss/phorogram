module
public import GridCounts.GaussBinMoment
import Mathlib.Tactic

/-! # Three price comparisons from two second moments

For oracle/notes/ratio-one-general.md §5, Step 2, (5.3). It suffices
to control the most negative price on each side. Both the truncation
threshold and the total variation tolerance are explicit.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {Λ s σ ε B M p : ℝ} {P Q : Measure (Fin (k+1) → ℝ)}

/-- The three conclusions of (5.3) with an explicit additive tolerance. -/
def MeanBracket (P Q : Measure (Fin (k+1) → ℝ)) (Λ s σ p η : ℝ) : Prop :=
  |binMoment P Λ s 0 1 - binMoment Q Λ σ 0 1| ≤ η ∧
  binMoment P Λ s (-p) 1 ≤ binMoment Q Λ σ (-2*p) 1 + η ∧
  binMoment Q Λ σ (2*p) 1 ≤ binMoment P Λ s p 1 + η

theorem mean_bracket [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hk : 0 < k) (hΛ : 0 < Λ) (hp : 0 ≤ p) (hσ : σ ≠ 0)
    (hs : |s/σ-1| ≤ 1/4)
    (htv : ∀ E, MeasurableSet E →
      |P.real ((fun z => |σ/s| • z) ⁻¹' E) - Q.real E| ≤ ε)
    (bp : binMoment P Λ s (-p) 2 ≤ B) (bq : binMoment Q Λ σ (-2*p) 2 ≤ B)
    (hM : 0 < M) : MeanBracket P Q Λ s σ p (M*ε+B/M) := by
  let S := fun z : Fin (k+1) → ℝ => |σ/s| • z
  have hm : Measurable S := by unfold S; fun_prop
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ht (E) (he : MeasurableSet E) : |(P.map S).real E - Q.real E| ≤ ε := by
    rw [map_measureReal_apply hm he]
    exact htv E he
  obtain ⟨hs',hc⟩ := slope_ratio_lt_two hs
  let c := (σ/s)^2
  have hc₀ : 0 ≤ c := sq_nonneg _
  have hh : c*p ≤ 2*p := mul_le_mul_of_nonneg_right hc.le hp
  have hlow : -2*p ≤ c*(-p) := by linarith only [hh]
  have hcmp (q : ℝ) (hq : -p ≤ q) :
      |binMoment P Λ s q 1 - binMoment Q Λ σ (c*q) 1| ≤ M*ε+B/M := by
    have hp' : binMoment (P.map S) Λ σ (c*q) 2 ≤ B := by
      rw [binMoment_scale hk hΛ hs' hσ]
      exact (binMoment_antitone hk hΛ s 2 hq).trans bp
    have hq' := (binMoment_antitone hk hΛ σ 2
      (hlow.trans (mul_le_mul_of_nonneg_left hq hc₀))).trans bq
    have h := binMoment_tv hk hΛ σ (c*q) ht hp' hq' hM
    rwa [binMoment_scale hk hΛ hs' hσ] at h
  refine ⟨by simpa only [mul_zero] using hcmp 0 (neg_nonpos.mpr hp),?_,?_⟩
  · have hn := (abs_le.mp (hcmp (-p) le_rfl)).2
    have hm' := binMoment_antitone (P := Q) hk hΛ σ 1 hlow
    linarith only [hn,hm']
  · have hn := (abs_le.mp (hcmp p (by linarith))).1
    have hm' := binMoment_antitone (P := Q) hk hΛ σ 1 hh
    linarith only [hn,hm']

end OracleCount.GridCone
