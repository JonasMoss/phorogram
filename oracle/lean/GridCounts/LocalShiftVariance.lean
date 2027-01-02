module
public import Count.Mixture
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Fluctuations of the part of the slope from inside the windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The observations
belong to the same fixed-size sample as the pilot. A is the union of
the windows and Y is one score before division by the squared bandwidth.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {P : Measure ℝ} [IsProbabilityMeasure P] {A : Set ℝ} {Y : ℝ → ℝ}
  {n : ℕ} {b R T M D : ℝ}

def insideSlope (A : Set ℝ) (Y : ℝ → ℝ) (b : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (∑ i, A.indicator Y (X i))/((n:ℝ)*b^2)

theorem inside_score_variance (P : Measure ℝ) [IsProbabilityMeasure P]
    (ha : MeasurableSet A) (hy : Measurable Y) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ t ∈ A, |Y t| ≤ B) :
    MemLp (A.indicator Y) 2 P ∧ variance (A.indicator Y) P ≤ P.real A * B^2 := by
  have h2 : MemLp (A.indicator Y) 2 P := by
    refine MemLp.of_bound (hy.indicator ha).aestronglyMeasurable B (.of_forall fun t => ?_)
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht,Real.norm_eq_abs]
      exact h t ht
    · simpa [ht] using hb
  refine ⟨h2,(variance_le_expectation_sq h2.aestronglyMeasurable).trans ?_⟩
  refine (integral_mono h2.integrable_sq ((integrable_const (B^2)).indicator ha) ?_).trans_eq ?_
  · intro t
    by_cases ht : t ∈ A
    · simp only [indicator_of_mem ht]
      exact (sq_abs (Y t)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2)
    · simp [ht]
  · rw [integral_indicator_const _ ha,smul_eq_mul]

theorem inside_slope_variance (ht : 0 < T) (hc : T^3 = (n:ℝ)) (hb : 0 < b)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (ha : MeasurableSet A) (hm : P.real A ≤ M*R/T)
    (hy : Measurable Y) (h : ∀ t ∈ A, |Y t| ≤ D*R/(T*b)) :
    variance (insideSlope A Y b) (iidLaw P n) ≤ M*D^2*R^3 / ((n:ℝ)*b^3)^2 := by
  obtain ⟨h2,hv⟩ := inside_score_variance P ha hy (by positivity) h
  have hs := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => A.indicator Y) fun _ => h2
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (insideSlope A Y b : (Fin n → ℝ) → ℝ) =
      fun X => (∑ i, fun z : Fin n → ℝ => A.indicator Y (z i)) X * ((n:ℝ)*b^2)⁻¹ := by
    ext X
    simp [insideSlope,div_eq_mul_inv]
  rw [he,variance_mul_const,iidLaw,hs]
  have hle := hv.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (Nat.cast_nonneg n)) (sq_nonneg _)).trans_eq ?_
  rw [← hc]
  field_simp

end OracleCount.GridCone
