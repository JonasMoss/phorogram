module
public import Penalised.FastExtreme
import Mathlib.Tactic

/-! Product likelihoods for disjoint candidate intervals. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {I J : Set ℝ} {n : ℕ} {t u : ℝ}

def likelihood (Q : Measure ℝ) (I : Set ℝ) (t : ℝ) (X : Fin n → ℝ) :=
  ∏ i, (1 + t*(I.indicator (1 : ℝ → ℝ) (X i) - Q.real I))

theorem likelihood_integrable (hI : MeasurableSet I) (n : ℕ) (t : ℝ) :
    Integrable (likelihood Q I t) (law Q n) := by
  apply Integrable.fintype_prod (μ := fun _ : Fin n => Q)
    (f := fun _ x => 1 + t*(I.indicator (1 : ℝ → ℝ) x - Q.real I))
  intro i
  exact (integrable_const _).add ((((integrable_const 1).indicator hI).sub
    (integrable_const _)).const_mul _)

theorem likelihood_mean (hI : MeasurableSet I) (n : ℕ) (t : ℝ) :
    (∫ X, likelihood Q I t X ∂law Q n) = 1 := by
  unfold likelihood law
  rw [integral_fintype_prod_eq_pow (fun x => 1 + t*(I.indicator (1 : ℝ → ℝ) x - Q.real I))]
  have hi : Integrable (I.indicator (1 : ℝ → ℝ)) Q := (integrable_const _).indicator hI
  have he : Integrable (fun x => t*(I.indicator (1 : ℝ → ℝ) x - Q.real I)) Q :=
    (hi.sub (integrable_const _)).const_mul _
  rw [integral_add (integrable_const _) he,
    integral_const_mul,integral_sub hi (integrable_const _),integral_indicator_one hI]
  simp

theorem likelihood_nonneg (ht : t ∈ Icc (0:ℝ) 1) (X : Fin n → ℝ) :
    0 ≤ likelihood Q I t X := by
  apply Finset.prod_nonneg
  intro i _
  have h : 0 ≤ I.indicator (1 : ℝ → ℝ) (X i) := by
    by_cases hi : X i ∈ I <;> simp [hi]
  linarith [ht.2,mul_le_mul_of_nonneg_left (show Q.real I ≤ 1 by simp) ht.1,
    mul_nonneg ht.1 h]

omit [IsProbabilityMeasure Q] in
theorem likelihood_measurable (hI : MeasurableSet I) (n : ℕ) (t : ℝ) :
    Measurable (likelihood Q I t : (Fin n → ℝ) → ℝ) := by
  unfold likelihood
  apply Finset.measurable_prod
  intro i _
  exact measurable_const.add (measurable_const.mul
    (((measurable_const.indicator hI).comp (measurable_pi_apply i)).sub measurable_const))

end OracleCount.Penalised.Extreme.Fast
