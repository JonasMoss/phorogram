module
public import GridCounts.GaussTV
public import GridCounts.GaussProduct
public import GridCounts.GaussAffinity

/-! # Comparing Gaussian product laws

For oracle/notes/ratio-one-general.md §5, Step 2, (5.2). All variances
are positive. The centered comparison may have a different variance in
each coordinate.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ}

private theorem normal_integral_one (m : Fin k → ℝ) {v : Fin k → ℝ≥0}
    (hv : ∀ i, 0 < v i) : ∫ z, normalDensity m v z = 1 := by
  simpa [measureReal_def] using
    (normalProduct_apply m hv MeasurableSet.univ).symm

theorem normalProduct_tv (m : Fin k → ℝ) {v w : Fin k → ℝ≥0}
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    {E : Set (Fin k → ℝ)} (he : MeasurableSet E) :
    |(normalProduct m v).real E - (normalProduct 0 w).real E| ≤
      √(8 * ∑ i, ((((v i : ℝ) - w i) / w i)^2 + (m i)^2 / w i)) := by
  rw [normalProduct_apply m hv he, normalProduct_apply 0 hw he]
  refine (density_tv (normalDensity_nonneg m v) (normalDensity_nonneg 0 w)
    (measurable_normalDensity m v) (measurable_normalDensity 0 w)
    (normalDensity_integrable m hv) (normalDensity_integrable 0 hw)
    (normal_integral_one m hv) (normal_integral_one 0 hw) E).trans ?_
  rw [normalProduct_affinity]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact affinity_prod_bound _ _ _ (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => by positivity) (fun i => normal_affinity_bound (m i) (hv i) (hw i))

end OracleCount.GridCone
