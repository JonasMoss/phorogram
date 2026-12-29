module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Densities and affinity for independent normal increments

For oracle/notes/ratio-one-general.md, §5, Step 2, (5.2).
The integral of the geometric mean of two product densities factors
over the cells. Positive variances are needed to identify a density
with the corresponding law, since a zero variance gives a point mass.
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ}

def normalProduct (m : Fin k → ℝ) (v : Fin k → ℝ≥0) :=
  Measure.pi (fun i => gaussianReal (m i) (v i))

instance (m : Fin k → ℝ) (v : Fin k → ℝ≥0) :
    IsProbabilityMeasure (normalProduct m v) := by
  unfold normalProduct
  infer_instance

def normalDensity (m : Fin k → ℝ) (v : Fin k → ℝ≥0) (z : Fin k → ℝ) :=
  ∏ i, gaussianPDFReal (m i) (v i) (z i)

theorem normalDensity_nonneg (m : Fin k → ℝ) (v : Fin k → ℝ≥0) (z : Fin k → ℝ) :
    0 ≤ normalDensity m v z :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

@[fun_prop]
theorem measurable_normalDensity (m : Fin k → ℝ) (v : Fin k → ℝ≥0) :
    Measurable (normalDensity m v) := by
  unfold normalDensity
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)

theorem normalDensity_integrable (m : Fin k → ℝ) {v : Fin k → ℝ≥0} (_hv : ∀ i, 0 < v i) :
    Integrable (normalDensity m v) (volume : Measure (Fin k → ℝ)) :=
  Integrable.fintype_prod (μ := fun _ => volume)
    (fun i => integrable_gaussianPDFReal (m i) (v i))

theorem normalProduct_affinity (m : Fin k → ℝ) (v w : Fin k → ℝ≥0) :
    (∫ z : Fin k → ℝ, √(normalDensity m v z) * √(normalDensity 0 w z)) =
    ∏ i, ∫ x : ℝ, √(gaussianPDFReal (m i) (v i) x) * √(gaussianPDFReal 0 (w i) x) := by
  rw [← integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun i x => √(gaussianPDFReal (m i) (v i) x) * √(gaussianPDFReal 0 (w i) x))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [normalDensity, Pi.zero_apply, Finset.prod_mul_distrib]
  rw [Real.sqrt_prod _ (fun i _ => gaussianPDFReal_nonneg _ _ _),
    Real.sqrt_prod _ (fun i _ => gaussianPDFReal_nonneg _ _ _)]

end OracleCount.GridCone
