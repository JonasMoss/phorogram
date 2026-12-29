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

private theorem normalDensity_measure (m : Fin k → ℝ) {v : Fin k → ℝ≥0}
    (hv : ∀ i, 0 < v i) {E : Set (Fin k → ℝ)} (he : MeasurableSet E) :
    volume.withDensity (fun z => ENNReal.ofReal (normalDensity m v z)) E =
      ENNReal.ofReal (∫ z in E, normalDensity m v z) := by
  rw [withDensity_apply _ he, ofReal_integral_eq_lintegral_ofReal
    (normalDensity_integrable m hv).restrict (ae_of_all _ (normalDensity_nonneg m v))]

/-- Identify the product law by testing on measurable rectangles. -/
theorem normalProduct_eq_withDensity (m : Fin k → ℝ) {v : Fin k → ℝ≥0}
    (hv : ∀ i, 0 < v i) :
    normalProduct m v = volume.withDensity (fun z => ENNReal.ofReal (normalDensity m v z)) := by
  unfold normalProduct
  refine Measure.pi_eq fun s hs => ?_
  rw [normalDensity_measure m hv (MeasurableSet.univ_pi hs), volume_pi,
    Measure.restrict_pi_pi]
  unfold normalDensity
  rw [integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (m i) (v i)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ (hv i).ne' _).symm

theorem normalProduct_apply (m : Fin k → ℝ) {v : Fin k → ℝ≥0}
    (hv : ∀ i, 0 < v i) {E : Set (Fin k → ℝ)} (he : MeasurableSet E) :
    (normalProduct m v).real E = ∫ z in E, normalDensity m v z := by
  rw [measureReal_def, normalProduct_eq_withDensity m hv, normalDensity_measure m hv he,
    ENNReal.toReal_ofReal (integral_nonneg (normalDensity_nonneg m v))]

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
