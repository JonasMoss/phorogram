module
public import GridCounts.GaussProductTV
public import GridCounts.GMomentCompareSet
import Mathlib.Tactic

/-! # Translating the Gaussian increments

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For equal variances each affinity deficit is at most one eighth of the
squared standardized shift. Split the difference of the two densities
by sign to compare expectations of bounded observables.
-/

open Real Set MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {k : ℕ} {v : Fin k → ℝ≥0}

theorem normalProduct_map_add (δ : Fin k → ℝ) (v : Fin k → ℝ≥0) :
    (normalProduct 0 v).map (fun x => x + δ) = normalProduct δ v := by
  have hm := Measure.pi_map_pi (μ := fun i => gaussianReal 0 (v i))
    (f := fun i => (· + δ i)) (fun _ => by fun_prop)
  simp only [gaussianReal_map_add_const, zero_add] at hm
  exact hm

private theorem normal_shift_deficit (m : ℝ) {w : ℝ≥0} (hw : 0 < w) :
    1 - (∫ x : ℝ, √(gaussianPDFReal m w x) * √(gaussianPDFReal 0 w x)) ≤
      (m^2 / (w:ℝ)) / 8 := by
  have hp : 0 < (w:ℝ) := hw
  rw [normal_affinity m hw hw, ← sq, sqrt_sq hp.le, two_mul,
    div_self (by positivity), sqrt_one, one_mul,
    show -m^2 / (4 * ((w:ℝ) + w)) = -((m^2 / (w:ℝ)) / 8) by ring]
  linarith only [Real.add_one_le_exp (-((m^2 / (w:ℝ)) / 8))]

theorem normalDensity_shift_set (δ : Fin k → ℝ) (hv : ∀ i, 0 < v i) (E : Set (Fin k → ℝ)) :
    |(∫ x in E, normalDensity δ v x) - ∫ x in E, normalDensity 0 v x| ≤
      √(∑ i, (δ i)^2 / (v i:ℝ)) := by
  have hone (m : Fin k → ℝ) : ∫ z, normalDensity m v z = 1 := by
    simpa [measureReal_def] using (normalProduct_apply m hv MeasurableSet.univ).symm
  refine (density_tv (normalDensity_nonneg δ v) (normalDensity_nonneg 0 v)
    (measurable_normalDensity δ v) (measurable_normalDensity 0 v)
    (normalDensity_integrable δ hv) (normalDensity_integrable 0 hv)
    (hone δ) (hone 0) E).trans ?_
  rw [normalProduct_affinity]
  apply Real.sqrt_le_sqrt
  rw [← le_div_iff₀' (show (0:ℝ) < 8 by norm_num), Finset.sum_div]
  exact affinity_prod_bound _ _ _ (fun _ => integral_nonneg fun _ => by positivity)
    (fun _ => by positivity) (fun i => normal_shift_deficit (δ i) (hv i))

theorem normalDensity_shift_l1 (δ : Fin k → ℝ) (hv : ∀ i, 0 < v i) :
    (∫ x, |normalDensity δ v x - normalDensity 0 v x|) ≤
      2 * √(∑ i, (δ i)^2 / (v i:ℝ)) := by
  let E := {x | normalDensity 0 v x ≤ normalDensity δ v x}
  have he : MeasurableSet E :=
    measurableSet_le (measurable_normalDensity 0 v) (measurable_normalDensity δ v)
  have hi := normalDensity_integrable δ hv
  have hj := normalDensity_integrable 0 hv
  have hd : Integrable (fun x => normalDensity δ v x - normalDensity 0 v x) volume :=
    hi.sub hj
  rw [← integral_add_compl he hd.abs, two_mul]
  apply add_le_add
  · refine le_trans ?_ ((le_abs_self _).trans (normalDensity_shift_set δ hv E))
    rw [← integral_sub hi.integrableOn hj.integrableOn]
    exact le_of_eq (setIntegral_congr_fun he fun x hx => abs_of_nonneg (sub_nonneg.mpr hx))
  · refine le_trans ?_ ((neg_le_abs _).trans (normalDensity_shift_set δ hv Eᶜ))
    rw [← integral_sub hi.integrableOn hj.integrableOn, ← integral_neg]
    exact le_of_eq (setIntegral_congr_fun he.compl fun x hx =>
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx)))

theorem normalProduct_shift_integral {M : ℝ} {f : (Fin k → ℝ) → ℝ}
    (δ : Fin k → ℝ) (hv : ∀ i, 0 < v i) (hM : 0 ≤ M) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ M) :
    |(∫ x, f (x + δ) ∂normalProduct 0 v) - ∫ x, f x ∂normalProduct 0 v| ≤
      4 * M * √(∑ i, (δ i)^2 / (v i:ℝ)) := by
  have he (m : Fin k → ℝ) :
      (∫ x, f x ∂normalProduct m v) = ∫ x, normalDensity m v x * f x := by
    simpa only [Measure.restrict_univ] using normalProduct_setIntegral m hv f MeasurableSet.univ
  have hi (m : Fin k → ℝ) :
      Integrable (fun x => normalDensity m v x * f x) volume :=
    (normalDensity_integrable m hv).mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hd := (normalDensity_integrable δ hv).sub (normalDensity_integrable 0 hv)
  rw [← integral_map (show Measurable (fun x : Fin k → ℝ => x + δ) by fun_prop).aemeasurable
    hf.aestronglyMeasurable, normalProduct_map_add, he δ, he 0, ← integral_sub (hi δ) (hi 0),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((hi δ).sub (hi 0)).norm (hd.abs.mul_const M) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply, Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (normalDensity_shift_l1 δ hv) hM).trans ?_
  nlinarith only [mul_nonneg hM (sqrt_nonneg (∑ i, (δ i)^2 / (v i:ℝ)))]

end OracleCount.GridCone
