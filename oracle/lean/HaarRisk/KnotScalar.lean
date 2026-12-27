module

public import HaarRisk.KnotBase
import Mathlib.Tactic

/-! # The scalar Gaussian identity for choosing splits

For one split, conditioning on all other coordinates leaves a deterministic
threshold. Integrate over the rejection interval directly, using a primitive
that vanishes at both ends. See `oracle/notes/knot-stein.md`, equation (2).
-/
open MeasureTheory ProbabilityTheory Real Set
noncomputable section
@[expose] public section
namespace OracleCount.Knot

private def shortfall (μ t z : ℝ) := (t - (μ+z)^2)/2

private def correction (μ t z : ℝ) :=
  (1 - μ^2 + μ^2 * shortfall μ t z) * exp (-(shortfall μ t z)) - (1 - z^2)

private def primitive (μ t z : ℝ) :=
  ((z + μ * shortfall μ t z) * exp (-(shortfall μ t z)) - z) * gaussianPDFReal 0 1 z

private theorem density_deriv (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  convert (((((hasDerivAt_id' z).pow 2).neg.div_const 2).exp).const_mul
    (√(2 * π))⁻¹) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private theorem primitive_deriv (μ t z : ℝ) :
    HasDerivAt (primitive μ t) (gaussianPDFReal 0 1 z * correction μ t z) z := by
  have hz := hasDerivAt_id' z
  have hs : HasDerivAt (shortfall μ t) (-(μ + z)) z := by
    convert ((((hz.const_add μ).pow 2).const_sub t).div_const 2) using 1
    · rfl
    · norm_num; ring
  convert (((hz.add (hs.const_mul μ)).mul hs.neg.exp).sub hz).mul (density_deriv z) using 1
  · rfl
  simp only [correction, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply]
  ring

private theorem correction_zero (μ t : ℝ) :
    ∫ z : ℝ, (Ioo (-√t - μ) (√t - μ)).indicator (correction μ t) z
      ∂gaussianReal 0 1 = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, ← Set.indicator_mul_right]
  have hab : -√t - μ ≤ √t - μ := by linarith [sqrt_nonneg t]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primitive_deriv μ t z)]
  · rcases le_total 0 t with h|h
    · simp [primitive, shortfall, sq_sqrt h]
    · rw [sqrt_eq_zero_of_nonpos h]; simp
  · exact Continuous.intervalIntegrable (by unfold gaussianPDFReal correction shortfall; fun_prop) _ _

theorem scalar_identity (μ t : ℝ) :
    (∫ z : ℝ, (if t ≤ (μ+z)^2 then z^2-μ^2 else 0) ∂gaussianReal 0 1) =
      ∫ z : ℝ, (1 - μ^2 + μ^2 * gap μ t z) * exp (-(gap μ t z)) ∂gaussianReal 0 1 := by
  let A := Ioo (-√t - μ) (√t - μ)
  let f := fun z : ℝ => if t ≤ (μ+z)^2 then z^2-μ^2 else 0
  have mem (z : ℝ) : z ∈ A ↔ (μ+z)^2 < t := by
    rw [← sq_abs (μ+z), ← Real.lt_sqrt (abs_nonneg _), abs_lt]
    simp only [A, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have eq (z : ℝ) : (1 - μ^2 + μ^2 * gap μ t z) * exp (-(gap μ t z)) =
      f z + (1 - z^2) + A.indicator (correction μ t) z := by
    by_cases h : t ≤ (μ+z)^2
    · rw [indicator_of_notMem (mt (mem z).mp (not_lt.mpr h))]
      simp [f, h, gap, max_eq_left (show (t - (μ+z)^2)/2 ≤ 0 by linarith)]
    · rw [indicator_of_mem ((mem z).mpr (not_le.mp h))]
      simp [f, h, gap, max_eq_right (show 0 ≤ (t - (μ+z)^2)/2 by linarith), correction, shortfall]
  have h2 : ∫ z : ℝ, z^2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  have hz := integrable_of_integral_eq_one h2
  have hf : Integrable f (gaussianReal 0 1) :=
    (hz.sub (integrable_const (μ^2))).indicator
      (s := {z : ℝ | t ≤ (μ+z)^2}) (measurableSet_le measurable_const (by fun_prop))
  have hg : Integrable (fun z : ℝ => 1 - z^2) (gaussianReal 0 1) :=
    (integrable_const (μ := gaussianReal 0 1) (1:ℝ)).sub hz
  have hi : Integrable (A.indicator (correction μ t)) (gaussianReal 0 1) := by
    have hh : Continuous (correction μ t) := by unfold correction shortfall; fun_prop
    exact (hh.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  simp_rw [eq]
  have hh : Integrable (fun z : ℝ => f z + (1 - z^2)) (gaussianReal 0 1) := hf.add hg
  rw [integral_add hh hi, integral_add hf hg, integral_sub (integrable_const _) hz,
      h2, show ∫ z : ℝ, A.indicator (correction μ t) z ∂gaussianReal 0 1 = 0 from correction_zero μ t]
  simp [f]

end OracleCount.Knot
