module
public import OneCut.Node
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # The noise of a cut into several pieces

A cut into m+1 pieces adds the sum of m squared independent standard normal variables to the
noise. This sum has the moments that `Noise` asks for, with κ = m. The moments follow from the
moment generating function. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut

theorem Noise.of_mgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {κ : ℝ} (hκ : 0 < κ) (hX : Measurable X)
    (h : ∀ t < 1/2, Integrable (fun ω => exp (t*X ω)) P ∧
      ∫ ω, exp (t*X ω) ∂P = exp (-(κ/2)*log (1-2*t))) : Noise P X κ := by
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X P) :=
    mem_interior.mpr ⟨Iio (1/2),fun t ht => (h t ht).1,isOpen_Iio,by norm_num⟩
  have ip (n : ℕ) := integrable_pow_abs_of_mem_interior_integrableExpSet h0 n
  let F := fun t : ℝ => exp (-(κ/2)*log (1-2*t))
  have near : ProbabilityTheory.mgf X P =ᶠ[𝓝 0] F := by
    filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with t ht using (h t ht).2
  have d0 (t : ℝ) (ht : t < 1/2) : HasDerivAt (fun t : ℝ => 1-2*t) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  have d1 (t : ℝ) (ht : t < 1/2) : HasDerivAt F (F t*(κ/(1-2*t))) t := by
    have hp : 1-2*t ≠ 0 := by linarith
    refine (((d0 t ht).log hp).const_mul (-(κ/2))).exp.congr_deriv ?_
    simp only [F]; field_simp
  have dF : deriv F =ᶠ[𝓝 0] fun t => F t*(κ/(1-2*t)) := by
    filter_upwards [Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with t ht using (d1 t ht).deriv
  have F0 : F 0 = 1 := by simp [F]
  have m1 := iteratedDeriv_mgf_zero h0 1
  have m2 := iteratedDeriv_mgf_zero h0 2
  rw [iteratedDeriv_one,near.deriv_eq,(d1 0 (by norm_num)).deriv,F0] at m1
  have d2 : HasDerivAt (fun t => F t*(κ/(1-2*t))) (κ^2+2*κ) 0 := by
    refine ((d1 0 (by norm_num)).mul
      ((hasDerivAt_const (0:ℝ) κ).div (d0 0 (by norm_num)) (by norm_num))).congr_deriv ?_
    rw [F0]; norm_num; ring
  rw [iteratedDeriv_succ,iteratedDeriv_one,near.deriv.deriv_eq,dF.deriv_eq,d2.deriv] at m2
  refine ⟨hκ,hX,?_,?_,ip 3,?_,?_,h⟩
  · exact (integrable_norm_iff hX.aestronglyMeasurable).mp (by simpa using ip 1)
  · simpa using ip 2
  · simpa using m1.symm
  · simpa using m2.symm

/-- The moment generating function of the square of a standard normal variable. -/
theorem sq_mgf {t : ℝ} (ht : t < 1/2) : Integrable (fun x => exp (t*x^2)) (gaussianReal 0 1) ∧
    ∫ x, exp (t*x^2) ∂gaussianReal 0 1 = exp (-(1/2)*log (1-2*t)) := by
  have hp : 0 < 1-2*t := by linarith
  have e (x : ℝ) : gaussianPDFReal 0 1 x • exp (t*x^2) =
      (√(2*π))⁻¹*exp (-(1/2-t)*x^2) := by
    rw [gaussianPDFReal,smul_eq_mul,mul_assoc,← exp_add]
    simp only [NNReal.coe_one,mul_one,sub_zero]
    ring_nf
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF _ _).aemeasurable
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF,e]
    exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [e]
    rw [integral_const_mul,integral_gaussian,← sqrt_inv,← sqrt_mul (by positivity),
      sqrt_eq_rpow,rpow_def_of_pos (by have := pi_pos; positivity),
      show (2*π)⁻¹*(π/(1/2-t)) = (1-2*t)⁻¹ by have := pi_ne_zero; field_simp,log_inv]
    ring_nf

/-- The noise of m independent contrasts. -/
def chi (m : ℕ) (g : Fin m → ℝ) : ℝ := ∑ i, g i^2

/-- Independent standard normal contrasts. -/
abbrev normals (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem chi_noise {m : ℕ} (hm : 0 < m) : Noise (normals m) (chi m) m := by
  refine Noise.of_mgf (by exact_mod_cast hm) (by unfold chi; fun_prop) fun t ht => ?_
  have e (g : Fin m → ℝ) : exp (t*chi m g) = ∏ i, exp (t*g i^2) := by
    rw [chi,Finset.mul_sum,exp_sum]
  simp only [e]
  refine ⟨Integrable.fintype_prod fun _ => (sq_mgf ht).1,?_⟩
  rw [integral_fintype_prod_eq_prod (fun _ x => exp (t*x^2))]
  simp only [(sq_mgf ht).2,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← exp_natCast_mul]
  ring_nf

end OracleCount.OneCut
