module
public import Patterns.ContrastMoments
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic

/-! # Exact saving from one split into thirds

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

def saving (Q : Pattern) (b : ℝ) :=
  ∫ w, max 0 (b - contrast Q w) ∂pathLaw

def excess (Q : Pattern) (b : ℝ) :=
  ∫ w, max 0 (contrast Q w - b) ∂pathLaw

def psi (b : ℝ) := b - 2 + 2 * exp (-b/2)

private theorem radial {b : ℝ} (hb : 0 ≤ b) :
    (∫ r in Ioi (0:ℝ), r * exp (-r^2/2) * max 0 (b-r^2)) = psi b := by
  let f := fun r : ℝ => (r^2+2-b) * exp (-r^2/2)
  let g := fun r : ℝ => r * exp (-r^2/2) * (b-r^2)
  have der (r : ℝ) : HasDerivAt f (g r) r := by
    have h := (hasDerivAt_id' r).pow 2
    unfold f g
    convert ((h.add_const 2).sub_const b).mul ((h.neg.div_const 2).exp) using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := √b)
    (fun r _ => der r) ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (sqrt_nonneg _)] at h
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 (√b)) measurableSet_Ioi Ioc_subset_Ioi_self ?_]
  · refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc (g := g) ?_) ?_
    · intro r hr
      have hr' := pow_le_pow_left₀ hr.1.le hr.2 2
      rw [sq_sqrt hb] at hr'
      simp only [g,max_eq_right (sub_nonneg.mpr hr')]
    · rw [h]
      simp [f,psi,sq_sqrt hb]
      ring
  · rintro r ⟨hr,hn⟩
    have hl : √b ≤ r := le_of_not_ge fun he => hn ⟨hr,he⟩
    have hh := pow_le_pow_left₀ (sqrt_nonneg _) hl 2
    rw [sq_sqrt hb] at hh
    rw [max_eq_left (sub_nonpos.mpr hh),mul_zero]

private theorem two_squares {b : ℝ} (hb : 0 ≤ b) :
    (∫ z : ℝ × ℝ, max 0 (b-(z.1^2+z.2^2)) ∂N.prod N) = psi b := by
  rw [show N = _ from gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun z => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top)]
  simp only [ENNReal.toReal_mul,toReal_gaussianPDF,smul_eq_mul,pdf]
  rw [← Measure.volume_eq_prod,← integral_comp_polarCoord_symm,polarCoord_target]
  let f := fun r : ℝ => r * exp (-r^2/2) * max 0 (b-r^2)
  let g := fun _ : ℝ => (2*π)⁻¹
  have sep := setIntegral_prod_mul (μ := volume) (ν := volume) f g (Ioi 0) (Ioo (-π) π)
  refine Eq.trans ?_ (sep.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [polarCoord_symm_apply,smul_eq_mul,f,g]
    have trig : (p.1*cos p.2)^2 + (p.1*sin p.2)^2 = p.1^2 := by
      rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    rw [trig,mul_mul_mul_comm,← exp_add,← sq (√(2*π))⁻¹,inv_pow,sq_sqrt (by positivity : 0 ≤ 2*π),
      show -(1/2:ℝ)*(p.1*cos p.2)^2 + -(1/2:ℝ)*(p.1*sin p.2)^2 = -p.1^2/2 by
        rw [← mul_add,trig]; ring]
    ring
  · unfold f g
    rw [radial hb,integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      volume_real_Ioo_of_le (by linarith [pi_pos]),smul_eq_mul]
    have := pi_pos
    field_simp
    ring

theorem saving_three (Q : Pattern) (hk : Q.k = 3) {b : ℝ} (hb : 0 ≤ b) :
    saving Q b = psi b := by
  let i : Fin Q.k := ⟨0,Q.kpos⟩
  obtain ⟨Z,hZ,hi,he⟩ := rotate Q i
  have card : (Finset.univ.erase i).card = 2 := by simp [Finset.card_erase_of_mem,hk]
  obtain ⟨j,k,hjk,hset⟩ := Finset.card_eq_two.mp card
  have law : MeasurePreserving (fun w => (Z j w,Z k w)) pathLaw (N.prod N) := by
    refine ⟨(hZ j).measurable.prodMk (hZ k).measurable,?_⟩
    rw [(hi.indepFun hjk).map_prod_eq_prod_map_map (hZ j).measurable.aemeasurable
      (hZ k).measurable.aemeasurable,(hZ j).map_eq,(hZ k).map_eq]
  rw [← two_squares hb,← transfer law (f := fun z : ℝ × ℝ => max 0 (b-(z.1^2+z.2^2))) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [he] with w hw
  rw [hw,hset,Finset.sum_pair hjk]
#print axioms saving_three

end OracleCount.Patterns.Equal
