module
public import Penalised.Rate
import Mathlib.Tactic

/-! Positivity of the oracle risk factor, including densities with zeros. -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

/-- The only constant density on the unit interval is the uniform one. -/
def Nonconstant (f : ℝ → ℝ) : Prop := ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y

theorem factor_pos {f : ℝ → ℝ} (hf : H1Density f) (hne : Nonconstant f) :
    0 < ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) := by
  let g (x : ℝ) := f x * |deriv f x|
  have hg : IntervalIntegrable g volume 0 1 :=
    hf.ac.intervalIntegrable_deriv.abs.continuousOn_mul hf.ac.continuousOn
  have hg₀ (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ g x :=
    mul_nonneg (hf.nonneg x hx) (abs_nonneg _)
  have hpos (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ g x ^ (2/3:ℝ) :=
    Real.rpow_nonneg (hg₀ x hx) _
  have hq : IntervalIntegrable (fun x => g x ^ (2/3:ℝ)) volume 0 1 := by
    have hm : AEMeasurable g (volume.restrict (uIoc (0:ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact hg.1.aestronglyMeasurable.aemeasurable
    refine ((intervalIntegrable_const (c := (1:ℝ))).add hg).mono_fun
      (hm.pow_const _).aestronglyMeasurable ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := Ioc_subset_Icc_self hx
    specialize hg₀ x hx'
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos x hx'), abs_of_nonneg (add_nonneg zero_le_one hg₀)]
    rcases le_total (g x) 1 with h | h
    · linarith [Real.rpow_le_one hg₀ h (by norm_num : (0:ℝ) ≤ 2/3)]
    · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/3:ℝ) ≤ 1)
      rw [Real.rpow_one] at this
      linarith
  refine (intervalIntegral.integral_nonneg (μ := volume) zero_le_one hpos).lt_of_ne ?_
  intro hz
  have hzero : (fun x => g x ^ (2/3:ℝ)) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [intervalIntegral.integral_of_le zero_le_one] at hz
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hq.1).mp hz.symm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hpos x (Ioc_subset_Icc_self hx)
  have hder : ∀ᵐ x, x ∈ uIcc (0:ℝ) 1 → HasDerivAt (fun t => f t * f t) 0 x := by
    filter_upwards [hf.ac.ae_differentiableAt, (ae_restrict_iff' measurableSet_Icc).mp hzero]
      with x hx hv hxi
    have hd := (hx hxi).hasDerivAt.mul (hx hxi).hasDerivAt
    rw [uIcc_of_le zero_le_one] at hxi
    have he := (Real.rpow_eq_zero (hg₀ x hxi) (by norm_num : (2/3:ℝ) ≠ 0)).mp (hv hxi)
    change f x * |deriv f x| = 0 at he
    rcases mul_eq_zero.mp he with h | h
    · simp only [h, mul_zero, zero_mul, add_zero] at hd
      exact hd
    · simp only [abs_eq_zero.mp h, mul_zero, zero_mul, add_zero] at hd
      exact hd
  obtain ⟨_,he⟩ := (hf.ac.fun_mul hf.ac).const_of_ae_hasDerivAt_zero hder
  rw [uIcc_of_le zero_le_one] at he
  obtain ⟨x,hx,y,hy,hxy⟩ := hne
  exact hxy (by nlinarith [hf.nonneg x hx, hf.nonneg y hy, he x hx, he y hy])

end OracleCount.Penalised
