module
public import GridCounts.StableLongBridgeFirst
import Mathlib.Tactic

/-! # Gaussian strip probabilities with matching leading factors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Before the first narrow hit, the future site has a nearly unconditioned
variance. A target near its mean admits a matching lower density bound.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def longBridgeWeight (r v : ℝ) := 2*r*(√(2*π*v))⁻¹

variable {m r c v u η : ℝ}

private theorem band_integral (hv : 0 < v) (m c r : ℝ) :
    (gaussianReal m v.toNNReal).real {y | |y-c| ≤ r} =
      ∫ y in Icc (c-r) (c+r), gaussianPDFReal m v.toNNReal y := by
  have h : {y : ℝ | |y-c| ≤ r} = Icc (c-r) (c+r) := by
    ext y
    simp only [Set.mem_ofPred_eq,abs_le,Set.mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hv' : 0 < v.toNNReal := Real.toNNReal_pos.mpr hv
  rw [h,measureReal_def,gaussianReal_apply_eq_integral _ hv'.ne',
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem longBridge_band_lower (hr : 0 ≤ r) (hu : 0 < u)
    (hv : u/2 ≤ v) (hv' : v ≤ u) (hη : η ≤ 1)
    (hd : (|c-m|+r)^2 ≤ η*u) :
    (1-η)*longBridgeWeight r u ≤ (gaussianReal m v.toNNReal).real {y | |y-c| ≤ r} := by
  have hpos := (half_pos hu).trans_le hv
  let C := (√(2*π*u))⁻¹ * (1-η)
  rw [band_integral hpos]
  have h₀ : ∀ y ∈ Icc (c-r) (c+r), C ≤ gaussianPDFReal m v.toNNReal y := by
    intro y hy
    have h₁ : |y-c| ≤ r := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have h₂ : (y-m)^2 ≤ η*u := by
      have h₃ := (abs_sub_le y c m).trans (add_le_add h₁ le_rfl)
      rw [add_comm] at h₃
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h₃ 2).trans hd
    have h₃ : 0 ≤ η := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h₂) hu
    have h₄ : 1-η ≤ exp (-(y-m)^2/(2*v)) := by
      refine le_trans ?_ (add_one_le_exp _)
      have h₅ : (y-m)^2/(2*v) ≤ η := (div_le_iff₀ (by positivity)).mpr
        (h₂.trans (mul_le_mul_of_nonneg_left (by linarith only [hv]) h₃))
      rw [neg_div]
      linarith
    unfold C gaussianPDFReal
    rw [coe_toNNReal _ hpos.le]
    exact mul_le_mul (inv_anti₀ (by positivity : 0 < √(2*π*v))
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv' (by positivity))))
      h₄ (sub_nonneg.mpr hη) (by positivity)
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc h₀)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith)]
  unfold C longBridgeWeight
  exact le_of_eq (by ring)

theorem longBridge_band_upper (hr : 0 ≤ r) (hu : 0 < u)
    (hη : η < 1) (hv : (1-η)^2*u ≤ v) (m c : ℝ) :
    (gaussianReal m v.toNNReal).real {y | |y-c| ≤ r} ≤
      (1-η)⁻¹ * longBridgeWeight r u := by
  have he := sub_pos.mpr hη
  have hpos := (show 0 < (1-η)^2*u by positivity).trans_le hv
  rw [band_integral hpos]
  have h₀ (y : ℝ) (_ : y ∈ Icc (c-r) (c+r)) :
      gaussianPDFReal m v.toNNReal y ≤ (√(2*π*v))⁻¹ := by
    unfold gaussianPDFReal
    rw [coe_toNNReal _ hpos.le]
    apply mul_le_of_le_one_right (by positivity)
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  refine (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc h₀).trans ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith),
    show c+r-(c-r) = 2*r by ring,longBridgeWeight,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_inv]
  apply inv_anti₀ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hv pi_pos.le]

end OracleCount.GridCone
