module
public import GridCounts.LocalImageSlope
public import KernelSlope.Maximal
import Mathlib.Tactic

/-! # Differentiating the reflected kernel image by image

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Within one
bandwidth of the evaluation point, a Gaussian of twice the bandwidth
bounds the absolute derivative of each image. These bounds are
summable by the Gaussian image series.
-/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open KernelSlope

theorem imageSlope_local_bound {b x y : ℝ} (hb : 0 < b) (h : |x-y| ≤ b) :
    |imageSlope b y| ≤ (2 * Real.exp (1/4) / b) * gaussKernel (2*b) x := by
  have h₁ : |y/b| ≤ Real.exp ((y/b)^2 / 4) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (|y/b| - 2), sq_abs (y/b)]
  have h₂ : (x/b-y/b)^2 ≤ 1 := by
    have hh : |x/b-y/b| ≤ 1 := by
      rw [← sub_div,abs_div,abs_of_pos hb,div_le_one hb]
      exact h
    nlinarith [sq_abs (x/b-y/b), abs_nonneg (x/b-y/b)]
  have h₃ : |y/b| * Real.exp (-(y/b)^2/2) ≤
      Real.exp (1/4) * Real.exp (-(x/(2*b))^2/2) := by
    refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,show x/(2*b) = x/b/2 by ring]
    nlinarith [sq_nonneg (x/b-2*(y/b))]
  rw [imageSlope,abs_mul,abs_neg,abs_of_nonneg (gaussKernel_nonneg hb.le _),
    gaussKernel,gaussKernel,abs_div,abs_of_pos (sq_pos_of_pos hb)]
  rw [abs_div,abs_of_pos hb] at h₃
  have hp : 0 < √(2 * Real.pi) := by positivity
  field_simp at h₃ ⊢
  exact h₃

theorem imageSlope_summable {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Summable (fun m : ℤ => imageSlope b (x-2*m)) := by
  refine .of_norm_bounded ((images_summable (show 0 < 2*b by positivity) x).mul_left
    (2 * Real.exp (1/4) / b)) fun m => ?_
  rw [Real.norm_eq_abs]
  exact imageSlope_local_bound hb (by rw [sub_self,abs_zero]; exact hb.le)

theorem reflected_images_deriv {b : ℝ} (hb : 0 < b) (x t : ℝ) :
    HasDerivAt (fun u => refKernel b u t)
      (∑' m : ℤ, (imageSlope b (x-t-2*m) + imageSlope b (x+t-2*m))) x := by
  have hb' : 0 < 2*b := by positivity
  have hx : x ∈ Ioo (x-b) (x+b) := ⟨by linarith, by linarith⟩
  have e₁ (u : ℝ) (m : ℤ) : u - (t + 2*m) = u-t-2*m := by ring
  have e₂ (u : ℝ) (m : ℤ) : u - (-t + 2*m) = u+t-2*m := by ring
  simp only [refKernel,e₁,e₂]
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (x-b) (x+b)) (y₀ := x)
    (g := fun (m : ℤ) u => gaussKernel b (u-t-2*m) + gaussKernel b (u+t-2*m))
    (g' := fun m u => imageSlope b (u-t-2*m) + imageSlope b (u+t-2*m))
    (((images_summable hb' (x-t)).add (images_summable hb' (x+t))).mul_left
      (2 * Real.exp (1/4) / b)) isOpen_Ioo isPreconnected_Ioo
    (fun m u _ => ?_) (fun m u hu => ?_) hx
    ((images_summable hb (x-t)).add (images_summable hb (x+t))) hx
  · simpa only [e₁,e₂] using
      (imageSlope_deriv b u (t+2*m)).fun_add (imageSlope_deriv b u (-t+2*m))
  · rw [Real.norm_eq_abs,mul_add]
    refine (abs_add_le _ _).trans (add_le_add (imageSlope_local_bound hb ?_)
      (imageSlope_local_bound hb ?_))
    all_goals rw [abs_le]; constructor <;> linarith [hu.1,hu.2]

end OracleCount.GridCone
