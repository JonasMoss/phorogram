module
public import BestWidth.Attained
import Mathlib.Tactic

/-! The loss of the penalised fit is a derivative of its best mean score. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {δ p : ℝ}

/-- The limit, per unit of length, of the mean of the largest score N-B-2X-p·(number of bins) for slope one
and least width δ. Here N is noise, B bias and 2X the cross term. -/
def bestScore (δ p : ℝ) : ℝ := -H (δ^(3/2:ℝ)) p 0/δ

/-- Let S be the best score. Then t^(1/3)·S(δt^(-2/3),p/t) has the loss R(δ,p) as its derivative at t = 1.
Where S is differentiable this reads
3R = S - 2δ ∂S/∂δ - 3p ∂S/∂p. -/
theorem risk_identity (hδ : 0 < δ) (hp : 0 ≤ p) :
    HasDerivAt (fun t : ℝ => t^(1/3:ℝ)*bestScore (δ*t^(-(2/3):ℝ)) (p/t)) (unitRisk δ p) 1 := by
  have hJ := (brownian_deriv (δ^(3/2:ℝ)) hp).1
  have h1 : HasDerivAt (fun t : ℝ => 1-t) (-1) 1 := by simpa using (hasDerivAt_id' (1:ℝ)).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => J (δ^(3/2:ℝ)) p (1-t)) (lossConstant (δ^(3/2:ℝ)) p*(-1)) 1 :=
    HasDerivAt.comp (h₂ := J (δ^(3/2:ℝ)) p) (h := fun t : ℝ => 1-t) (1:ℝ)
      (by rw [sub_self]; exact hJ) h1
  have h3 := h2.neg.div_const δ
  rw [mul_neg_one,neg_neg] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  have e1 : (δ*t^(-(2/3):ℝ))^(3/2:ℝ) = δ^(3/2:ℝ)/t := by
    rw [Real.mul_rpow hδ.le (by positivity),← Real.rpow_mul ht.le]
    norm_num
    simp only [Real.rpow_neg_one,div_eq_mul_inv]
  have e2 : t^(1/3:ℝ) = t*t^(-(2/3):ℝ) := by
    rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
  have h0 : 0 < t^(-(2/3):ℝ) := by positivity
  rw [bestScore,e1,e2]
  change _ = -J (δ^(3/2:ℝ)) p (1-t)/δ
  rw [J,sub_sub_cancel]
  field_simp

/-- The same as a derivative in the width, along a curve on which the price changes with the width. -/
theorem risk_curve (hδ : 0 < δ) (hp : 0 ≤ p) : HasDerivAt (fun d => bestScore d (p*(d/δ)^(3/2:ℝ)))
    ((bestScore δ p-3*unitRisk δ p)/(2*δ)) δ := by
  have h := risk_identity hδ hp
  -- substitute t = (d/δ)^(-3/2)
  have hs : HasDerivAt (fun d : ℝ => (d/δ)^(-(3/2):ℝ)) (-(3/2)/δ) δ := by
    have h1 := ((hasDerivAt_id' δ).div_const δ).rpow_const (p := (-(3/2):ℝ))
      (Or.inl (by rw [div_self hδ.ne']; exact one_ne_zero))
    rw [div_self hδ.ne',Real.one_rpow] at h1
    convert h1 using 1; ring
  have e0 : (δ/δ)^(-(3/2):ℝ) = 1 := by rw [div_self hδ.ne',Real.one_rpow]
  have h2 := HasDerivAt.comp δ (h₂ := fun t : ℝ => t^(1/3:ℝ)*bestScore (δ*t^(-(2/3):ℝ)) (p/t))
    (by rw [e0]; exact h) hs
  have hr : HasDerivAt (fun d : ℝ => (d/δ)^(1/2:ℝ)) ((1/2)/δ) δ := by
    have h1 := ((hasDerivAt_id' δ).div_const δ).rpow_const (p := (1/2:ℝ))
      (Or.inl (by rw [div_self hδ.ne']; exact one_ne_zero))
    rw [div_self hδ.ne',Real.one_rpow] at h1
    convert h1 using 1; ring
  have h3 := hr.mul h2
  have e : (fun d : ℝ => bestScore d (p*(d/δ)^(3/2:ℝ))) =ᶠ[𝓝 δ] (fun d : ℝ => (d/δ)^(1/2:ℝ)) *
      ((fun t : ℝ => t^(1/3:ℝ)*bestScore (δ*t^(-(2/3):ℝ)) (p/t)) ∘ fun d => (d/δ)^(-(3/2):ℝ)) := by
    filter_upwards [lt_mem_nhds hδ] with d hd
    have hx : 0 < d/δ := div_pos hd hδ
    simp only [Pi.mul_apply,Function.comp_apply]
    rw [div_eq_mul_inv p,← Real.rpow_neg hx.le,neg_neg,← Real.rpow_mul hx.le,← Real.rpow_mul hx.le,
      ← mul_assoc,← Real.rpow_add hx]
    norm_num
    rw [mul_div_cancel₀ _ hδ.ne']
  refine (h3.congr_of_eventuallyEq e).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [e0,div_self hδ.ne']
  simp only [Real.one_rpow,mul_one,one_mul,div_one]
  field_simp
  ring

/-- **At price zero the width derivative of the best score gives the loss**: 3R = S - 2δS'. -/
theorem risk_free (hδ : 0 < δ) : HasDerivAt (fun d => bestScore d 0)
    ((bestScore δ 0-3*unitRisk δ 0)/(2*δ)) δ := by
  simpa using risk_curve hδ (le_refl (0:ℝ))

end OracleCount.BestWidth
