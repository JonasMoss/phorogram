module
public import Penalised.BlockScale
import Mathlib.Tactic

/-! Blockwise affine approximation of the rescaled density. No pointwise
regularity of the derivative is required. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {f : ℝ → ℝ} {x₀ w J y : ℝ}

theorem H1_slope_error (hf : H1Density f) (r : ℝ) {x z : ℝ}
    (h₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hz : x ≤ z) (h₁ : z ≤ 1) :
    (f x - f x₀ - r*(x-x₀))^2 ≤ (z-x₀) * ∫ t in x₀..z, (deriv f t - r)^2 := by
  have hsub : uIcc x₀ z ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (hx.trans hz),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h₀ h₁
  have hxsub : uIcc x₀ x ⊆ uIcc x₀ z := by
    rw [uIcc_of_le hx,uIcc_of_le (hx.trans hz)]
    exact Icc_subset_Icc_right hz
  have hi := hf.ac.intervalIntegrable_deriv.mono_set hsub
  have hs : IntervalIntegrable (fun t => (deriv f t - r)^2) volume x₀ z := by
    have he : (fun t => (deriv f t - r)^2) =
        fun t => (deriv f t)^2 - 2*r*deriv f t + r^2 := by ext; ring
    rw [he]
    exact ((hf.sq.mono_set hsub).sub (hi.const_mul _)).add intervalIntegrable_const
  have hnn : 0 ≤ ∫ t in x₀..z, (deriv f t - r)^2 :=
    intervalIntegral.integral_nonneg_of_forall (hx.trans hz) (fun _ => sq_nonneg _)
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa using mul_nonneg (sub_nonneg.mpr hz) hnn
  have hd := hi.mono_set hxsub
  have hc := integral_cauchy h (hd.sub (intervalIntegrable_const (c := r))) (hs.mono_set hxsub)
  rw [intervalIntegral.integral_sub hd intervalIntegrable_const,
    (hf.ac.mono (hxsub.trans hsub)).integral_deriv_eq_sub,intervalIntegral.integral_const,
    smul_eq_mul,mul_comm _ r] at hc
  exact hc.trans ((mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    le_rfl hx hz (ae_of_all _ (fun t => sq_nonneg _)) hs) (sub_nonneg.mpr hx)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hnn))

theorem truePath_error (hf : H1Density f) (n : ℕ) (r : ℝ)
    (h₀ : 0 ≤ x₀) (h₁ : x₀+w*J ≤ 1) (hw : 0 < w) (hF : 0 < f x₀)
    (hy : y ∈ Icc 0 J) :
    w * |truePath f n x₀ w (f x₀) y - √(n*w^3/f x₀)*r*y|^2 ≤
      n*w^3/f x₀ * J * ∫ t in x₀..(x₀+w*J), (deriv f t - r)^2 := by
  have hx := le_add_of_nonneg_right (a := x₀) (mul_nonneg hw.le hy.1)
  have hz := add_le_add_right (mul_le_mul_of_nonneg_left hy.2 hw.le) x₀
  have hc := H1_slope_error hf r h₀ hx hz h₁
  have he : √(n*w^3/f x₀) = √(n*w/f x₀)*w := by
    rw [show (n:ℝ)*w^3/f x₀ = n*w/f x₀*w^2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le]
  have he' : truePath f n x₀ w (f x₀) y - √(n*w^3/f x₀)*r*y =
      √(n*w/f x₀)*(f (x₀+w*y) - f x₀ - r*(x₀+w*y-x₀)) := by
    rw [truePath, he]
    ring
  rw [he',sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ (n:ℝ)*w/f x₀)) hw.le).trans_eq (by ring)

theorem truePath_sup_error (hf : H1Density f) (n : ℕ) (r : ℝ)
    (h₀ : 0 ≤ x₀) (h₁ : x₀+w*J ≤ 1) (hw : 0 < w) (hF : 0 < f x₀) (hJ : 0 ≤ J) :
    (⨆ y : Icc 0 J, w * |truePath f n x₀ w (f x₀) y - √(n*w^3/f x₀)*r*y|^2) ≤
      n*w^3/f x₀ * J * ∫ t in x₀..(x₀+w*J), (deriv f t - r)^2 := by
  have : Nonempty (Icc 0 J) := ⟨⟨0,le_rfl,hJ⟩⟩
  exact ciSup_le fun y => truePath_error hf n r h₀ h₁ hw hF y.2

end OracleCount.Penalised
