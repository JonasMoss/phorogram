module

public import RegularSecond.Half.TopRest

/-! # Why 1/6

At level s a block of bins has mass at most βs^{-1/6} and energy at most β. With r = s/L large
pieces the cost is βL^{1/2}, free of s, as soon as βL ≥ 1. -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

/-- The height of the small pieces at level s. -/
def lev (L β s : ℝ) : ℝ := height (β * s ^ (-(1/6) : ℝ) / (s / L)) (β / (s / L))

variable {L β s : ℝ}

theorem lev_nonneg (L β s : ℝ) : 0 ≤ lev L β s := height_nonneg _ _

theorem lev_le (hL : 0 < L) (hs : 0 < s) (hβ : 0 < β) (h : 1 ≤ β * L) :
    lev L β s ≤ 2 * (β * L * s ^ (-(5/6) : ℝ)) := by
  have hr : (0:ℝ) < s ^ (-(5/6) : ℝ) := by positivity
  have h1 : √(β / (s / L)) ≤ β * L / √s := by
    rw [show β / (s / L) = β * L / s by field_simp, sqrt_div (by positivity)]
    gcongr
    rw [sqrt_le_left (by positivity)]
    nlinarith
  have h2 : β * s ^ (-(1/6) : ℝ) / (s / L) * (β * L / √s) = (β * L * s ^ (-(5/6) : ℝ)) ^ 2 := by
    have e1 : √s = s ^ (1/2 : ℝ) := sqrt_eq_rpow s
    have e2 : s ^ (-(1/6) : ℝ) = (s ^ (-(5/6) : ℝ)) ^ 2 * (s * s ^ (1/2 : ℝ)) := by
      nth_rewrite 3 [← rpow_one s]
      rw [← rpow_natCast, ← rpow_mul hs.le, ← rpow_add hs, ← rpow_add hs]
      norm_num
    rw [e1, e2]
    have : 0 < s ^ (1/2 : ℝ) := by positivity
    field_simp
  unfold lev height
  have h3 : √(β * s ^ (-(1/6) : ℝ) / (s / L) * √(β / (s / L))) ≤ β * L * s ^ (-(5/6) : ℝ) := by
    rw [sqrt_le_left (by positivity), ← h2]
    gcongr
  have : 0 < β * L * s ^ (-(5/6) : ℝ) := by positivity
  linarith

/-- The noise term. -/
theorem lev_main (hL : 0 < L) (hs : 0 < s) (hβ : 0 < β) (h : 1 ≤ β * L) :
    s * (lev L β s * (β * s ^ (-(1/6) : ℝ))) ≤ 2 * (β ^ 2 * L) := by
  have e : s * (s ^ (-(5/6) : ℝ) * s ^ (-(1/6) : ℝ)) = 1 := by
    rw [← rpow_add hs, show -(5/6) + -(1/6) = (-1:ℝ) by norm_num, rpow_neg_one,
      mul_inv_cancel₀ hs.ne']
  calc _ ≤ s * (2 * (β * L * s ^ (-(5/6) : ℝ)) * (β * s ^ (-(1/6) : ℝ))) := by
        have := lev_le hL hs hβ h
        gcongr
    _ = 2 * (β ^ 2 * L) * (s * (s ^ (-(5/6) : ℝ) * s ^ (-(1/6) : ℝ))) := by ring
    _ = _ := by rw [e, mul_one]

/-- The term from the highest bin. -/
theorem lev_top (hL : 0 < L) (hs : 0 < s) (hβ : 0 < β) (h : 1 ≤ β * L) :
    s * lev L β s ≤ 2 * (β * L * s ^ (1/6 : ℝ)) := by
  have e : s * s ^ (-(5/6) : ℝ) = s ^ (1/6 : ℝ) := by
    nth_rewrite 1 [← rpow_one s]
    rw [← rpow_add hs]; norm_num
  calc _ ≤ s * (2 * (β * L * s ^ (-(5/6) : ℝ))) := by
        have := lev_le hL hs hβ h
        gcongr
    _ = 2 * (β * L * (s * s ^ (-(5/6) : ℝ))) := by ring
    _ = _ := by rw [e]

/-- The square root of the noise term with a numerical factor. -/
theorem sqrt_lev {c : ℝ} (hc : 0 ≤ c) (hL : 0 < L) (hs : 0 < s) (hβ : 0 < β) (h : 1 ≤ β * L) :
    √(2 * (c ^ 2 * s * (lev L β s * (β * s ^ (-(1/6) : ℝ))))) ≤ 2 * c * (β * √L) := by
  rw [sqrt_le_left (by positivity)]
  have h1 := lev_main hL hs hβ h
  calc _ = 2 * c ^ 2 * (s * (lev L β s * (β * s ^ (-(1/6) : ℝ)))) := by ring
    _ ≤ 2 * c ^ 2 * (2 * (β ^ 2 * L)) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, sq_sqrt hL.le]; ring

end OracleCount.RegularSecond
