module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The scaled mean number of Gaussian near ties

For oracle/notes/ratio-one-general.md, §5, Step 3a(d).
The two additive rounding terms in the site and neighbor counts
contribute factors bounded by constants as the mesh shrinks.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {A m R : ℝ}

/-- The number of sites times a uniform probability bound at one site. -/
def tieMeanBound (Λ R m w ε : ℝ) : ℝ :=
  (2*R*Λ+1)*(Real.exp 1 * (2*((Λ*w+1)+(Λ*w+1)) * (4*√(ε*w))) / √(m/Λ))

theorem tieMeanBound_scaled {Λ ε : ℝ} (hA : 0 < A) (hm : 0 < m)
    (hR : 0 < R) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) :
    Λ^(-(1:ℝ)/5)*tieMeanBound Λ R m (A*Λ^(-(2:ℝ)/5)) ε ≤
      (16 * exp 1 * (2*R+1) * (A+1) * √A / √m) * √(Λ^((17:ℝ)/5)*ε) := by
  have hl := zero_lt_one.trans_le hΛ
  have hs : 2*R*Λ+1 ≤ (2*R+1)*Λ := by linarith only [hΛ]
  have hn : Λ*(A*Λ^(-(2:ℝ)/5))+1 ≤ (A+1)*Λ^((3:ℝ)/5) := by
    rw [mul_left_comm Λ, mul_comm Λ (Λ^_), ← Real.rpow_add_one hl.ne',
      show -(2:ℝ)/5 + 1 = 3/5 by norm_num]
    linarith only [Real.one_le_rpow hΛ (show (0:ℝ) ≤ 3/5 by norm_num)]
  have hp : Λ^(-(1:ℝ)/5)*Λ*Λ^((3:ℝ)/5)*√(Λ^(-(2:ℝ)/5))*√Λ = √(Λ^((17:ℝ)/5)) := by
    rw [← Real.rpow_add_one hl.ne', Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le,
      ← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]
    norm_num
  unfold tieMeanBound
  calc
    _ ≤ Λ^(-(1:ℝ)/5)*((2*R+1)*Λ*(exp 1 *
        (2*((A+1)*Λ^((3:ℝ)/5)+(A+1)*Λ^((3:ℝ)/5)) *
          (4*√(ε*(A*Λ^(-(2:ℝ)/5))))) / √(m/Λ))) := by gcongr
    _ = _ := by
      rw [Real.sqrt_div hm.le, div_div_eq_mul_div, Real.sqrt_mul hε, Real.sqrt_mul hA.le,
        Real.sqrt_mul (show 0 ≤ Λ^((17:ℝ)/5) by positivity), ← hp]
      ring

theorem tieMeanBound_tendsto {Λ ε : ℕ → ℝ} (hA : 0 < A) (hm : 0 < m)
    (hR : 0 < R) (hΛ : Tendsto Λ atTop atTop) (hε : ∀ᶠ n in atTop, 0 ≤ ε n)
    (he : Tendsto (fun n => (Λ n)^((17:ℝ)/5)*ε n) atTop (𝓝 0)) :
    Tendsto (fun n => (Λ n)^(-(1:ℝ)/5) *
      tieMeanBound (Λ n) R m (A*(Λ n)^(-(2:ℝ)/5)) (ε n)) atTop (𝓝 0) := by
  have h := he.sqrt.const_mul (16 * exp 1 * (2*R+1) * (A+1) * √A / √m)
  rw [sqrt_zero,mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hΛ.eventually_gt_atTop 0,hε] with n hn he'
    unfold tieMeanBound
    positivity
  · filter_upwards [hΛ.eventually_ge_atTop 1,hε] with n hn he'
    exact tieMeanBound_scaled hA hm hR hn he'

end OracleCount.GridCone
