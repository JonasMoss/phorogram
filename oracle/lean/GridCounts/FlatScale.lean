module
public import GridCounts.VisitRate
import Mathlib.Tactic

/-! # Units for a small slope at zero price

For oracle/notes/ratio-one-general.md, §3, Lemma 2(ii). An interval
of natural length R becomes one unit. The number of grid sites per
unit is multiplied by R. The count normalization is multiplied by √R.
-/

open Real Filter Asymptotics
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem flat_growth {T L : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hl : Tendsto L atTop atTop) (ht : ∀ᶠ n in atTop, 0 < T n)
    (hs : (fun n => L n ^ ((4:ℝ)/5) * log (L n)) =o[atTop] T) :
    (fun n => (L n*R)^((4:ℝ)/5) * log (L n*R)) =o[atTop] (fun n => T n * √R) := by
  have hr := zero_lt_one.trans_le hR
  apply IsBigO.trans_isLittleO _ (hs.trans_isBigO (isBigO_iff.mpr ⟨1,?_⟩))
  · refine isBigO_iff.mpr ⟨2*R^((4:ℝ)/5),?_⟩
    filter_upwards [hl.eventually_ge_atTop R] with n hn
    have hp := hr.trans_le hn
    have hl' := log_nonneg (hR.trans hn)
    have hlr := log_nonneg (one_le_mul_of_one_le_of_one_le (hR.trans hn) hR)
    rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity),
      mul_rpow hp.le hr.le,log_mul hp.ne' hr.ne']
    have he := Real.log_le_log hr hn
    calc
      _ ≤ L n ^ ((4:ℝ)/5)*R^((4:ℝ)/5) * (log (L n) + log (L n)) := by gcongr
      _ = _ := by ring
  · filter_upwards [ht] with n hn
    rw [one_mul,norm_of_nonneg hn.le,norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right hn.le (by simpa using sqrt_le_sqrt hR)

def flatLength (δ : ℝ) := δ^(-(2:ℝ)/3)

theorem flat_units {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    1 ≤ flatLength δ ∧ δ*flatLength δ*√(flatLength δ) = 1 ∧
      (flatLength δ)^((1:ℝ)/5) / flatLength δ = δ^((8:ℝ)/15) := by
  unfold flatLength
  refine ⟨one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num),?_,?_⟩
  · rw [sqrt_eq_rpow,← Real.rpow_mul hd.le,mul_assoc,← Real.rpow_add hd]
    rw [show -(2:ℝ)/3 + -2/3*(1/2) = -1 by norm_num,rpow_neg_one,mul_inv_cancel₀ hd.ne']
  · rw [← Real.rpow_mul hd.le,← Real.rpow_sub hd]
    norm_num

theorem flat_width {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (c : ℝ) :
    c*R^((3:ℝ)/5)*L^(-(2:ℝ)/5) = R*(c*(L*R)^(-(2:ℝ)/5)) := by
  rw [mul_rpow hL.le hR.le,show (3:ℝ)/5 = 1+(-2/5) by norm_num,Real.rpow_add hR,rpow_one]
  ring

end OracleCount.GridCone
