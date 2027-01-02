module
public import GridCounts.StableCrossAlgebra
import Mathlib.Tactic

/-! # Heights at a crossing with no positive exchange gain

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
In the crossing quadratic the mixed term is nonnegative. Its first
square alone controls the first height offset, even at small overlap.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_turn_small {A B C x y D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : A+B ≤ D) (hr : B+C ≤ D)
    (hg : crossGain A B C x y ≤ 0) : A*B/(A+B)*x ≤ 2*D^2 := by
  have hd : 0 < D := (add_pos ha hb).trans_le hl
  have hu : (A+B+C)*(A+2*B+C) ≤ (2*D)*(2*D) :=
    mul_le_mul (by linarith only [hl,hr,hb]) (by linarith only [hl,hr])
      (by positivity) (by positivity)
  unfold crossGain at hg
  have h := nonpos_of_mul_nonpos_right hg (show 0 < A*C/(A+B+C) by positivity)
  have hs : (A/(A+B)*x)^2 ≤ D^2 := by
    rw [mul_pow]
    have hq : (A/(A+B))^2 ≤ A/(A+B) := by
      rw [pow_two]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith only [hb]))
    refine (mul_le_mul_of_nonneg_right hq (sq_nonneg x)).trans ?_
    linarith only [h,hu,show 0 ≤ 2*x*y by positivity,show 0 ≤ C/(B+C)*y^2 by positivity]
  have ht : A/(A+B)*x ≤ D := le_of_sq_le_sq hs hd.le
  rw [show A*B/(A+B)*x = B*(A/(A+B)*x) by ring]
  have hv := mul_le_mul (show B ≤ D by linarith only [ha,hl]) ht (by positivity) hd.le
  linarith only [hv,sq_nonneg D]

end OracleCount.GridCone
