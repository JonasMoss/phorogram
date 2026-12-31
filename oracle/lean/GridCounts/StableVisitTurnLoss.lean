module
public import GridCounts.StableCrossBound
import Mathlib.Tactic

/-! # Cost of crossing at a nonzero price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Bound both deficits from the split thresholds. The cross term is
increasing on the positive quadrant, so truncate one turn at its
threshold before applying the bound on the other turn.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_turn_square {A B x D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : (A+B)/2-D ≤ x) :
    -(A*D) ≤ A/(A+B)*(x^2-((A+B)/2)^2) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),neg_mul,mul_assoc,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ hA.le
  linarith only [sq_nonneg (x-(A+B)/2),mul_le_mul_of_nonneg_left hx
    (show 0 ≤ A+B by positivity)]

theorem visit_turn_loss {A B C x y z : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hf : splitGain A B x ≤ z)
    (hg : splitGain B C y ≤ z) : -(2*((A+C)/B)*z) ≤ crossGain A B C x y := by
  let X := (A+B)/2
  let Y := (B+C)/2
  let D := 2*z/(A*B)
  let E := 2*z/(B*C)
  have hd : X-D ≤ x := by
    rw [sub_le_comm]
    exact (le_div_iff₀' (by positivity)).mpr (splitGain_deficit hA hB hx hz hf)
  have he : Y-E ≤ y := by
    rw [sub_le_comm]
    exact (le_div_iff₀' (by positivity)).mpr (splitGain_deficit hB hC hy hz hg)
  have h₁ := visit_turn_square hA hB hd
  have h₂ := visit_turn_square hC hB (by rw [add_comm C B]; exact he : (C+B)/2-E ≤ y)
  rw [add_comm C B] at h₂
  have h₃ : X*Y-D*Y-X*E ≤ x*y := by
    have hm : X-D ≤ min X x := le_min (sub_le_self _ (by unfold D; positivity)) hd
    have ht : 0 ≤ min X x := le_min (by unfold X; positivity) hx
    have hh := (mul_le_mul_of_nonneg_left he ht).trans
      (mul_le_mul_of_nonneg_right (min_le_right X x) hy)
    linarith only [hh,mul_le_mul_of_nonneg_right hm (show 0 ≤ Y by unfold Y; positivity),
      mul_le_mul_of_nonneg_right (min_le_left X x) (show 0 ≤ E by unfold E; positivity)]
  have h₄ : A/(A+B)*X^2+2*X*Y+C/(B+C)*Y^2 = (A+B+C)*(A+2*B+C)/4 := by
    unfold X Y
    field_simp
    ring
  have h₅ : -(2*((A+C)/B)*z) = A*C*(-D-E) := by
    unfold D E
    field_simp
    ring
  unfold crossGain
  rw [h₅,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [X,Y] at h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

end OracleCount.GridCone
