module
public import GridCounts.WindowWeight
import Mathlib.Tactic

/-! # Transition bounds uniform in the dyadic level

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Take x=cYw with
Y ≥ 1 and L w² √w = 1. The logarithm in the harmonic sum grows with
Y, but its contribution still admits an upper bound linear in Y.
-/

open Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {L C D t a x B c Y w : ℝ}

private theorem level_log (hL : 1 ≤ L) (hw : 0 < w) (hw1 : w ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y) :
    √(c*Y*w)*(1+log (L*(c*Y*w))) ≤ √w*(3+log L)*Y := by
  have hpL := zero_lt_one.trans_le hL
  have hpY := zero_lt_one.trans_le hY
  have hl : c*Y*w ≤ Y := (mul_le_of_le_one_right (by positivity) hw1).trans
    (mul_le_of_le_one_left hpY.le hc1)
  have hlog := log_le_log (by positivity : 0 < L*(c*Y*w))
    (mul_le_mul_of_nonneg_left hl hpL.le)
  rw [log_mul hpL.ne' hpY.ne'] at hlog
  have hylog : log Y ≤ 2*√Y := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hpY)
    rw [log_sqrt hpY.le] at h
    linarith
  have hlg := log_nonneg hL
  have hsy : √Y ≤ Y := (sqrt_le_iff).mpr ⟨hpY.le, by nlinarith⟩
  have hroot : √(c*Y*w) ≤ √w*√Y := by
    rw [sqrt_mul (by positivity : 0 ≤ c*Y),mul_comm (√(c*Y))]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_of_le_one_left hpY.le hc1))
      (sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (show 1+log (L*(c*Y*w)) ≤ 1+log L + 2*√Y by
    linarith) (sqrt_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hroot (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  nlinarith only [hsy,mul_le_mul_of_nonneg_right hsy hlg,sq_sqrt hpY.le]

/-- The price is allowed to be as low as -B w³. At level Y the resulting
cost after weighting is at most linear in Y. The lattice cost vanishes
uniformly after division by Y if t L √w (3+log L) tends to zero. -/
theorem weighted_level_row (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ht : 0 ≤ t) (hw : 0 < w) (hw1 : w ≤ 1) (hscale : L*w^2*√w = 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hY : 1 ≤ Y) (hprice : D ≤ B*w^3)
    (ha : 0 < a) (hax : a ≤ c*Y*w) (hX : 1 ≤ L*(c*Y*w)) {P : ℕ → ℝ}
    (hP : ∀ j ∈ range ⌊L*(c*Y*w)⌋₊, P (j+1) ≤ transitionBound C D t a (((j+1:ℕ):ℝ)/L)) :
    ∑ j ∈ range ⌊L*(c*Y*w)⌋₊, P (j+1) / √(((j+1:ℕ):ℝ)/L) ≤
      C * (2*(c*Y)^2*√(c*Y) + 4*√B*(c*Y) + t*L*√w*(3+log L)*Y) / √a := by
  have hpL := zero_lt_one.trans_le hL
  have hpY := zero_lt_one.trans_le hY
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (hD.trans hprice) (by positivity)
  refine (weighted_transition_row hpL hC hD ht ha hax hX hP).trans ?_
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hC
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [Real.sqrt_mul (by positivity : 0 ≤ c*Y)]
    exact le_of_eq (by linear_combination 2*(c*Y)^2*√(c*Y) * hscale)
  · refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hprice)
      (by positivity : 0 ≤ 4*L*(c*Y*w))).trans ?_
    rw [Real.sqrt_mul hB,show w^3 = w^2*w by ring,Real.sqrt_mul (sq_nonneg _),sqrt_sq hw.le]
    exact le_of_eq (by linear_combination 4*√B*(c*Y) * hscale)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (level_log hL hw hw1 hc hc1 hY)
      (mul_nonneg ht hpL.le)

end OracleCount.GridCone
