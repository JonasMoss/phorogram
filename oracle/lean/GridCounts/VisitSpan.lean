module
public import GridCounts.VisitSubblocks
import Mathlib.Tactic

/-! # The endpoint fluctuation of a short run

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The factor
(41/40)^(2j) for the normalized endpoint fluctuation and (4/3)^j
for the local tube estimate are absorbed by the decrease in the
span of the run.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_choose_depth {d J : ℕ} {x : ℝ} (hl : width (d+J) < x) (hu : x ≤ width d) :
    ∃ j ≤ J, width (d+j)/2 ≤ x ∧ x ≤ width (d+j) := by
  have hex : ∃ i, width (d+i) < x := ⟨J,hl⟩
  have hm := Nat.find_min' hex hl
  have hh := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => by
    rw [h,Nat.add_zero] at hh
    exact hh.not_ge hu
  refine ⟨Nat.find hex - 1,by omega,?_,le_of_not_gt (Nat.find_min hex (by omega))⟩
  rw [width_succ,show d+(Nat.find hex-1)+1 = d+Nat.find hex by omega]
  linarith

def visitFactor (m M D E R β₀ : ℝ) :=
  1 + (36*M + (2*D^2+2*E^2)*R^3 + 2*β₀*R)/m

theorem visitFactor_ge {m M D E R β₀ : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hb : 0 ≤ β₀) : 1 ≤ visitFactor m M D E R β₀ :=
  le_add_of_nonneg_right (by positivity)

private theorem visit_decay {j J : ℕ} (hj : j ≤ J) :
    (41/40:ℝ)^(2*j) * (4/3:ℝ)^j * √((2:ℝ)^(J-j)) ≤ √((2:ℝ)^J) := by
  have h : ((41/40:ℝ)^2*(4/3))^2 ≤ 2 := by norm_num
  rw [pow_mul,← mul_pow]
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (by positivity),pow_right_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h j)
    (by positivity : 0 ≤ (2:ℝ)^(J-j))).trans_eq ?_
  rw [← pow_add,Nat.add_sub_of_le hj]

theorem visit_absorb {j J : ℕ} (hj : j ≤ J) {m M D E R β₀ U W : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hR : 0 ≤ R) (hb : 0 ≤ β₀) (hU : 0 ≤ U) :
    let e := (M*(6*(41/40:ℝ)^j*W)^2+(2*D^2+2*E^2)*R^3+2*β₀*R)/m
    2*((1+e)*((4/3:ℝ)^j*U)*√((2:ℝ)^(J-j))) ≤
      2*visitFactor m M D E R β₀*(1+U*(1+W^2))*√((2:ℝ)^J) := by
  intro e
  let P := (41/40:ℝ)^(2*j)
  have hp : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hq : 1 ≤ P*(1+W^2) := one_le_mul_of_one_le_of_one_le hp (by nlinarith)
  have hF := visitFactor_ge (D := D) (E := E) hm hM hR hb
  have hf : 0 < visitFactor m M D E R β₀ := zero_lt_one.trans_le hF
  have he : 1+e ≤ visitFactor m M D E R β₀ * (P*(1+W^2)) := by
    unfold visitFactor e
    rw [add_mul 1 _ (P*_),one_mul,div_mul_eq_mul_div]
    refine add_le_add hq (div_le_div_of_nonneg_right ?_ hm.le)
    rw [add_mul _ _ (P*_),add_mul _ _ (P*_)]
    refine add_le_add (add_le_add ?_ (le_mul_of_one_le_right (by positivity) hq))
      (le_mul_of_one_le_right (by positivity) hq)
    unfold P
    rw [mul_comm 2 j,pow_mul]
    nlinarith only [mul_nonneg hM (sq_nonneg ((41/40:ℝ)^j))]
  calc
    _ ≤ 2*((visitFactor m M D E R β₀ * (P*(1+W^2)))*((4/3:ℝ)^j*U)*√((2:ℝ)^(J-j))) := by
      gcongr
    _ = 2*visitFactor m M D E R β₀*(U*(1+W^2)) *
        (P*(4/3:ℝ)^j*√((2:ℝ)^(J-j))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity)) (visit_decay hj) (by unfold P; positivity) (by positivity)

end OracleCount.GridCone
