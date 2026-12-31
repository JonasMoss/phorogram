module
public import GridCounts.StableVisitFlipMoment
import Mathlib.Tactic

/-! # Coupling one pair of exchange decisions

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Match the common mass of the two Bernoulli laws at each bit. The
remaining mass pays for a disagreement, using the two quadratic
penalties on the full marginals. Zero mass requires no comparison.
-/

open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visit_bit_square {r p : ℝ} (hr : 0 ≤ r) (hp : r ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    r*x - p*x^2 ≤ r^2 + (2*p-1)^2 := by
  rcases le_total (1/4) p with h|h
  · linarith only [sq_nonneg (r-x/2),mul_le_mul_of_nonneg_right h (sq_nonneg x),
      sq_nonneg (2*p-1)]
  have hh : 1/4 ≤ (2*p-1)^2 := by
    nlinarith only [h,sq_nonneg (2*p-1/2)]
  linarith only [hh,sq_nonneg r,mul_nonneg hr (sq_nonneg (x-1/2)),
    mul_le_mul_of_nonneg_right hp (sq_nonneg x),hp,hp']

private theorem visit_bit_ordered {p q : ℝ} (hq : 0 ≤ q) (hp' : p ≤ 1) (hle : q ≤ p)
    (F G A B : Bool → ℝ)
    (h : ∀ i j : Bool, 0 < (if i then p else 1-p) → 0 < (if j then q else 1-q) →
      F i + G j ≤ (if i = j then 0 else A i + B j) - (A i)^2 - (B j)^2) :
    p*F true + (1-p)*F false + (q*G true + (1-q)*G false) ≤
      2*((2*p-1)^2+(2*q-1)^2) := by
  have h₁ : q*(F true + G true) ≤ q*(0 - (A true)^2 - (B true)^2) := by
    rcases hq.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h true true (e.trans_le hle) e) hq
  have h₂ : (1-p)*(F false + G false) ≤ (1-p)*(0 - (A false)^2 - (B false)^2) := by
    rcases hp'.eq_or_lt with e|e
    · rw [e,sub_self,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (h false false (sub_pos.mpr e) (sub_pos.mpr (hle.trans_lt e))) (sub_nonneg.mpr hp')
  have hr := sub_nonneg.mpr hle
  have h₃ : (p-q)*(F true + G false) ≤
      (p-q)*(A true + B false - (A true)^2 - (B false)^2) := by
    rcases hle.eq_or_lt with e|e
    · rw [e,sub_self,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (h true false (hq.trans_lt e)
      (sub_pos.mpr (e.trans_le hp'))) hr
  have ha := visit_bit_square hr (sub_le_self p hq) hp' (A true)
  have hb := visit_bit_square hr (sub_le_sub_right hp' q) (sub_le_self 1 hq) (B false)
  linarith only [h₁,h₂,h₃,ha,hb,mul_nonneg hq (sq_nonneg (B true)),
    mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (A false)),sq_nonneg (p+q-1)]

theorem visit_bit_coupling {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F G A B : Bool → ℝ)
    (h : ∀ i j : Bool, 0 < (if i then p else 1-p) → 0 < (if j then q else 1-q) →
      F i + G j ≤ (if i = j then 0 else A i + B j) - (A i)^2 - (B j)^2) :
    p*F true + (1-p)*F false + (q*G true + (1-q)*G false) ≤
      2*((2*p-1)^2+(2*q-1)^2) := by
  rcases le_total q p with e|e
  · exact visit_bit_ordered hq hp' e F G A B h
  rw [add_comm,add_comm ((2*p-1)^2)]
  refine visit_bit_ordered hp hq' e G F B A ?_
  intro i j hi hj
  rw [add_comm,add_comm (B i),sub_right_comm]
  simpa only [eq_comm] using h j i hj hi

end OracleCount.GridCone
