module
public import GridCounts.JumpTie
import Mathlib.Tactic

/-! # Near ties on the small-mesh scale

For oracle/notes/ratio-one-general.md §1, hypothesis (J). If the
dimensionless price is at most b² times u³, the expected near-tie
count divided by t = u^(-1/5) is bounded by a constant times b.
-/

open Real MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem jump_tie_scale {t R A K b u h : ℝ} {k : ℕ}
    (ht : 1 ≤ t) (hR : 1 ≤ R) (hA : 0 < A) (hK : 0 < K) (hb : 0 < b) (hu : 0 < u)
    (hut : u * t^5 = 1) (hk : 0 < k) (hku : (k:ℝ)*u ≤ 2*R)
    (hh : 0 ≤ h) (hhb : h ≤ b^2*u^3) :
    (∫ p, jumpTies k hu (A/t) (K*h*u) p ∂lineLaw) ≤
      (48*R*exp 1*(A+1)*√(K*A))*b*t := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hc : (k:ℝ)+1 ≤ 3*R*t^5 := by
    have hkt := mul_le_mul_of_nonneg_right hku (pow_nonneg ht0.le 5)
    rw [mul_assoc,hut,mul_one] at hkt
    linarith [one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ ht (n := 5))]
  have hd : A/t/u+1 ≤ (A+1)*t^4 := by
    have hdu : A/t/u = A/t*t^5 := (div_eq_iff hu.ne').mpr
      (by rw [mul_assoc,mul_comm (t^5),hut,mul_one])
    rw [hdu,show A/t*t^5 = A*t^4 by field_simp]
    linarith [one_le_pow₀ ht (n := 4)]
  have hs : √(K*h*u*(A/t)) / √u ≤ √(K*A)*b/t^8 := by
    rw [← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = K*A*h/t := by field_simp
      _ ≤ K*A*(b^2*u^3)/t := by gcongr
      _ = _ := by
        rw [show u = 1/t^5 from (eq_div_iff (by positivity)).mpr hut]
        field_simp
  refine (jump_tie_mean (d := A/t) (ε := K*h*u) hk hu (by positivity) (by positivity)).trans ?_
  calc
    _ = ((k:ℝ)+1)*exp 1*16*(A/t/u+1)*(√(K*h*u*(A/t)) / √u) := by ring
    _ ≤ (3*R*t^5)*exp 1*16*((A+1)*t^4)*(√(K*A)*b/t^8) := by gcongr
    _ = _ := by field_simp; ring

end OracleCount.GridCone
