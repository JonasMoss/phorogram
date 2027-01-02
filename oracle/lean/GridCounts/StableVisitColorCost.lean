module
public import GridCounts.StableVisitPartnerRate
import Mathlib.Tactic

/-! # The cost of reserving a color for the anchors

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Give half of the allowed exponent to keeping marked sites away from
the reserved color, then choose the anchor density for the other half.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_color_cost {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) :
    ∃ n : ℕ, 0 < n ∧ ∃ δ > (0:ℝ), ∀ {t : ℝ} {a b : ℕ}, 0 < t →
      (a:ℝ) ≤ δ*t → (b:ℝ) ≤ C*t →
      Real.exp (-(ρ*t)) ≤ (1/((n:ℝ)+1))^a * ((n:ℝ)/((n:ℝ)+1))^b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C/ρ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨n,Nat.cast_pos.mp hn',ρ/(2*n),by positivity,?_⟩
  intro t a b ht ha hb
  have h₁ : -(n:ℝ) ≤ log (1/((n:ℝ)+1)) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [one_div,inv_inv]
    linarith
  have h₂ : -(1/(n:ℝ)) ≤ log ((n:ℝ)/((n:ℝ)+1)) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div,add_div,div_self hn'.ne']
    linarith
  have h₃ : (a:ℝ)*n ≤ ρ*t/2 := by
    refine (mul_le_mul_of_nonneg_right ha hn'.le).trans_eq ?_
    field_simp
  have h₄ : (b:ℝ)*(1/n) ≤ ρ*t/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn']
    linarith only [hb,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hρ).mp hn).le ht.le]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,log_mul (by positivity) (by positivity),log_pow,log_pow]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b)]

end OracleCount.GridCone
