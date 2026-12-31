module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # The last visit scale and the sample count rate

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). For bounded
natural length, the logarithm of the number of grid cells costs at
most a constant times λ^(1/5). The same order controls the root
mean square after summation over dyadic widths.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_last_scale {w : ℝ} (h : 0 < w) (S : ℝ) :
    ∃ K : ℕ, S ≤ (2:ℝ)^K*w ∧ ∀ j < K, (2:ℝ)^j*w < S := by
  have hex : ∃ K : ℕ, S ≤ (2:ℝ)^K*w := by
    obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (S/w) (by norm_num : (1:ℝ) < 2)
    exact ⟨K,(div_lt_iff₀ h).mp hK |>.le⟩
  exact ⟨Nat.find hex,Nat.find_spec hex,fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩

theorem visit_rate {R c A H : ℝ} (hR : 1 ≤ R) (hc : 0 < c)
    (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, 1 ≤ N → (N:ℝ)/L ≤ R →
      A*(1+16*H/(c*L^(-(2:ℝ)/5))+(log (N:ℝ))^2) ≤ (B*L^((1:ℝ)/5))^2 := by
  let K := R^((1:ℝ)/5)/(1/5)
  have hb : 0 ≤ A*(1+16*H/c+K^2) := by positivity
  refine ⟨√(A*(1+16*H/c+K^2)),sqrt_nonneg _,?_⟩
  intro L hL N hN hS
  have hp := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le hR
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hlog : log (N:ℝ) ≤ K*L^((1:ℝ)/5) := by
    apply le_trans (Real.log_le_log (zero_lt_one.trans_le hn) ((div_le_iff₀ hp).mp hS))
    refine (log_le_rpow_div (by positivity) (by norm_num : (0:ℝ) < 1/5)).trans_eq ?_
    rw [mul_rpow hr.le hp.le,div_mul_eq_mul_div]
  have hsq : (log (N:ℝ))^2 ≤ K^2*(L^((1:ℝ)/5))^2 :=
    (pow_le_pow_left₀ (log_nonneg hn) hlog 2).trans_eq (mul_pow _ _ _)
  have hscale : 1 ≤ (L^((1:ℝ)/5))^2 :=
    one_le_pow₀ (one_le_rpow hL (by norm_num))
  have he : 16*H/(c*L^(-(2:ℝ)/5)) = (16*H/c)*(L^((1:ℝ)/5))^2 := by
    rw [← rpow_mul_natCast hp.le,show (1:ℝ)/5*↑(2:ℕ) = 2/5 by norm_num,
      neg_div,rpow_neg hp.le,← div_div,div_inv_eq_mul]
  rw [he,mul_pow,sq_sqrt hb,mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add hscale le_rfl) hsq

end OracleCount.GridCone
