module
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Choosing thresholds for visits to a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the same dyadic power to absorb the factor 2n in the oscillation
and visit estimates. Each group of ⌈1/z⌉ visits doubles the weight.
-/

open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem cell_scale {n J : ℕ} (hn : 0 < n) (hn' : (n:ℝ) ≤ 2^J) :
    ∃ r > (0:ℝ), ∃ z > (0:ℝ), ∃ P : ℕ, 0 < P ∧
      (P:ℝ) ≤ 3000*((J:ℝ)+1)^2*√n ∧ n*(2*exp (1-r)) ≤ (1/8:ℝ)^(2*J+2) ∧
      z*(8*(2*r+1)*√n) ≤ 1 ∧ 2*n ≤ (1/8:ℝ)^(2*J+2)*(1+z)^P := by
  let r := 20*((J:ℝ)+1)
  let B := 8*(2*r+1)*√n
  let z := 1/B
  let m := ⌈B⌉₊
  have hr : 0 < r := by unfold r; positivity
  have hB : 0 < B := by unfold B; positivity
  have hz : 0 < z := by unfold z; positivity
  have hm : B ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : 0 < m := Nat.cast_pos.mp (hB.trans_le hm)
  have hpow : (2:ℝ)*n*8^(2*J+2) ≤ 2^(8*(J+1)) := by
    calc
      _ ≤ (2:ℝ)*2^J*(2^3)^(2*J+2) := by
        rw [show (2:ℝ)^3 = 8 by norm_num]
        gcongr
      _ = 2^(J+1+3*(2*J+2)) := by rw [pow_add _ (J+1),pow_succ' (2:ℝ) J,pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨r,hr,z,hz,8*(J+1)*m,by positivity,?_,?_,?_,?_⟩
  · have hs := one_le_sqrt.mpr (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    have hceil : (m:ℝ) < B+1 := Nat.ceil_lt_add_one hB.le
    have h : (m:ℝ) ≤ 375*((J:ℝ)+1)*√n := by
      unfold B r at hceil
      nlinarith only [hceil,hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (sqrt_nonneg n)]
    push_cast
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*((J:ℝ)+1))).trans_eq ?_
    ring
  · rw [one_div,inv_pow,show 1-r = -(r-1) by ring,exp_neg,← mul_assoc,← div_eq_mul_inv,
      ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (n:ℝ)]
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine hpow.trans ((pow_le_pow_left₀ (by norm_num) h₂ _).trans ?_)
    rw [← exp_natCast_mul]
    apply exp_le_exp.mpr
    unfold r
    push_cast
    linarith
  · exact le_of_eq (div_mul_cancel₀ _ hB.ne')
  · have hd : 2 ≤ (1+z)^m := by
      have hmz : 1 ≤ (m:ℝ)*z := by
        unfold z
        rw [mul_one_div,le_div_iff₀ hB,one_mul]
        exact hm
      exact (show (2:ℝ) ≤ 1 + (m:ℝ)*z by linarith only [hmz]).trans
        (one_add_mul_le_pow (by linarith only [hz]) m)
    rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),Nat.mul_comm _ m,pow_mul]
    exact hpow.trans (pow_le_pow_left₀ (by norm_num) hd _)

end OracleCount.GridCone
