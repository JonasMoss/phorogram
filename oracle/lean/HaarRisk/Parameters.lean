module

public import HaarRisk.Occupancy
public import Information.Floor
import Mathlib.Tactic

/-! Numeric choices for the positive gap at each finite information rate. -/
open Filter
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information

theorem parameters {A d B : ℝ} (hA : 0 < A) (hd : 0 < d) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → ∃ k s : ℝ,
      0 < k ∧ 0 < s ∧ s ≤ d ∧ k*s = c/(1+r)^5 ∧ A*s^(5/6:ℝ) = 4*k*s ∧
      B+k*s+4*(r+1)+1 ≤ occTime d*k := by
  have ht := occTime_pos hd
  let K := max (max A (A/d)) ((B+A+5)/occTime d)
  have hK : A ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK' := hA.trans_le hK
  have hKd : A/d ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKt : (B+A+5)/occTime d ≤ K := le_max_right _ _
  refine ⟨(A/4)^6/K^5, by positivity, fun r hr => ?_⟩
  let k := K*(1+r)
  have hKk : K ≤ k := le_mul_of_one_le_right hK'.le (by linarith)
  have hk := hK'.trans_le hKk
  let x := A/(4*k)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*k)).mpr (by linarith)
  have hxd : x ≤ d := by
    apply (div_le_iff₀ (by positivity : 0 < 4*k)).mpr
    nlinarith [(div_le_iff₀ hd).mp (hKd.trans hKk)]
  have hx6 : x^6 ≤ x := pow_le_of_le_one hx.le hx1 (by decide)
  refine ⟨k,x^6,hk,by positivity,hx6.trans hxd,?_,?_,?_⟩
  · unfold x k
    field_simp
  · rw [← Real.rpow_natCast_mul hx.le, show (↑(6:ℕ):ℝ)*(5/6) = ↑(5:ℕ) by norm_num,
      Real.rpow_natCast]
    unfold x
    field_simp
  · have hks : k*x^6 ≤ A := by
      have h1 := mul_le_mul_of_nonneg_left hx6 hk.le
      have h2 : k*x = A/4 := by unfold x; field_simp
      linarith
    have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hKt)
      (by positivity : 0 ≤ 1+r)
    unfold k at *
    nlinarith

theorem sqrt_absorb (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * Real.sqrt n ≤ Real.exp (widthScale n) := by
  filter_upwards [scale_top.eventually (eventually_ge_atTop (24 * |C|)),
    eventually_ge_atTop 1] with n hm hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 0 ≤ widthScale n := le_trans (by positivity) hm
  have he := Real.pow_div_factorial_le_exp _ hm' 4
  rw [show widthScale n ^ 4 = (n:ℝ) * widthScale n by rw [pow_succ, scale_cube]] at he
  norm_num [Nat.factorial] at he
  have hs : Real.sqrt n ≤ (n:ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (mul_le_mul (le_abs_self C) hs (Real.sqrt_nonneg _) (abs_nonneg _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

end OracleCount.HaarRisk
