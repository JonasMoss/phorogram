module
public import Patterns.EqualPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Explicit separation for thirds

See oracle/notes/split-patterns.md, §4.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Equal
open MeasureTheory ProbabilityTheory Filter Set Real HaarRisk
open scoped NNReal Topology

open Template
variable {Q : Pattern} {P : ℝ → ℝ}

theorem excess_three (hk : Q.k = 3) {b : ℝ} (hb : 0 ≤ b) :
    excess Q b = 2 * exp (-b/2) := by
  rw [balance,saving_three Q hk hb,psi,hk]
  norm_num
  ring

private theorem small : exp (-8/27) > 0.7431 := by
  have he := Real.exp_bound (x := -8/27) (by norm_num) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith [(abs_le.mp he).1]

private theorem medium : exp (-2/27) < 0.9287 := by
  rw [neg_div,Real.exp_neg,inv_eq_one_div]
  apply (div_lt_iff₀ (exp_pos _)).mpr
  linarith [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2/27 by norm_num)]

private theorem large : exp (-2) < 0.1354 := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_lt_iff₀ (exp_pos _)).mpr
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem third_best (hu : Uniform Q) (hp : Profile (base Q) P) (hk : Q.k = 3) :
    P (log 2) < 0.794 := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have he := cost_upper hu h2
  have ht : price Q 2 = 16/27 := by norm_num [price,B,hk]
  rw [ht,saving_three Q hk (by norm_num),psi,B,show (-(16/27:ℝ))/2 = -8/27 by norm_num] at he
  exact lt_of_le_of_lt (phase_upper hu hp h2) (by linarith only [he,small])

private theorem third_tail (hk : Q.k = 3) (t : ℝ) (hb : Q.k ≤ B t) :
    excess Q (price Q (t*Q.k)) ≤ ((Q.k:ℝ)-1)*(1/10000) := by
  have he : price Q (t*Q.k) = 24*B t := by
    rw [price,mul_div_cancel_right₀ _ (kpos Q).ne',hk]
    norm_num [B]
    ring
  rw [hk] at hb
  norm_num at hb
  rw [he,excess_three hk (by linarith),hk,neg_div,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos _)).mpr
  have hl : (10000:ℝ) ≤ exp (24*B t/2) := by
    have hf := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 36 by norm_num) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at hf
    exact le_trans (by linarith) (exp_le_exp.mpr (show 36 ≤ 24*B t/2 by linarith))
  norm_num
  linarith

theorem third_worst (hu : Uniform Q) (hp : Profile (base Q) P) (hk : Q.k = 3) :
    0.835 < P (log (54^(1/3:ℝ))) := by
  let h := (54:ℝ)^(1/3:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have he : h^3 = 54 := by
    unfold h
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hl : h < 3.78 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [he]; norm_num)
  have hb : Q.k ≤ B h := by rw [B,he,hk]; norm_num
  have ht : price Q h = 4 := by norm_num [price,B,hk,div_pow,he]
  have ht' : price Q (h/Q.k) = 4/27 := by norm_num [price,B,hk,div_pow,he]
  have h1 := step_lower hu hh
  have h2 := step_lower hu (div_pos hh (kpos Q))
  have h3 := noise_lower Q (div_pos (div_pos hh (kpos Q)) (kpos Q))
  rw [ht,excess_three hk (by norm_num),show (-4:ℝ)/2 = -2 by norm_num] at h1
  rw [ht',excess_three hk (by norm_num),show (-(4/27:ℝ))/2 = -2/27 by norm_num] at h2
  norm_num only [hk,Nat.cast_ofNat] at h1 h2 h3
  refine lt_of_lt_of_le ?_ (phase_lower_of hu hp hh (by norm_num) hb (third_tail hk))
  rw [lt_div_iff₀ hh]
  linarith only [h1,h2,h3,hl,medium,large]

#print axioms third_best
#print axioms third_worst

end OracleCount.Patterns.Equal
