import PricedTree.Main
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The two bounds on the critical price in numbers

`critical_price` puts the critical price between the solutions of t - 1 - log t = 2 log k for k = 2
and k = 4. These are 3.69… and 5.47…, so the critical price lies between 3.69 and 5.48. -/

open Real
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 500
namespace OracleCount.SmallClaims

/-- t - 1 - log t increases for t ≥ 1. -/
theorem price_mono {s t : ℝ} (hs : 1 ≤ s) (h : s < t) : s - 1 - log s < t - 1 - log t := by
  have hs0 : 0 < s := by linarith
  have h1 := log_lt_sub_one_of_pos (div_pos (hs0.trans h) hs0) (by
    rw [Ne, div_eq_one_iff_eq hs0.ne']; exact h.ne')
  rw [log_div (hs0.trans h).ne' hs0.ne'] at h1
  have h2 : t/s - 1 ≤ t - s := by
    rw [div_sub_one hs0.ne', div_le_iff₀ hs0]; nlinarith
  linarith

theorem lt_of_price {s t : ℝ} (ht : 1 ≤ t) (h : s - 1 - log s < t - 1 - log t) : s < t ∨ s < 1 := by
  by_contra! hc
  rcases hc.1.eq_or_lt with e | e
  · rw [e] at h; exact lt_irrefl _ h
  · exact lt_asymm h (price_mono ht e)

theorem exp_hundredth (m : ℕ) : exp (m/100)^100 = exp 1^m := by
  rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; push_cast; ring

/-- 3.69 < t₂ < 3.70. -/
theorem price_two {t : ℝ} (ht : 1 < t) (h : t - 1 - log t = 2*log 2) : 3.69 < t ∧ t < 3.70 := by
  have e4 : 2*log 2 = log 4 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have a : (3.69:ℝ) - 1 - log 3.69 < 2*log 2 := by
    rw [e4, sub_lt_iff_lt_add, ← log_mul (by norm_num) (by norm_num), lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 100 (by norm_num) ?_
    rw [show (3.69:ℝ) - 1 = ((269:ℕ):ℝ)/100 by norm_num, exp_hundredth]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by norm_num)).trans (by norm_num)
  have b : 2*log 2 < (3.70:ℝ) - 1 - log 3.70 := by
    rw [e4, lt_sub_iff_add_lt, ← log_mul (by norm_num) (by norm_num), log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 100 (exp_pos _).le ?_
    rw [show (3.70:ℝ) - 1 = ((270:ℕ):ℝ)/100 by norm_num, exp_hundredth]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num))
  rw [← h] at a b
  exact ⟨(lt_of_price ht.le a).resolve_right (by norm_num),
    (lt_of_price (by norm_num) b).resolve_right (not_lt.2 ht.le)⟩

/-- 5.47 < t₄ < 5.48. -/
theorem price_four {t : ℝ} (ht : 1 < t) (h : t - 1 - log t = 2*log 4) : 5.47 < t ∧ t < 5.48 := by
  have e4 : 2*log 4 = log 16 := by rw [show (16:ℝ) = 4^2 by norm_num, log_pow]; norm_num
  have a : (5.47:ℝ) - 1 - log 5.47 < 2*log 4 := by
    rw [e4, sub_lt_iff_lt_add, ← log_mul (by norm_num) (by norm_num), lt_log_iff_exp_lt (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 100 (by norm_num) ?_
    rw [show (5.47:ℝ) - 1 = ((447:ℕ):ℝ)/100 by norm_num, exp_hundredth]
    exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by norm_num)).trans (by norm_num)
  have b : 2*log 4 < (5.48:ℝ) - 1 - log 5.48 := by
    rw [e4, lt_sub_iff_add_lt, ← log_mul (by norm_num) (by norm_num), log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 100 (exp_pos _).le ?_
    rw [show (5.48:ℝ) - 1 = ((448:ℕ):ℝ)/100 by norm_num, exp_hundredth]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num))
  rw [← h] at a b
  exact ⟨(lt_of_price ht.le a).resolve_right (by norm_num),
    (lt_of_price (by norm_num) b).resolve_right (not_lt.2 ht.le)⟩

/-- **The critical price in numbers.** The expected gain is bounded exactly at prices of at least a
number between 3.69 and 5.48. -/
theorem critical_between : 3.69 < PricedTree.critical ∧ PricedTree.critical < 5.48 := by
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := PricedTree.exists_price (c := 2*log 2) (by positivity)
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := PricedTree.exists_price (c := 2*log 4) (by positivity)
  obtain ⟨h1, h2, -⟩ := PricedTree.critical_price ha ha' hb hb'
  exact ⟨(price_two ha ha').1.trans_le h1, h2.trans_lt (price_four hb hb').2⟩

end OracleCount.SmallClaims
