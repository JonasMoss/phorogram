module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Binomial probabilities, and one ratio

`binom_max`: a binomial probability with `j` successes and `i` failures is at most `√(k/(ij))`,
whatever the chance of a success. `ratio_le` and `le_ratio` compare `((i-δ)/(i+δ))^i` with
`exp (-2δ)`.
-/

open Finset
noncomputable section
@[expose] public section
namespace TwoNormal

/-- The upper bound for the factorial in Stirling's formula. -/
theorem factorial_le_stirling {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul two_pos.le]
  field_simp

/-- Among all chances the number of successes is most probable for its own mean. -/
theorem binom_mode {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q ^ j * (1 - q) ^ i ≤ (j : ℝ) ^ j * (i : ℝ) ^ i / ((i : ℝ) + j) ^ (i + j) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have key {x c : ℝ} {n : ℕ} (hn : (0 : ℝ) < n) (hx : 0 ≤ x) (hc : 0 < c) :
      (x * c / n) ^ n ≤ Real.exp (x * c - n) := by
    have h : x * c / n ≤ Real.exp (x * c / n - 1) := by
      linarith [Real.add_one_le_exp (x * c / n - 1)]
    refine (pow_le_pow_left₀ (by positivity) h n).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have hs : (0 : ℝ) < i + j := by positivity
  have h2 := mul_le_mul (key hj' h0 hs) (key hi' (sub_nonneg.2 h1) hs)
    (by have := sub_nonneg.2 h1; positivity) (Real.exp_pos _).le
  rw [← Real.exp_add, show q * ((i : ℝ) + j) - j + ((1 - q) * (i + j) - i) = 0 by ring,
    Real.exp_zero, div_pow, div_pow, mul_pow, mul_pow] at h2
  rw [le_div_iff₀ (by positivity), pow_add]
  rw [div_mul_div_comm, div_le_one (by positivity)] at h2
  refine le_trans (le_of_eq ?_) h2
  ring

/-- **A bound for all binomial probabilities.** -/
theorem binom_max {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ((i + j).choose j : ℝ) * (q ^ j * (1 - q) ^ i) ≤ √(((i : ℝ) + j) / (i * j)) := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  refine (mul_le_mul_of_nonneg_left (binom_mode hi hj h0 h1) (Nat.cast_nonneg _)).trans ?_
  have e : ((i + j).choose j : ℝ) = (i + j).factorial / (j.factorial * i.factorial) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left j i), Nat.add_sub_cancel]
  have a := factorial_le_stirling (Nat.add_pos_left hi j)
  have b := Stirling.le_factorial_stirling i
  have c := Stirling.le_factorial_stirling j
  have he := Real.exp_pos 1
  have fi : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have fj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  push_cast at a
  have hbc := mul_le_mul c b (by positivity) fj.le
  have hs2 : √(2 * Real.pi * j) * √(2 * Real.pi * i) = 2 * Real.pi * √(i * j) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * j * (2 * Real.pi * i) =
      (2 * Real.pi) ^ 2 * (i * j) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have h2 : 2 * Real.pi * √(i * j) * ((j / Real.exp 1) ^ j * (i / Real.exp 1) ^ i) ≤
      j.factorial * i.factorial := by
    rw [← hs2]; linarith
  rw [e, div_mul_div_comm, div_le_iff₀ (by positivity), Real.sqrt_div (by positivity)]
  have hij : 0 < √((i : ℝ) * j) := by positivity
  calc ((i + j).factorial : ℝ) * ((j : ℝ) ^ j * (i : ℝ) ^ i)
      ≤ Real.exp 1 * √((i : ℝ) + j) * (((i : ℝ) + j) / Real.exp 1) ^ (i + j) *
        ((j : ℝ) ^ j * (i : ℝ) ^ i) := by gcongr
    _ = Real.exp 1 * √((i : ℝ) + j) * ((i : ℝ) + j) ^ (i + j) *
        ((j / Real.exp 1) ^ j * (i / Real.exp 1) ^ i) := by
        simp only [div_pow, pow_add]; field_simp
    _ ≤ 2 * Real.pi * √((i : ℝ) + j) * ((i : ℝ) + j) ^ (i + j) *
        ((j / Real.exp 1) ^ j * (i / Real.exp 1) ^ i) := by
        have : Real.exp 1 ≤ 2 * Real.pi := by
          linarith [Real.exp_one_lt_three, Real.two_le_pi]
        gcongr
    _ = √((i : ℝ) + j) / √(i * j) * (2 * Real.pi * √(i * j) *
        ((j / Real.exp 1) ^ j * (i / Real.exp 1) ^ i)) * ((i : ℝ) + j) ^ (i + j) := by
        field_simp
    _ ≤ √((i : ℝ) + j) / √(i * j) * (j.factorial * i.factorial) * ((i : ℝ) + j) ^ (i + j) := by
        gcongr
    _ = _ := by ring

/-! ### The ratio -/

/-- `2x ≤ log ((1+x)/(1-x)) ≤ 2x/(1-x²)`. -/
theorem log_ratio {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x ^ 2) := by
  have h2 : 0 < 1 - x := sub_pos.2 h1
  have h3 : 0 < 1 + x := by linarith
  constructor
  · have h := Real.le_log_one_add_of_nonneg (x := 2 * x / (1 - x)) (by positivity)
    rw [show 1 + 2 * x / (1 - x) = (1 + x) / (1 - x) by field_simp; ring] at h
    refine le_trans (le_of_eq ?_) h
    field_simp; ring
  · have h : 1 ≤ (1 + x) / (1 - x) := (one_le_div h2).2 (by linarith)
    have h4 := Real.self_le_sinh_iff.2 (Real.log_nonneg h)
    rw [Real.sinh_log (by positivity)] at h4
    refine h4.trans_eq ?_
    have : 1 - x ^ 2 ≠ 0 := by nlinarith
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring] at *
    field_simp; ring

/-- `((i-δ)/(i+δ))^i` as an exponential. -/
theorem ratio_exp {i : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hi : δ < i) : (((i : ℝ) - δ) / (i + δ)) ^ i =
    Real.exp (-(i * Real.log ((1 + δ / i) / (1 - δ / i)))) := by
  have hi0 : (0 : ℝ) < i := hδ.trans_lt hi
  have h1 : 0 < (i : ℝ) - δ := sub_pos.2 hi
  rw [← mul_neg, ← Real.log_inv, Real.exp_natCast_mul, Real.exp_log]
  · congr 1; field_simp
  · rw [inv_div]
    have : 0 < 1 - δ / i := sub_pos.2 ((div_lt_one hi0).2 hi)
    positivity

/-- **The upper bound.** -/
theorem ratio_le {i : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hi : δ ≤ i) (h0 : 0 < i) :
    (((i : ℝ) - δ) / (i + δ)) ^ i ≤ Real.exp (-(2 * δ)) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast h0
  rcases hi.eq_or_lt with h | h
  · rw [← h, sub_self, zero_div, zero_pow h0.ne']; positivity
  · rw [ratio_exp hδ h, Real.exp_le_exp, neg_le_neg_iff]
    have := (log_ratio (x := δ / i) (by positivity) ((div_lt_one hi0).2 h)).1
    calc 2 * δ = i * (2 * (δ / i)) := by field_simp
      _ ≤ _ := by gcongr

/-- **The lower bound.** -/
theorem le_ratio {i : ℕ} {δ z : ℝ} (hδ : 0 ≤ δ) (h0 : 0 < i) (hz : δ / i ≤ z) (hz1 : z < 1) :
    Real.exp (-(2 * δ / (1 - z ^ 2))) ≤ (((i : ℝ) - δ) / (i + δ)) ^ i := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast h0
  have hx : 0 ≤ δ / i := by positivity
  have h : δ / i < 1 := hz.trans_lt hz1
  rw [ratio_exp hδ ((div_lt_one hi0).1 h), Real.exp_le_exp, neg_le_neg_iff]
  have h2 : 0 < 1 - z ^ 2 := by nlinarith [hx.trans hz]
  have h3 : 1 - z ^ 2 ≤ 1 - (δ / i) ^ 2 := by gcongr
  calc (i : ℝ) * Real.log ((1 + δ / i) / (1 - δ / i)) ≤ i * (2 * (δ / i) / (1 - (δ / i) ^ 2)) := by
        gcongr; exact (log_ratio hx h).2
    _ ≤ i * (2 * (δ / i) / (1 - z ^ 2)) := by gcongr
    _ = _ := by field_simp

end TwoNormal
