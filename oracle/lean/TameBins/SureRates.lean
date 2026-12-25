module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Powers of the sample size, logarithms and exponentials

The comparisons that make probabilities of failure summable: all of them are at most a constant
divided by `n ^ 2`.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure

theorem summable_sq (C : ℝ) : Summable fun n : ℕ => C / (n : ℝ) ^ 2 := by
  simpa [div_eq_mul_inv] using ((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two).mul_left C

/-- A power of the logarithm is small against a power of `n`. -/
theorem log_pow_le (k : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ k ≤ c * (n : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hn h1
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h3 := Real.log_nonneg h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hn
  exact hn

/-- An exponential of a power of `n` is less than each power. -/
theorem exp_pow_le (k : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(c * (n : ℝ) ^ a)) ≤ 1 / (n : ℝ) ^ k := by
  filter_upwards [log_pow_le 1 ha (show 0 < c / (k + 1) by positivity), eventually_ge_atTop 1]
    with n hn h1
  have h2 : (0 : ℝ) < n := by exact_mod_cast h1
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast h1)
  rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hn
  rw [one_div, ← Real.exp_log (pow_pos h2 k), ← Real.exp_neg, Real.log_pow]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The number of changes `√n log n` has the probability `exp (-(log n) ^ 2)`. -/
theorem exp_log_sq (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    Real.exp (-((√n * Real.log n) ^ 2 / n)) ≤ 1 / (n : ℝ) ^ k := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop k, eventually_ge_atTop 1] with n hn h1
  have h2 : (0 : ℝ) < n := by exact_mod_cast h1
  have hn : (k : ℝ) ≤ Real.log n := hn
  rw [mul_pow, Real.sq_sqrt h2.le, mul_div_cancel_left₀ _ h2.ne', one_div,
    ← Real.exp_log (pow_pos h2 k), ← Real.exp_neg, Real.log_pow]
  exact Real.exp_le_exp.2 (by nlinarith [k.cast_nonneg (α := ℝ)])

/-- The distance from which on all guards hold. -/
def reach (n : ℕ) : ℕ := ⌈40 * Real.log n⌉₊

theorem reach_le {n : ℕ} (hn : 1 ≤ n) : (reach n : ℝ) ≤ 40 * Real.log n + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))).le

theorem reach_top : Tendsto reach atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num))

theorem reach_pow {n : ℕ} (hn : 1 ≤ n) : (9 / 10 : ℝ) ^ reach n ≤ 1 / (n : ℝ) ^ 4 := by
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : Real.log (9 / 10) ≤ -(1 / 10) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 10 by norm_num); linarith
  have h4 := Nat.le_ceil (40 * Real.log n)
  rw [← Real.exp_log (show (0 : ℝ) < 9 / 10 by norm_num), ← Real.exp_natCast_mul, one_div,
    ← Real.exp_log (pow_pos h2 4), ← Real.exp_neg, Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have h5 : (reach n : ℝ) * Real.log (9 / 10) ≤ reach n * -(1 / 10) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have h6 : 40 * Real.log n ≤ reach n := h4
  push_cast
  linarith

end TameBins.Sure
