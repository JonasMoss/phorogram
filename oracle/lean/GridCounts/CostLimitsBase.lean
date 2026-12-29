module
public import GridCounts.CostError
import Mathlib.Tactic

/-! # Scaled window errors under the two pilot conditions

For oracle/notes/ratio-one-general.md, §5, (5.1), Steps 3a and 3b.
The unpriced comparison admits the stronger scaling in Theorem 1.
In Theorem 2 the indicator of a nonzero price is bounded uniformly,
including for a sequence of prices.
-/

open Real Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {L u ω : ℕ → ℝ}

private theorem scaled_step_rate {q r : ℝ} (β : ℕ → ℝ)
    (hL : ∀ᶠ n in atTop, 1 ≤ L n) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hq : Tendsto (fun n => L n ^ q * u n) atTop (𝓝 0))
    (hr : Tendsto (fun n => L n ^ r * ω n) atTop (𝓝 0))
    (hrq : r ≤ q) (hsq : r+6/5 ≤ q*2)
    (hβ : ∀ n, β n = 0 ∨ r+1/10 ≤ q) :
    Tendsto (fun n => L n ^ r * stepRate (L n) (β n) (u n) (ω n)) atTop (𝓝 0) := by
  have hv := (hq.const_mul 2).add (hq.pow 2)
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hv
  have hrest : Tendsto (fun n => L n ^ r *
      (u n * (1 + if β n = 0 then 0 else L n ^ ((1:ℝ)/10)) +
        L n ^ ((6:ℝ)/5) * (u n)^2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hv
    · filter_upwards [hL,hu] with n hl hn
      have := zero_lt_one.trans_le hl
      split <;> positivity
    filter_upwards [hL,hu] with n hl hn
    have h := zero_lt_one.trans_le hl
    have hi : L n ^ r * (if β n = 0 then 0 else L n^((1:ℝ)/10)) ≤ L n ^ q := by
      rcases hβ n with he | hp
      · rw [ite_eq_left he,mul_zero]
        positivity
      split
      · rw [mul_zero]
        positivity
      rw [← Real.rpow_add h]
      exact Real.rpow_le_rpow_of_exponent_le hl hp
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm, mul_add,mul_one,show 2 * (L n ^ q * u n) = u n*(L n ^ q+L n ^ q) by ring]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (Real.rpow_le_rpow_of_exponent_le hl hrq) hi) hn
    rw [← mul_assoc,← Real.rpow_add h,mul_pow,← Real.rpow_mul_natCast h.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hl (by simpa using hsq)) (sq_nonneg _)
  unfold stepRate
  simp_rw [add_assoc (ω _),mul_add (L _ ^ r) (ω _)]
  simpa only [add_zero] using hr.add hrest

theorem stepRate_one_limit (hL : ∀ᶠ n in atTop, 1 ≤ L n)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hlog : Tendsto (fun n => L n ^ ((17:ℝ)/5) * u n) atTop (𝓝 0))
    (hω : Tendsto (fun n => L n ^ ((17:ℝ)/5) * ω n) atTop (𝓝 0)) :
    Tendsto (fun n => L n ^ ((17:ℝ)/5) * stepRate (L n) 0 (u n) (ω n)) atTop (𝓝 0) :=
  scaled_step_rate (fun _ => 0) hL hu hlog hω le_rfl (by norm_num) (fun _ => .inl rfl)

theorem stepRate_two_limit (hL : ∀ᶠ n in atTop, 1 ≤ L n)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hlog : Tendsto (fun n => L n ^ ((11:ℝ)/10) * u n) atTop (𝓝 0))
    (hω : Tendsto (fun n => L n * ω n) atTop (𝓝 0)) (β : ℕ → ℝ) :
    Tendsto (fun n => L n * stepRate (L n) (β n) (u n) (ω n)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => L n ^ (1:ℝ) * ω n) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using hω
  simpa only [Real.rpow_one] using scaled_step_rate β hL hu hlog hr
    (by norm_num) (by norm_num) (fun _ => .inr (by norm_num))

end OracleCount.GridCone
