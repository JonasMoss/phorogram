module

public import RegularSecond.Modulus.Band

/-! # From a power-law error in risk to the refined upper constant in the formula

A band of height O((m₀^(1−α) + √(m₀ log m₀))/n) meets at most
m₀^(1−α/2+o(1)) unit cells. The logarithmic factor is absorbed into an
arbitrarily small positive power, including when α = 1/2. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Modulus

open LineFormula Formula
variable {α b W q ε κ : ℝ}

private theorem log_small (q : ℝ) (hk : 0 < κ) :
    ∀ᶠ b : ℝ in atTop, q * √(log b) ≤ b ^ κ := by
  have h := (isLittleO_log_rpow_atTop (show 0 < 2*κ by positivity)).bound
    (show 0 < 1 / (q^2+1) by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with b h hb
  have hb₀ : 0 < b := by linarith
  have hl := log_nonneg hb
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by positivity)] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hl,← rpow_natCast (b ^ κ),← rpow_mul hb₀.le]
  push_cast
  calc _ ≤ (q^2+1) * (1 / (q^2+1) * b^(2*κ)) := by gcongr; linarith
    _ = _ := by rw [mul_comm κ 2]; field_simp

private theorem radius (hu : α ≤ 1/2) (hb : 1 < b) (hW : 0 < W)
    (hK : 4*(W+1) ≤ b ^ κ) (hl : q * √(log b) ≤ b ^ κ)
    {n : ℕ} (hn : 0 < n) :
    (2 * (W * (b^(1-α)/n)) + 2 * (q * √(b * log b) / n)) * (2*b*n) ≤
      (b ^ (1-α/2+κ))^2 := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b ^ κ := by linarith
  have hx : √b ≤ b^(1-α) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hb.le (by linarith)
  have h₁ : q * √(b * log b) ≤ b^κ * b^(1-α) := by
    rw [sqrt_mul hb₀.le, mul_comm (√b), ← mul_assoc]
    gcongr
  have h₂ : W + b ^ κ ≤ (b ^ κ)^2 / 4 := by
    have h := mul_le_mul_of_nonneg_right hK (show 0 ≤ b^κ by positivity)
    nlinarith
  calc
    _ ≤ (2 * (W * (b^(1-α)/n)) + 2 * (b^κ * b^(1-α) / n)) * (2*b*n) := by gcongr
    _ = 4 * (W + b ^ κ) * b^(1-α) * b := by field_simp; ring
    _ ≤ 4 * ((b ^ κ)^2 / 4) * b^(1-α) * b := by gcongr
    _ = _ := by
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0), ← rpow_natCast, ← rpow_mul hb₀.le,
        ← rpow_add hb₀, ← rpow_add_one hb₀.ne', ← rpow_natCast, ← rpow_mul hb₀.le]
      congr 1
      push_cast
      ring

/-- Bound the level uniformly over bands whose baseline is an arbitrary real L.
Each index in S stands for the cell [i,i+1) of inverse widths. -/
theorem level (hu : α ≤ 1/2) (hW : 0 < W) (q : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ (n : ℕ), 0 < n → ∀ (S : Finset ℕ) (L : ℝ),
      (∀ i ∈ S, ∃ x R : ℝ, (i:ℝ) ≤ x ∧ x < i+1 ∧ |x-b| ≤ b/2 ∧
        |R - smooth b n x| ≤ W * (b^(1-α)/n) ∧ L ≤ R ∧ R ≤ L + 2 * (q * √(b * log b) / n)) →
      lev b S.card ≤ √(4/3 * (1 - α/2)) + ε := by
  let κ := ε^2/4
  have hk : 0 < κ := by unfold κ; positivity
  have hp := tendsto_rpow_atTop hk
  filter_upwards [eventually_gt_atTop 1, hp.eventually_ge_atTop 6,
    hp.eventually_ge_atTop (4*(W+1)), log_small q hk]
    with b hb hk₁ hk₂ hl n hn S L hm
  have hb₀ : 0 < b := by linarith
  have hs := log_pos hb
  have hp₀ : 0 < 1 - α/2 := by linarith
  let r := b ^ (1-α/2+κ)
  have hr : 1 ≤ r := one_le_rpow hb.le (by positivity)
  have hc : (S.card:ℝ) ≤ 6*r := by
    refine band (ℓ := L - W * (b^(1-α)/n)) hb₀ hn hr (radius hu hb hW hk₂ hl hn) ?_
    intro i hi
    obtain ⟨x,R,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hm i hi
    obtain ⟨h₇,h₈⟩ := abs_le.mp h₄
    exact ⟨x,h₁,h₂,h₃,by linarith,by linarith⟩
  have hc' : (S.card:ℝ) ≤ b ^ (1-α/2+2*κ) :=
    calc
      _ ≤ 6*r := hc
      _ ≤ b ^ κ * r := by gcongr
      _ = _ := by unfold r; rw [← rpow_add hb₀]; congr 1; ring
  have hl' : log S.card ≤ (1-α/2+2*κ) * log b := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h,Nat.cast_zero,log_zero]; positivity
    · rw [← log_rpow hb₀]
      exact log_le_log (by exact_mod_cast h) hc'
  refine lev_le hs (by positivity) ((mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 4/3)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hs.le
  have h₁ := sq_sqrt (show 0 ≤ 4/3 * (1-α/2) by positivity)
  have h₂ := mul_nonneg (sqrt_nonneg (4/3 * (1-α/2))) he.le
  unfold κ
  linarith [sq_nonneg ε]

end OracleCount.RegularSecond.Modulus
