import Survey.FloorLog

/-! `Survey.floor_log` for the rule of `Survey.flat_rule`, and the axioms. Run with
`lake env lean oracle/lean/Survey/FloorLogCheck.lean`. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open NoLog

/-- On one class, p = 1 and W = 4 + 8/100, the rule of `flat_rule` loses a power of log n and `noLog` does not. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧
    (∀ᶠ n : ℕ in atTop, ∃ f, DyadicClass 1 ((4 + 8/100)^(1:ℝ)) f ∧ (∀ x, f x ≤ 2) ∧
      ENNReal.ofReal (1/4 * (Real.log n / n)^(2/3:ℝ)) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ f, DyadicClass 1 ((4 + 8/100)^(1:ℝ)) f →
      ∫⁻ X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((noLog X x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * (n:ℝ)^(-(2/3:ℝ))) := by
  obtain ⟨B, h1, -, h2, -⟩ := flat_tree (lam := 2500) (K := 100) le_rfl le_rfl
  exact ⟨B, h1, h2, h2.floor_log (by norm_num) one_pos, no_log_upper (by norm_num) _⟩

#print axioms floor_log
#print axioms FlatRule.floor_log
end Survey
