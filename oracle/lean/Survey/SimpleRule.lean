import Survey.RoughRate

/-! # One simple rule

All upper bounds for the pruned tree in one theorem: Theorem 8.2 of oracle/survey.md. The bounds for the two kinds of
classes are those of `Survey.rough_rate` and `Survey.pruned_rate`. That no estimator has a better exponent on the second
kind is `Survey.class_bound`. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey

/-- **One simple rule** (Theorem 8.2). There is a pruned tree B, a histogram computed from the sample, that knows nothing
about f and has the following mean loss.

* Let p > 2/3 and W > 0. For every n ≥ 2 and every density f with V_p(f²) ≤ W it is at most C (log n / n)^(2/3).
* Let 0 < α ≤ 1, 0 < p ≤ 2, L > 0 and 0 < b < 1/2 for b = 1/p - α. For large n and every f in the class it is at most
  C (log n)^k n^(-r), with r the smaller one of 2α/(2α+1) and (1-2b)/(1-b).
* At the pole (1-β) x^(-β), 0 < β < 1/2, it is at most C (log n)^k n^(-min(2/3, (1-2β)/(1-β))) for large n.

B is the same in all three. The numbers C and k do not depend on f or n. -/
theorem simple_rule : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ PrunedRule 60000 B ∧
    (∀ p > 2/3, ∀ W > 0, ∃ C : ℝ, 0 < C ∧ ∀ f, RoughOf p f → (roughness p fun x => f x ^ 2) ≤ W → ∀ n : ℕ, 2 ≤ n →
      ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (Real.log n / n)^(2/3:ℝ)) ∧
    (∀ α p L b : ℝ, 0 < α → α ≤ 1 → 0 < p → p ≤ 2 → 0 < L → b = 1/p - α → 0 < b → b < 1/2 →
      ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass α p L f →
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
          ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-min (2*α/(2*α+1)) ((1-2*b)/(1-b))))) ∧
    ∀ β : ℝ, 0 < β → β < 1/2 → ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∫ X, loss (pole β) (hist X (B n X)) ∂samples (pole β) n ≤
        C * Real.log n ^ k * (n:ℝ)^(-min (2/3) ((1-2*β)/(1-β))) := by
  obtain ⟨B, h1, -, h3, h4⟩ := pruned_tree le_rfl
  obtain ⟨hp, hc⟩ := TreeBound.rates le_rfl h4
  refine ⟨B, h1, h3, fun p hp2 W hW => ?_, hc, hp⟩
  have h5 : 0 < 3*p/(3*p-2) := div_pos (by linarith) (by linarith)
  refine ⟨(8400 * 60000 * (3*p/(3*p-2)) + 96) * (1 + W^(1/p)), by positivity, fun f hf hle n hn => ?_⟩
  refine ((TreeBound.rough le_rfl h4).2.2 p hp2 f hf n hn).trans ?_
  have h6 : 0 ≤ roughness p fun x => f x ^ 2 := OracleCount.PrunedTree.Good.order_nonneg hf.le
  have h7 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h8 : 0 ≤ 1/p := by positivity
  gcongr

end Survey
