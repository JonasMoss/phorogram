import Survey.RuleFails
import Survey.FlatRule

/-! Examples for `Survey.rule_fails` and the axioms. Run with `lake env lean oracle/lean/Survey/RuleFailsCheck.lean`. -/

open Survey MeasureTheory Set Filter

/-- The hypothesis holds for a concrete estimator, the number 1. -/
example : ∃ f, EasyForBins f ∧
    limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ _X : Sample n, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((1 - f x)^2)) ∂samples f n) atTop = ⊤ :=
  rule_fails (fun _ _ _ => 1) fun _ => measurable_const

/-- **The rule of `Survey.flat_rule`.** At some f as in `EasyForBins` its mean loss is at most C (log n / n)^(2/3), and
n^(2/3) times it is not bounded. So the bound without the logarithm
fails at one fixed density. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧ ∃ f, EasyForBins f ∧
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∫ X, loss f (hist X (B n X)) ∂samples f n ≤ C * (Real.log n / n)^(2/3:ℝ)) ∧
    limsup (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) *
      ∫⁻ X, ENNReal.ofReal (loss f (hist X (B n X))) ∂samples f n) atTop = ⊤ := by
  obtain ⟨B, h1, h2, -, -, up, -⟩ := flat_rule.{0, 0}
  obtain ⟨f, hf, hl, -⟩ := histogram_rule_fails h1
  have h0 (x) : 0 ≤ f x := by linarith [(hf.bounds x).1]
  have h4 : IntegrableOn (fun x => f x ^ 4) (Ioc 0 1) :=
    (integrable_const ((3/2:ℝ)^4)).mono' (hf.meas.pow_const 4).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (h0 x) 4)]; exact pow_le_pow_left₀ (h0 x) (hf.bounds x).2 4)
  obtain ⟨C, -, hC⟩ := up (2/3) le_rfl (max 1 (roughness (2/3) fun x => f x ^ 2)) (by positivity)
  exact ⟨B, h1, h2, f, hf, ⟨C, hC f (hf.conditionA_sq.two_thirds hf.meas h0 hf.mass h4) (le_max_right _ _)⟩, hl⟩

#print axioms Survey.rule_fails
#print axioms Survey.histogram_rule_fails
