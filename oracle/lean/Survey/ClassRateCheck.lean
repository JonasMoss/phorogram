import Survey.ClassRate

/-! `Survey.pruned_rate` at the pole (3/5) x^(-2/5) and on a class that contains it, where `Survey.class_bound` gives
the same exponent 1/3 from below, and the axioms. Here α = 1/2, p = 10/9 and b = 2/5.
Run with `lake env lean oracle/lean/Survey/ClassRateCheck.lean`. -/

open Survey MeasureTheory Set Filter

/-- One rule, at the pole. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∫ X, loss (pole (2/5)) (hist X (B n X)) ∂samples (pole (2/5)) n ≤ C * Real.log n ^ k * (n:ℝ)^(-(1/3):ℝ) := by
  obtain ⟨B, h1, -, -, h, -⟩ := pruned_rate le_rfl
  have := h (2/5) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact ⟨B, h1, this⟩

/-- The same rule on a class with this pole: from below and from above. -/
example : ∃ L : ℝ, 0 < L ∧ StepClass (1/2) (10/9) L (pole (2/5)) ∧ ∃ B : ∀ n, Sample n → Bins, IsRule B ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ f, StepClass (1/2) (10/9) L f ∧
      ENNReal.ofReal (c * (n:ℝ)^(-(1/3):ℝ)) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f, StepClass (1/2) (10/9) L f →
      ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((hist X (B n X) x - f x)^2)) ∂samples f n ≤
        ENNReal.ofReal (C * Real.log n ^ k * (n:ℝ)^(-(1/3):ℝ)) := by
  obtain ⟨L, hL, h⟩ := pole_in_class (β := 2/5) (α := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : (1:ℝ)/(1/2+2/5) = 10/9 := by norm_num
  have r : min (2*(1/2:ℝ)/(2*(1/2)+1)) ((1-2*(2/5))/(1-2/5)) = 1/3 := by norm_num
  rw [e] at h
  obtain ⟨B, h1, -, hm, -, hu⟩ := pruned_rate le_rfl
  have up := hu (1/2) (10/9) L (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨c, hc, lo⟩ := class_bound (α := 1/2) (p := 10/9) (b := 2/5) (by norm_num) (by norm_num) (by norm_num) hL
    (by norm_num) (by norm_num) (by norm_num)
  rw [r] at up lo
  exact ⟨L, hL, h, B, h1, ⟨c, hc, lo.mono fun n hn => hn _ (hm n)⟩, up⟩

#print axioms Survey.pruned_rate
#print axioms Survey.class_attained
#print axioms OracleCount.PrunedTree.Good.pole_tree
#print axioms OracleCount.PrunedTree.Good.class_tree
#print axioms OracleCount.PrunedTree.Good.class_square
