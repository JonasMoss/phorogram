import Survey.ClassBound

/-! The pole (3/5) x^(-2/5) is in a class with b = 2/5, where no estimator beats n^(-1/3), and the axioms. Run with
`lake env lean oracle/lean/Survey/ClassBoundCheck.lean`. -/

open Survey Filter MeasureTheory Set

example : ∃ L : ℝ, 0 < L ∧ StepClass (1/2) (10/9) L (pole (2/5)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ h : Sample n → ℝ → ℝ, Measurable (Function.uncurry h) →
      ∃ f, StepClass (1/2) (10/9) L f ∧ ENNReal.ofReal (c * (n:ℝ)^(-(1/3):ℝ)) ≤
        ∫⁻ X, (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal ((h X x - f x)^2)) ∂samples f n := by
  obtain ⟨L, hL, h⟩ := pole_in_class (β := 2/5) (α := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1/((1/2:ℝ)+2/5) = 10/9 by norm_num] at h
  have := class_bound (α := 1/2) (p := 10/9) (b := 2/5) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num)
    (by norm_num) (by norm_num)
  rw [show min (2*(1/2)/(2*(1/2)+1)) ((1-2*(2/5))/(1-2/5)) = (1/3:ℝ) by norm_num] at this
  exact ⟨L, hL, h, this⟩

#print axioms Survey.class_bound
#print axioms Survey.pole_in_class
