import ClassRisk

/-! The lower bound for a class that contains the pole (3/5) x^(-2/5), and the axioms. Here α = 1/2, p = 10/9 and b = 2/5.
The exponent is 1/3. -/

open OracleCount.ClassRisk OracleCount.LocalMinimax OracleCount.TameRisk Filter

example : ∃ L : ℝ, 0 < L ∧ InClass (1/2) (10/9) L (Shape.pow (2/5)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (Function.uncurry est) →
      ∃ f, InClass (1/2) (10/9) L f ∧ ENNReal.ofReal (c * (n:ℝ)^(-(1/3):ℝ)) ≤ risk est f := by
  obtain ⟨L, hL, h⟩ := pole_class (β := 2/5) (α := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  have := class_lower (α := 1/2) (p := 10/9) (by norm_num) (by norm_num) (by norm_num) hL (by norm_num) (by norm_num)
  norm_num at this
  exact ⟨L, hL, by norm_num; exact h, by norm_num; exact this⟩

#print axioms OracleCount.ClassRisk.block_lower
#print axioms OracleCount.ClassRisk.many_lower
#print axioms OracleCount.ClassRisk.class_lower
#print axioms OracleCount.ClassRisk.pole_class
