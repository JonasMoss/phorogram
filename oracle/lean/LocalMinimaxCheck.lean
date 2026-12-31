import LocalMinimax.Theorem
import Count.Histogram

/-! Audit of the local minimax bound. Run with `lake env lean oracle/lean/LocalMinimaxCheck.lean`.
The example uses the density 1/2 + x. -/

open MeasureTheory Set Filter Function
open OracleCount OracleCount.LocalMinimax OracleCount.SharpRisk
open scoped ENNReal
noncomputable section

#print axioms bayes_bound
#print axioms bound_limit
#print axioms local_minimax
#print axioms local_minimax_liminf
#print axioms above_oracle

/-- For 1/2 + x the integral is that of (1/2 + x)^(2/3), and all hypotheses hold. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ est : (Fin n → ℝ) → ℝ → ℝ, Measurable (uncurry est) →
      ∃ g, Near density (C * (n:ℝ)^(-(1/3):ℝ)) g ∧
        ENNReal.ofReal (1.04 * (sharpC * ∫ x in (0:ℝ)..1, (1/2 + x)^(2/3:ℝ))) <
          ENNReal.ofReal ((n:ℝ)^(2/3:ℝ)) * risk est g := by
  have hd (y : ℝ) : deriv density y = 1 := by
    have : HasDerivAt density 1 y := by
      unfold density; simpa using (hasDerivAt_id y).const_add (1/2:ℝ)
    exact this.deriv
  have h := above_oracle (f := density) (by unfold density; fun_prop)
    (fun x hx => by unfold density; linarith [hx.1])
    (by unfold density; rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num [integral_id])
    ⟨0, by simp, by norm_num [density]⟩
  simpa only [hd, abs_one, mul_one, density] using h
