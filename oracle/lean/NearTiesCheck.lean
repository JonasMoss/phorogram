import HistogramAIC.NearTies

/-! Checks for near ties. Run with `lake env lean oracle/lean/NearTiesCheck.lean`. -/
open OracleCount.HistogramAIC.Linear OracleCount.HistogramAIC MeasureTheory Filter
open scoped Topology

/-- The density is 1/2 + x, and the sample is independent. -/
example (x : ℝ) : OracleCount.density x = 1/2 + x := rfl
example (n : ℕ) : samples n = OracleCount.iidLaw OracleCount.linearLaw n := rfl

/-- The loss is the integrated squared error of the two heights. -/
example {n : ℕ} (X : Fin n → ℝ) (u : ℝ) : ise X u =
    OracleCount.binLoss 0 u (OracleCount.leftCDF X u) +
    OracleCount.binLoss u 1 (1 - OracleCount.leftCDF X u) := rfl
example {n : ℕ} (X : Fin n → ℝ) (u : ℝ) : train X u =
    -(OracleCount.leftCDF X u ^ 2 / u + (1-OracleCount.leftCDF X u)^2/(1-u)) := rfl

/-- The fitted cut is chosen if its corrected training score is no larger. -/
example {n : ℕ} (T : Fit n) (X : Fin n → ℝ) : X ∈ takesFitted T (optimism T - fixedOptimism n) ↔
    train X (x (T.val X)) + optimism T ≤ train X (1/2) + fixedOptimism n := by
  unfold takesFitted; rw [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

/-- The correction of the fitted cut is its expected test score minus training score. -/
example {n : ℕ} (T : Fit n) (hn : 0 < n) := optimism_contrast T hn

/-- The Brownian quantities. -/
example (t : ℝ) : tail t = law.real {p | t < ⨆ u : ℝ, W p u - W p 0 - u^2/4} := rfl
example (t : ℝ) : tailMean t =
    ∫ p in {p | t < ⨆ u : ℝ, W p u - W p 0 - u^2/4}, (⨆ u : ℝ, W p u - W p 0 - u^2/4) ∂law := rfl

/-- A sequence of fits exists, so the theorem is not empty. -/
example := near_ties fit

#print axioms peak_ne
#print axioms aboveMean_limit
#print axioms near_ties_price
#print axioms near_ties
