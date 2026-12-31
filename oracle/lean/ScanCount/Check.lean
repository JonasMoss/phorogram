import ScanCount.Example

/-! # Axiom audit for the perfect correction at least widths far above log n / n -/

open OracleCount OracleCount.ScanCount OracleCount.BinNumber OracleCount.CountCurve GeneralPilot
open MeasureTheory Set Filter

/-- The perfect choice minimises the training score plus the mean gap to the test score. -/
example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (K : (Fin n → ℝ) → Numbers w) (h : PerfectChoice f c K) (X : Fin n → ℝ) (k : Numbers w) :
    FrequencyRule.score X (cutBins (c (K X) X)) + meanGap f c (K X) ≤
      FrequencyRule.score X (cutBins (c k X)) + meanGap f c k := h.best X k

example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (X : Fin n → ℝ) : hindsight f c X = ⨅ k, listLoss f c k X := rfl

#check @perfect_dense
#check @equal_dense
#check @linear_dense

#print axioms perfect_dense
#print axioms equal_dense
#print axioms linear_dense
