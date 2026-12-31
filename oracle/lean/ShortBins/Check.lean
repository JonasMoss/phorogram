import ShortBins.Example

/-! # Axiom audit for the perfect correction at least widths far below 1/n -/

open OracleCount OracleCount.ShortBins OracleCount.BinNumber OracleCount.CountCurve GeneralPilot
open MeasureTheory Set Filter

/-- The loss is the integrated squared error of the histogram. -/
example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (k : Numbers w) (X : Fin n → ℝ) : listLoss f c k X =
      ∫ x in (0:ℝ)..1, (histogram X (cutBins (c k X)) x - f x) ^ 2 := rfl

example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (X : Fin n → ℝ) : hindsight f c X = ⨅ k, listLoss f c k X := rfl

#check @perfect_short
#check @equal_beat
#check @linear_short

#print axioms perfect_short
#print axioms equal_beat
#print axioms linear_short
