import ShortBins.Example
import ShortBins.ChargeExample

/-! # Axiom audit for the perfect correction and the charge at least widths far below 1/n -/

open OracleCount OracleCount.ShortBins OracleCount.BinNumber OracleCount.CountCurve GeneralPilot
open MeasureTheory Set Filter

/-- The loss is the integrated squared error of the histogram. -/
example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (k : Numbers w) (X : Fin n → ℝ) : listLoss f c k X =
      ∫ x in (0:ℝ)..1, (histogram X (cutBins (c k X)) x - f x) ^ 2 := rfl

example {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (X : Fin n → ℝ) : hindsight f c X = ⨅ k, listLoss f c k X := rfl

/-- The charge of a fitted bin of width l at most 1/n with N observations is N²/(n² l). -/
example {n k : ℕ} (X : Fin n → ℝ) (c : Fin (k+1) → ℝ) : shortPart X c = ∑ j : Fin k,
    if c j.succ - c j.castSucc ≤ 1/n then
      (pts X (c j.castSucc) (c j.succ) : ℝ)^2/(n^2*(c j.succ - c j.castSucc)) else 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass_pts, div_pow, div_div]

#check @perfect_short
#check @equal_beat
#check @linear_short
#check @charge_matches
#check @linear_charge

#print axioms perfect_short
#print axioms equal_beat
#print axioms linear_short
#print axioms charge_matches
#print axioms exists_charged
#print axioms linear_charge
