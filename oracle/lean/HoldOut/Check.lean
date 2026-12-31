import HoldOut.Example
import HoldOut.LogSize

/-! # Axiom audit for the hold-out rule -/

open OracleCount OracleCount.HoldOut OracleCount.BinNumber OracleCount.CountCurve GeneralPilot
open MeasureTheory Set Filter

/-- The rule minimises the least squares score of the training fits on the validation data. -/
example {n b v : ℕ} {w : ℝ} (a : ∀ k : Numbers w, (Fin b → ℝ) → Fin (k + 1) → ℝ)
    (s : Fin b ⊕ Fin v → Fin n) (K : (Fin n → ℝ) → Numbers w) (h : Rule a s K) (X : Fin n → ℝ) (k : Numbers w) :
    let Y : Fin b → ℝ := fun i => X (s (.inl i))
    let g : Numbers w → ℝ → ℝ := fun k => histogram Y (cutBins (a k Y))
    (∫ x in (0:ℝ)..1, g (K X) x^2) - 2*((∑ i, g (K X) (X (s (.inr i))))/v) ≤
      (∫ x in (0:ℝ)..1, g k x^2) - 2*((∑ i, g k (X (s (.inr i))))/v) := h.best X k

#check @selection
#check @same_hindsight
#check @hold_out
#check @hold_out_short
#check @linear_hold_out
#check @linear_hold_out_short

#print axioms selection
#print axioms same_hindsight
#print axioms hold_out
#print axioms hold_out_short
#print axioms linear_hold_out
#print axioms linear_hold_out_short
#print axioms log_size_ratio
#print axioms log_size_large
#print axioms log_size_large_short
#print axioms hold_out_log
#print axioms hold_out_short_log

/-- The size ⌊n / log n⌋ meets the condition of `hold_out_short` at the least width (n+1)^(-3/2). -/
example : Tendsto (fun n : ℕ => (⌊(n:ℝ)/Real.log n⌋₊:ℝ)*((n:ℝ)^2*((n:ℝ)+1)^(-(3/2):ℝ))^(1/3:ℝ)/
    (n*Real.log n^2)) atTop atTop :=
  log_size_large_short (κ := 1/20) (by norm_num) (ShortBins.width_example.mono fun _ h => h.1)
