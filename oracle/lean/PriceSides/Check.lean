module
public import PriceSides.AboveMain
public import PriceSides.AboveLocal
public import PriceSides.BelowMain
public import PriceSides.InProbMain
import Mathlib.Tactic

/-! Examples and axioms for the loss at prices above and below the critical one. -/
open MeasureTheory Set Filter Topology
open OracleCount OracleCount.BestCount OracleCount.DropCuts OracleCount.Penalised.Local OracleCount.PriceSides

/-- At the price 8Λ the loss is four times that of the best equal bins. A width and a length exist at which this holds
within 1/100 for all exact fits, and there is such a fit for every path. -/
example : ∃ d L : ℝ, 0 < d ∧ d < 1/100 ∧ (∀ W, ∃ l, IsFit d (8*(2*Real.log (1/d))) L W l) ∧
    wiener {W | ∃ l, IsFit d (8*(2*Real.log (1/d))) L W l ∧
      1/100 ≤ |total (risk W 1) l/((2*Real.log (1/d))^(2/3:ℝ)*L)-4*(6^(2/3:ℝ)/12)|} ≤ ENNReal.ofReal (1/100) := by
  have e : (8:ℝ)^(2/3:ℝ) = 4 := by
    rw [show (8:ℝ) = 2^(3:ℝ) by norm_num,← Real.rpow_mul (by norm_num)]; norm_num
  have h := local_above (q := 8) (by norm_num) (show (0:ℝ) < 1/100 by norm_num)
  rw [e] at h
  obtain ⟨d,h1,h2,h3⟩ := (h.and
    (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1/100 by norm_num))))).exists
  obtain ⟨L,h4,h5⟩ := (h1.and (eventually_ge_atTop d)).exists
  exact ⟨d,L,h2,h3,fun W => exists_fit h2 h5 _ W,h4⟩

#print axioms price_above
#print axioms price_above_pieces
#print axioms linear_above
#print axioms local_above
#print axioms noise_zero
#print axioms price_below
#print axioms price_below_pieces
#print axioms rmg_below
#print axioms linear_rmg
#print axioms rmg_eq
#check @below_prob
#check @above_prob
#check @linear_prob
#print axioms abs_below
#print axioms abs_above
#print axioms below_prob
#print axioms above_prob
#print axioms linear_prob
