import PricedTree.Main
import PricedTree.Numbers
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Statements and axioms of the theorem on the critical price for pure noise. -/
open OracleCount.PricedTree

/-- A concrete case: the price 3 is too low and the price 6 is enough. -/
example : ¬Bounded 3 ∧ Bounded 6 := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have e4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  constructor
  · refine unbounded_below (by norm_num) ?_
    have : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · refine bounded_above (by norm_num) ?_
    have : Real.log 6 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at this
    push_cast at this
    linarith

#check @gain_greatest
#check @critical_price
#check @exists_price
#print axioms gain_greatest
#print axioms critical_price
#print axioms exists_price
#check @critical_bounds
#print axioms critical_bounds
