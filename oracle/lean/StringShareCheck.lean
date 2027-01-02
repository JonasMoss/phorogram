import StringShare.Third

/-! Audit of the shares of bias and noise of the taut string in the local model. Run with
`lake env lean oracle/lean/StringShareCheck.lean`. -/

open MeasureTheory
open OracleCount.StringShare OracleCount.TautString

#print axioms bias_third
#print axioms height_scale
#print axioms height_eq
#print axioms slope_law
#print axioms zero_free

/-- The bias share as a ratio: E(a+b)² is a third of the mean square of the slope error. -/
example : ∫ w, (lft w 0 + rgt w 0)^2 ∂motion =
    (∫ w, (noise w 0 - (lft w 0 + rgt w 0))^2 ∂motion)/3 := by
  rw [bias_third.1, bias_third.2.1]
