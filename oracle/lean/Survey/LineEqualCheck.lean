import Survey.LineEqual

/-! An entry of the table in the survey, and the axioms. Run with `lake env lean oracle/lean/Survey/LineEqualCheck.lean`. -/

open Survey MeasureTheory

/-- Six bins for a thousand observations: the mean loss is 0.00723. -/
example : |∫ X, squareLoss line 1000 6 X ∂samples line 1000 - 0.00723| ≤ 0.000005 := by
  rw [line_equal (by norm_num) (by norm_num), abs_le]; norm_num

/-- With one observation in one bin nothing is random, and the loss is the distance to the uniform density. -/
example : ∫ X, squareLoss line 1 1 X ∂samples line 1 = 1/12 := by
  rw [line_equal le_rfl le_rfl]; norm_num

#print axioms Survey.line_equal
