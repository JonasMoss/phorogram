import Survey.Lists

/-! The hypotheses of `Survey.Lists` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/ListsCheck.lean`. -/

open Filter Survey

example := list_length line_density line_notUniform

/-- Lists of e^(c n^(1/3)) partitions beat the best fixed one by a factor, for every c > 0. -/
example (c : ℝ) (hc : 0 < c) := (list_length line_density line_notUniform fun n => c * (n:ℝ)^(1/3:ℝ)).1.mpr
  ⟨c, hc, .of_forall fun _ => le_rfl⟩

#print axioms list_length
