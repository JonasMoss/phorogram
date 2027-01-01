import Survey.EqualFractions

/-! `Survey.equal_cuts` for f = ½ + x and q = 9, and the axioms. Run with
`lake env lean oracle/lean/Survey/EqualFractionsCheck.lean`. -/

open Survey

example : ∃ L : ℝ, C < L ∧ HasRisk line (fun _ => best (equalCuts 9) line) (L * J line) := by
  obtain ⟨a, ha, A, -, h⟩ := equal_cuts
  obtain ⟨L, h1, -, h2⟩ := h 9 (by norm_num)
  exact ⟨L, lt_of_lt_of_le (by linarith [show 0 < a / ((9:ℕ):ℝ)^2 by positivity]) h1, h2 line line_density⟩

/-- Halving is a tree of this kind for q = 1, so the class is not empty of cuts. -/
example : ({((0:ℝ), (1/2:ℝ))} ∪ {((1/2:ℝ), (1:ℝ))} : Bins) ∈ equalCuts 1 := by
  have h := FromTree.cut (F := {p | ∃ j : ℕ, 1 ≤ j ∧ j ≤ 1 ∧ p = j / ((1:ℕ) + 1)}) (l := 0) (r := 1) (p := 1/2)
    ⟨1, le_rfl, le_rfl, by norm_num⟩ (.stop _ _) (.stop _ _)
  change FromTree _ 0 1 _
  convert h using 2 <;> norm_num

#print axioms equal_cuts
