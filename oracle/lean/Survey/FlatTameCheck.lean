import Survey.FlatTame

/-! `Survey.flat_tame` for concrete densities, and the axioms. Run with
`lake env lean oracle/lean/Survey/FlatTameCheck.lean`. -/

open Survey MeasureTheory Set Filter FirstOrder

/-- No logarithm is left at the pole (4/5) x^(-1/5). At (3/5) x^(-2/5), where J is infinite, the rate is
(log n / n)^(1/3). One rule has both. No o-minimal structure is used. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ FlatRule 2500 100 B ∧
    RateAt B (pole (1/5)) (fun n => (n:ℝ)^(-(2/3):ℝ)) ∧
    RateAt B (pole (2/5)) fun n => (Real.log n / n)^(1/3:ℝ) := by
  obtain ⟨B, h1, h3, -, h⟩ := flat_tame.{0,0} (lam := 2500) (K := 100) le_rfl le_rfl
  refine ⟨B, h1, h3, (h _ (by norm_num) (by norm_num)).1 (by norm_num), ?_⟩
  have := (h (2/5) (by norm_num) (by norm_num)).2.2 (by norm_num)
  norm_num at this ⊢
  exact this

/-- The uniform density has the rate log n / n. -/
example : ∃ B : ∀ n, Sample n → Bins, IsRule B ∧ RateAt B (fun _ => 1) fun n => Real.log n / n := by
  obtain ⟨B, h1, -, -, h4⟩ := flat_tree (lam := 2500) (K := 100) le_rfl le_rfl
  exact ⟨B, h1, h4.const (by norm_num) (by norm_num) measurable_const (fun _ => zero_le_one) (by simp)
    ⟨∅, fun _ _ _ _ _ _ => ⟨1, fun _ _ => rfl⟩⟩⟩

#print axioms Survey.flat_tame
#print axioms Survey.unseen_le
#print axioms OracleCount.PrunedTree.FloorTame.tame_floor
#print axioms OracleCount.PrunedTree.FloorTame.finite_floor
#print axioms OracleCount.PrunedTree.FloorTame.const_tree
#print axioms OracleCount.PrunedTree.FloorTame.pole_floor
#print axioms OracleCount.PrunedTree.FloorTame.Reaches.risk
