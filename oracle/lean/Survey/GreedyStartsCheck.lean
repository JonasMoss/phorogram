import Survey.GreedyStarts

/-! The statements of `Survey.GreedyStarts` for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/GreedyStartsCheck.lean`. -/

open Set Filter Survey
open scoped Topology

theorem line_one' : GreedyAffine.line 1 = line := by funext x; unfold GreedyAffine.line line; ring

/-- The starts 1, 2, 4 and 8 have one odd part, so they are not enough. -/
example : ¬ PoolReaches line fun _ => [1, 2, 4, 8] := by
  rw [← line_one', (odd_parts one_pos one_le_two).1 _ (.of_forall fun n => by decide)
    (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))]
  intro h
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop (GreedyFew.oddCount [1, 2, 4, 8])).exists
  exact lt_irrefl _ hn

/-- The rule of `sample_rule` works for ½ + x. -/
example : ∃ H : ∀ n, Sample n → ℝ → ℝ, HasRisk line (fun n X => loss line (H n X)) (C * J line) :=
  let ⟨_, _, H, _, _, _, _, h⟩ := sample_rule; ⟨H, (h line line_density).1⟩

#print axioms odd_parts
#print axioms sample_rule
