import SmallClaims.AllCuts
import Mathlib.Tactic

/-! Audit of greedy splitting with known slope and all cuts on offer. Run with
`lake env lean oracle/lean/AllCutsCheck.lean`. -/

open OracleCount
noncomputable section

#print axioms RandomCuts.all_cuts_bounded
#print axioms RandomCuts.exists_grown

/-- Greedy splitting with all cuts can go on for any number of rounds, on every path. -/
example (W : Penalised.Local.Path) (d : ℕ) : ∃ v, RandomCuts.Grown W d 0 1 v :=
  RandomCuts.exists_grown W.continuous d one_pos

/-- Without noise the best cut of [0,2] is in the middle. -/
example : RandomCuts.TopCut (fun _ => 0) 0 2 1 := by
  refine ⟨by norm_num, by norm_num [RandomCuts.after, RandomCuts.cost], fun t _ => ?_⟩
  norm_num [RandomCuts.after, RandomCuts.cost]
  nlinarith [sq_nonneg (t-1)]
