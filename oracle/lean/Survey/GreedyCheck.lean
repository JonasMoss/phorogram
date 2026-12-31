import Survey.Greedy
import Greedy.CubicCheck
import Greedy.SafeCheck

/-! The hypotheses of `Survey.Greedy` hold for f = ½ + x, and the axioms. Run with
`lake env lean oracle/lean/Survey/GreedyCheck.lean`. -/

open Set Survey

/-- ½ + x is tame, and every sample has a greedy rule. -/
example : GreedyStuck.Tame line ∧ ∀ X, ∃ pick : GreedyStuck.Rule X, GreedyStuck.Greedy line pick :=
  ⟨GreedyStuck.density_tame, GreedyStuck.density_tame.exists_greedy⟩

example := one_bin (f := line) GreedyStuck.density_tame
example := (safe_start line_density).2 line_notUniform
example {n : ℕ} (hn : 0 < n) : ∃ k, GreedySafe.BestEven line n k := GreedySafe.exists_bestEven line_density.h1 hn

theorem line_slope' (x : ℝ) : HasDerivAt line 1 x := by unfold line; exact (hasDerivAt_id x).const_add _

/-- The first cut of ½ + x, with p = 3, and every bin has a best cut. -/
example : (∃ K : ℝ, ∀ a c u, 0 ≤ a → a < c → c ≤ 1 → GreedyShares.BestCut line a c u →
      |GreedyShares.share (fun _ => 1) a u c - 1/2| ≤ K * (c-a)^(3:ℝ)) ∧
    ∀ a c : ℝ, a < c → ∃ u, GreedyShares.BestCut line a c u :=
  ⟨Survey.equal_shares (fun x _ => (line_slope' x).hasDerivWithinAt) (fun _ _ => one_ne_zero)
    (.four (by unfold line; fun_prop)),
    fun a c h => GreedyShares.exists_bestCut h (by unfold line; fun_prop)⟩

/-- Both parts of `stuck` apply to ½ + x. -/
example {X : List ℝ} {l r : GreedyStuck.Cut X} {cs} (h : GreedyStuck.Cuts l cs r) :=
  And.intro ((stuck (f := line) h).1 (.inl fun x _ y _ h => by unfold line; linarith))
    ((stuck (f := line) h).2 ⟨1/2, 1, fun x _ => by unfold line; ring⟩)

#print axioms Survey.greedy_loss
#print axioms Survey.one_bin
#print axioms Survey.safe_start
#print axioms Survey.equal_shares
#print axioms Survey.stuck
