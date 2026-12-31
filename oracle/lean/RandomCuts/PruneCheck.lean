import RandomCuts.PruneMain

/-! # Check: the best pruning of a grown tree

The only hypothesis is that there is at least one candidate. The first two lines show how the tree is
grown from the data and pruned. -/

open MeasureTheory Filter
open scoped Topology
open OracleCount OracleCount.RandomCuts

example (w : ℝ → ℝ) (a c u : ℝ) : gainOf w a c u = bump (fun x => x^2/2 + w x) a c u := rfl

example (w : ℝ → ℝ) (d : ℕ) (V : RandomCuts.Tree (Fin 4 → ℝ)) (a c : ℝ) : prune w (d+1) V a c =
    min (cost w a c) (atBest (fun i => ∀ j, gainOf w a c (place a c (V [] j)) ≤ gainOf w a c (place a c (V [] i)))
      (fun i => prune w d (below false V) a (place a c (V [] i)) + prune w d (below true V) (place a c (V [] i)) c)
      (cost w a c)) := rfl

/-- Four candidates per bin. -/
example : ∃ C, SharpRisk.sharpC < C ∧ Tendsto (fun l => pruneCost 4 l / l) atTop (𝓝 C) := prune_constant (by norm_num)

#check @prune_constant
#check @best_excess
#print axioms prune_constant
#print axioms best_excess
