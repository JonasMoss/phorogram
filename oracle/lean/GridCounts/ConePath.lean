module
public import GridCounts.ConeReplace

/-! # Optimal subpaths of grid partitions

For the comparisons in oracle/notes/ratio-one-general.md, §3, Lemma 1.
A path with n edges has vertices indexed by 0 through n. Only those entries
of the function x are used. The cost F may already include a price per bin.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Cost from vertex i to vertex j, excluding the edge starting at j. -/
def pathCost (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, F (x k) (x (k+1))

/-- An increasing path of grid points minimizing total edge cost among all
finite increasing paths with the same endpoints, of any length. -/
structure BestPath (S : Set ℝ) (F : ℝ → ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop where
  mem : ∀ i ≤ n, x i ∈ S
  inc : ∀ i < n, x i < x (i+1)
  best : ∀ (y : ℕ → ℝ) (m : ℕ), y 0 = x 0 → y m = x n →
    (∀ i ≤ m, y i ∈ S) → (∀ i < m, y i < y (i+1)) →
    pathCost F x 0 n ≤ pathCost F y 0 m

end OracleCount.GridCone
