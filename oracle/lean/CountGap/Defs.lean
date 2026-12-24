module

public import SharpCount.MeshCost

/-! # The counting bound: definitions

The plan is `CountGap/Plan.md`, the paper proof `oracle/notes/split-rate.md`. All partitions here
have knots on a mesh of width δ, and W is any path on ℕ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh

/-- Cost of one bin from i to j. -/
abbrev bin (δ : ℝ) (W : ℕ → ℝ) (i j : ℕ) : ℝ := stepOf (cst δ W) i j

/-- What removing the knot k between p and q saves. -/
def rem (δ : ℝ) (W : ℕ → ℝ) (p k q : ℕ) : ℝ := bin δ W p k + bin δ W k q - bin δ W p q

/-- What the best new knot in the bin from p to q saves, and at least 0. -/
def add (δ : ℝ) (W : ℕ → ℝ) (p q : ℕ) : ℝ :=
  (insert p (Finset.Ioo p q)).sup' (Finset.insert_nonempty _ _)
    fun k => if p < k then -rem δ W p k q else 0

/-- An order in which the knots of a partition can be removed. A node removes its knot k last,
after the nodes in L and R. β is a bound for the bias that this adds. -/
inductive Mrg where
  | leaf
  | node (k : ℕ) (β : ℝ) (L R : Mrg)

namespace Mrg

/-- The label at the root. -/
def top : Mrg → ℝ
  | leaf => 0
  | node _ β _ _ => β

/-- All labels. -/
def labels : Mrg → List ℝ
  | leaf => []
  | node _ β L R => β :: (L.labels ++ R.labels)

/-- The bins of the partition between p and q. -/
def bins : Mrg → ℕ → ℕ → List (ℕ × ℕ)
  | leaf, p, q => [(p,q)]
  | node k _ L R, p, q => L.bins p k ++ R.bins k q

/-- The knots are in order, the labels are positive and bound the added bias. -/
def Ok (δ : ℝ) : Mrg → ℕ → ℕ → Prop
  | leaf, p, q => p < q
  | node k β L R, p, q => 0 < β ∧ wid δ p k * wid δ k q * wid δ p q / 4 ≤ β ∧
      L.Ok δ p k ∧ R.Ok δ k q

/-- Labels do not increase from a node to a node below it. -/
def Mono : Mrg → Prop
  | leaf => True
  | node _ β L R => L.top ≤ β ∧ R.top ≤ β ∧ L.Mono ∧ R.Mono

/-- Weighted sum of the savings, with weight min(1, ε/β). -/
def sav (ε δ : ℝ) (W : ℕ → ℝ) : Mrg → ℕ → ℕ → ℝ
  | leaf, _, _ => 0
  | node k β L R, p, q => min 1 (ε/β) * rem δ W p k q + (L.sav ε δ W p k + R.sav ε δ W k q)

/-- Sum of `add` over the bins. -/
def adds (δ : ℝ) (W : ℕ → ℝ) (T : Mrg) (p q : ℕ) : ℝ :=
  ((T.bins p q).map fun e => add δ W e.1 e.2).sum

/-- Cost of the partition. -/
def cost (δ : ℝ) (W : ℕ → ℝ) (T : Mrg) (p q : ℕ) : ℝ :=
  ((T.bins p q).map fun e => bin δ W e.1 e.2).sum

end Mrg
end OracleCount.CountGap
