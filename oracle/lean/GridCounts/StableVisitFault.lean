module
public import GridCounts.StableVisitRough
public import GridCounts.StableVisitFlagBlocks
public import GridCounts.StableVisitSpan
import Mathlib.Tactic

/-! # Candidate sites from a block of unmarked bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Include the bin starts and all contacts in a strip around each
outgoing chord. Guard against too many contacts or a rough increment.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitFault {u : ℝ} (hu : 0 < u) (D A H : ℝ) (N : ℕ) (W : ℝ → ℝ) (b c : ℝ) :=
  visitEnd u H W b c ∨ visitRough u D A H W b c ∨ rimMany hu D A N W b c

def visitPieces {u : ℝ} (hu : 0 < u) (D A : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (l : ℕ) :=
  insert (x l) (if x (l+1)-x l ≤ D then rimPoints hu D A W (x l) (x (l+1)) else ∅)

def visitPool {u : ℝ} (hu : 0 < u) (D A b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j i : ℕ) :=
  ((range j).filter fun l => visitBlock b P r (x l) = i).biUnion (visitPieces hu D A W x)

end OracleCount.GridCone
