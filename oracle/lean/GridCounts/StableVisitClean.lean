module
public import GridCounts.StableVisitCoherence
public import GridCounts.StableBandOrder
import Mathlib.Tactic

/-! # Blocks of ordered runs

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Call a block clean on one path if every start in it begins a run
above or below the other path with the requested vertical separation.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitClean (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (h : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∀ l < j, visitBlock b P r (x l) = i →
    ∃ k ∈ orderedKnots W h M x j y m, l = k+1

def visitShared (b : ℝ) (P r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∀ l < j, visitBlock b P r (x l) = i → UsesSite y m (x l)

def visitLoss (W : ℝ → ℝ) (h : ℝ) (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots x j y m) \ (orderedKnots W h M x j y m)

end OracleCount.GridCone
