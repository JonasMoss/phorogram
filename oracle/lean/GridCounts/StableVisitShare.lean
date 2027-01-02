module
public import GridCounts.StableVisitBalance
import Mathlib.Tactic

/-! # The share of starts on each path in nested time blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Measure the variation between a block and its subdivisions using
one vote per start. All occupied blocks use the same offset.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitIndices (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  visitBlocks b N r x j ∪ visitBlocks b N r y m

def visitWeight (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) :=
  visitLoad b N r x j i + visitLoad b N r y m i

def visitShare (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) :=
  visitLoad b N r y m i / visitWeight b N r x j y m i

def visitPower (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ visitIndices b N r x j y m,
    visitWeight b N r x j y m i * (visitShare b N r x j y m i)^2

def visitSpread (b : ℝ) (N M r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ visitIndices b N r x j y m,
    visitWeight b N r x j y m i *
      (visitShare b N r x j y m i - visitShare b (N*M) r x j y m (i/M))^2

end OracleCount.GridCone
