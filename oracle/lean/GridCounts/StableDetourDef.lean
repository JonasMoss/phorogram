module
public import GridCounts.StableLocal
import Mathlib.Tactic

/-! # Split disputed knots by distance between common endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
For each knot of x missing from y, count on x alone the edges
between surrounding shared knots. Index i denotes the knot x (i+1).
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

open Finset

def missedKnots (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range j).filter fun i => i+2 ≤ j ∧ ¬ UsesSite y m (x (i+1))

def nearEnds (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ a b c d : ℕ, a ≤ i ∧ i+2 ≤ b ∧ b ≤ j ∧ b-a ≤ M ∧ c ≤ d ∧ d ≤ m ∧
    x a = y c ∧ x b = y d

def nearKnots (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots x j y m).filter (nearEnds M x j y m)

def farKnots (M : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots x j y m).filter (fun i => ¬nearEnds M x j y m i)

end OracleCount.GridCone
