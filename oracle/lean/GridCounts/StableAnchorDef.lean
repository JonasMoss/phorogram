module
public import GridCounts.StableTurn
public import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Knots at large slope changes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A disputed knot is tested by the change of slope, with no additional
width restriction. The comparison event requires an incident long bin
in every optimum.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def anchorDispute (S : Set ℝ) (l r p T σ γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∃ x j, turnNear S l r γ W x j ∧ ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = p ∧
    T ≤ σ * edgeTurn W (x i) (x (i+1)) (x (i+2))) ∧
  (∃ y m, turnNear S l r γ W y m ∧ ¬ UsesSite y m p)

def anchorUsed (S : Set ℝ) (l r p T : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S l r x j → BestPath S (fee W id 0) x j →
    ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = p ∧ (T/10 < x (i+1)-x i ∨ T/10 < x (i+2)-x (i+1))

end OracleCount.GridCone
