module
public import GridCounts.StableSiteFiber
import Mathlib.Tactic

/-! # Disputed turns of near-minimizers

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Two nearly optimal routes disagree at p. The route through p
arrives from a short edge and has a signed chord error at least R.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def turnNear (S : Set ℝ) (l r γ : ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  Route S l r x j ∧ pathCost (fee W id 0) x 0 j ≤
    sInf (routeCosts S l r (fun _ _ => True) (fee W id 0)) + γ

def disputedTurn (S : Set ℝ) (l r p s R σ γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∃ x j, turnNear S l r γ W x j ∧ ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = p ∧
    p - x i ≤ s ∧ R ≤ σ*(W p - splitChord W p (x i) (x (i+2)))) ∧
  (∃ y m, turnNear S l r γ W y m ∧ ¬ UsesSite y m p)

end OracleCount.GridCone
