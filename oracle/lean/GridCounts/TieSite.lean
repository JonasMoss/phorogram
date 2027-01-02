module
public import GridCounts.ConeMinimizer
import Mathlib.Tactic

/-! # Constrained paths at a disputed site

For oracle/notes/ratio-one-general.md, §5, Step 3a(b).
Only the entries through the final vertex of the path are used.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def UsesSite (x : ℕ → ℝ) (j : ℕ) (p : ℝ) : Prop := ∃ i ≤ j, x i = p

def ShortAt (x : ℕ → ℝ) (j : ℕ) (p d : ℝ) : Prop :=
  ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = p ∧ p - x i ≤ d ∧ x (i+2) - p ≤ d

end OracleCount.GridCone
