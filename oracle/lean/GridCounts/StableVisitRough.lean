module
public import GridCounts.StableRimRule
public import GridCounts.StableRimMany
import Mathlib.Tactic

/-! # Tests for large increments next to candidate heights

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Remove the chord of each bin. At an interior contact remove the two
shorter chords as well, to use the Gaussian bridge on either side.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitEnd (u H : ℝ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  b+u < c ∧ (H < |W (b+u) - splitChord W (b+u) b c| ∨
    H < |W (c-u) - splitChord W (c-u) b c|)

def visitRough (u D A H : ℝ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  c-b ≤ D ∧ ∃ z ∈ latticeSites 0 u ∩ Icc (b+u) (c-u),
    |W z - splitChord W z b c| ≤ A ∧ (visitEnd u H W b z ∨ visitEnd u H W z c)

def visitSmooth (u H : ℝ) (W : ℝ → ℝ) (z : ℝ) : Prop :=
  |W z - W (z-u)| ≤ H ∧ |W (z+u) - W z| ≤ H

end OracleCount.GridCone
