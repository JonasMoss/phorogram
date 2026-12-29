module
public import GridCounts.StableSideSites
import Mathlib.Tactic

/-! # Contacts near the endpoints of a chord

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The contact need only be near one endpoint. The chord itself can
have arbitrary positive length.
-/

open Real Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {t u s A a l b c : ℝ}

def rimContact (u s h : ℝ) (W : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∃ z ∈ latticeSites 0 u ∩ Icc (b+u) (c-u),
    (z-b ≤ s ∨ c-z ≤ s) ∧ |W z - splitChord W z b c| ≤ h

theorem measurableSet_rimContact (hu : 0 < u) (s h b c : ℝ) :
    MeasurableSet {W : ℝ → ℝ | rimContact u s h W b c} := by
  unfold rimContact
  rw [ofPred_exists]
  simp_rw [← exists_prop,ofPred_exists]
  refine MeasurableSet.biUnion (sampleSites_finite 0 (b+u) (c-u) hu).countable ?_
  intro z _
  refine MeasurableSet.iUnion fun _ => ?_
  unfold splitChord
  exact measurableSet_le (by fun_prop) measurable_const

end OracleCount.GridCone
