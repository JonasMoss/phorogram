module
public import Count.LocalCounts
public import Count.Blocks
import Mathlib.Tactic

/-! # Recording all the points in a window

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Keep the counts
on every measurable subset of the region. This retains multiplicities
and forgets the order of the observations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

abbrev LocalSets := {S : Set ℝ // MeasurableSet S}
abbrev LocalPoints := LocalSets → ℕ

def localRecord (A : Set ℝ) (w : Batch) (S : LocalSets) : ℕ := countIn (A ∩ S.val) w

theorem measurable_localRecord {A : Set ℝ} (ha : MeasurableSet A) :
    Measurable (localRecord A) :=
  measurable_pi_iff.mpr fun S => measurable_countIn (ha.inter S.property)

theorem localRecord_total (A : Set ℝ) (w : Batch) :
    localRecord A w ⟨univ,MeasurableSet.univ⟩ = countIn A w := by
  simp [localRecord]

theorem localRecord_outside (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ≥0)
    {A : Set ℝ} (ha : MeasurableSet A) :
    IndepFun (localRecord A) (countIn Aᶜ) (poissonSample P r) :=
  indep_complement P r (S := fun S : LocalSets => A ∩ S.val) ha
    (fun S => ha.inter S.property) (fun _ => inter_subset_left)

end OracleCount.GridCone
