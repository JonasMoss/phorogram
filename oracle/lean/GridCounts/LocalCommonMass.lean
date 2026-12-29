module
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! # Mass shared by two nearby probability measures

For oracle/notes/ratio-one-general.md, §4, Lemma 4. The infimum of
the two measures has mass at least one minus the total variation
distance. The infimum formula allows arbitrary sets, so take a
measurable hull for the first measure before applying the bound.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem local_common_mass {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {e : ℝ}
    (h : ∀ E : Set Ω, MeasurableSet E → |P.real E - Q.real E| ≤ e) :
    1 - e ≤ (P ⊓ Q).real univ := by
  have : IsFiniteMeasure (P ⊓ Q) := isFiniteMeasure_of_le P inf_le_left
  rw [measureReal_def,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    Measure.inf_apply MeasurableSet.univ]
  refine le_sInf ?_
  rintro _ ⟨t,rfl⟩
  rw [inter_univ,inter_univ,ENNReal.ofReal_le_iff_le_toReal (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change 1 - e ≤ P.real t + Q.real tᶜ
  have ht := measurableSet_toMeasurable P t
  have hm := measureReal_mono (μ := Q) (compl_subset_compl.mpr (subset_toMeasurable P t))
  rw [measureReal_compl ht,probReal_univ] at hm
  have hp : P.real (toMeasurable P t) = P.real t := by
    rw [measureReal_def,measure_toMeasurable,measureReal_def]
  linarith [(abs_le.mp (h _ ht)).1]

end OracleCount.GridCone
