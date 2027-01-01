import Survey.SpikeDensity

/-! # Check of `Survey/SpikeDensity.lean` -/

open MeasureTheory
noncomputable section
namespace Survey

/-- Such classes exist, also with an exponent above 0.553: α = 1 and p = 9/10 have b = 1/9 and the exponent 2/3. So the
density is not in them, for any L. -/
example {L : ℝ} (hL : 0 < L) : ¬ StepClass 1 (9/10) L spiked := fun h => by
  have := spiked_step_class hL h
  norm_num at this

/-- The density is between 0 and 2 and integrates to 1. -/
example : (∀ x, 0 ≤ spiked x ∧ spiked x ≤ 2) ∧ ∫ x in (0:ℝ)..1, spiked x = 1 :=
  ⟨fun x => ⟨spiked_class.nonneg x, spiked_class.le x⟩, spiked_class.mass⟩

#print axioms spiked_exponent
#print axioms spiked_step_class
end Survey
