module

public import TameBins.EdgeAll
public import TameBins.EdgeError
public import TameBins.NormalPlain

/-!
# The normal limit

`normalLimit : NormalLimit`: the statement in `Goals.lean` for every density in `Shape`, with poles
and tails of every order. `normalLimit_classic` is the case without flat intervals: the least and
the greatest count both have the limit `N(0, v)`, with one `v` for all densities.
-/

open scoped NNReal
@[expose] public section
namespace TameBins

/-- Short arms at critical ends have a small variance. -/
theorem Zone.armCritical : Zone.ArmCritical := Edge.armCritical_of_error Edge.edgeError

/-- Short arms at all special points and at all ends of the line have a small variance. -/
theorem Rest.armSmall : Rest.ArmSmall :=
  Zone.armSmall_of_parts Zone.armPlain Zone.armThin Zone.armCritical

/-- **The normal limit** for all densities in `Shape`. -/
theorem normalLimit : NormalLimit := Rest.normalLimit_of_armSmall Rest.armSmall

/-- **The normal limit without flat intervals**, for the least and for the greatest count. The
variance `v` is the same for all densities. -/
theorem normalLimit_classic : ∃ v : ℝ≥0, 0 < v ∧ ∀ f D, Shape f → IsDomain f D →
    Flats f (fun k : Fin 0 => k.elim0) → ClassicLimit v f D := by
  obtain ⟨v, hv, h⟩ := normalLimit
  exact ⟨v, hv, fun f D hf hD h0 => HasNormalLimit.classic (h f D hf hD) hf h0⟩

end TameBins
