module

public import TameBins.RestWindow
public import TameBins.FlatTheorem

/-!
# The normal limit from the arms alone

The parts of `RestSmall` on windows (`Rest.windowClose`) and on flat intervals
(`FlatPiece.flat_compare`) are proved. What is left is `Rest.ArmSmall`, on short arms at the special
points and at the ends of the line.
-/

@[expose] public section
namespace TameBins.Rest

theorem restSmall_of_armSmall (hA : ArmSmall) : RestSmall :=
  restSmall_of_arms hA FlatPiece.flat_compare

/-- **The normal limit** follows from the statement on short arms. -/
theorem normalLimit_of_armSmall (hA : ArmSmall) : NormalLimit :=
  normalLimit_of_arms_flat hA FlatPiece.flat_compare

end TameBins.Rest
