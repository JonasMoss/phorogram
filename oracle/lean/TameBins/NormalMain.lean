module

public import TameBins.NormalAssembly
public import TameBins.NormalWindow
public import TameBins.FlatMain
import Mathlib.Tactic

/-!
# The normal limit from the bound for the rest

The limit in the windows is `window_normal`, and the limit on the flat intervals is
`FlatPiece.flat_limit`. So `NormalLimit` follows from `RestSmall` alone.
-/

@[expose] public section
namespace TameBins

/-- **`RestSmall` implies `NormalLimit`.** -/
theorem normalLimit_of_rest (hR : RestSmall) : NormalLimit := by
  obtain ⟨v, hv, hW⟩ := Normal.window_normal
  exact normalLimit_of_parts hv hW FlatPiece.flat_limit hR

end TameBins
