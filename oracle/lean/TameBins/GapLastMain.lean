module

public import TameBins.GapLastDifferMain
public import TameBins.GapLastAgree
public import TameBins.GapLastNear
public import TameBins.GapLastTip
public import TameBins.GapBaseMain

/-!
# The gap law

All statements of `GapLastInterface` are proved, so `gapLaw : GapLaw` holds for all densities of the
class. See `oracle/notes/gap-critical-lean.md`.
-/

@[expose] public section
namespace TameBins.Last

/-- The gap at critical ends with an analytic density. -/
theorem gapAnalytic : Agree.GapAnalytic :=
  gapAnalytic_of_parts nearEnd (sureAgree_of chainLeast chainDiffer) noEmpty tipKnot Base.baseKnot

/-- **The gap law.** -/
theorem gapLaw : GapLaw := Agree.gapLaw_of_analytic gapAnalytic

end TameBins.Last
