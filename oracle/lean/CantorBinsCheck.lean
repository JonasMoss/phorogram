import CantorBins

/-! Two densities on [0,1], constant on no interval, for which the limit theorems for tame densities
fail. The statements are in `CantorBins/Interface.lean`. -/

open CantorBins

#check (stable : Stable)
#check (close_laws : CloseLaws)
#check (slow_slope : SlowSlope)
#check (two_limits : TwoLimits)
#check (smoothLargeGap : SmoothLargeGap)

#print axioms stable
#print axioms close_laws
#print axioms cantor
#print axioms slow_slope
#print axioms two_limits
#print axioms smoothLargeGap
#print axioms Stair.staircase
#print axioms Bumps.top_close
