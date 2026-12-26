module

public import JumpRisk.Line.Main
public import JumpRisk.LineTree.Main
public import JumpRisk.LineFit

/-! # One rule for every density of bounded variation, on the line and on the half-line -/

@[expose] public section
namespace OracleCount.JumpRisk

/-- **One histogram rule has the oracle's constant** for every density of bounded variation on
the line. No condition on the support, the tails or the moments. -/
theorem lineOneRule : LineOneRule := lineOneRule_of lineOracleLimit lineOnePilot

/-- **The same on the half-line**, with bins in [0,∞). -/
theorem halfOneRule : HalfOneRule := halfOneRule_of halfOracleLimit lineOnePilot

end OracleCount.JumpRisk
