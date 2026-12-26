module

public import JumpRisk.Fit
public import JumpRisk.Oracle.Main
public import JumpRisk.Tree.Main

/-! # One histogram rule with the oracle's constant for every density of bounded variation -/

@[expose] public section
namespace OracleCount.JumpRisk

/-- **One rule for all densities of bounded variation on [0,1].** The histogram is fitted to least
squares lines on a dyadic tree, which is chosen from the same sample. -/
theorem oneRule : OneRule := oneRule_of oracleLimit onePilot

end OracleCount.JumpRisk
