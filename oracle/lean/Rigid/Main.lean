module

public import Rigid.CommonKnots
public import Rigid.Rigidity
public import Rigid.Agree
public import Rigid.Unique

/-! # Agreement between shared knots -/

@[expose] public section
namespace Rigid

/-- **Agreement.** Let `f > 0` be twice continuously differentiable on [0,1]. Almost surely all best
histograms agree between two shared knots that are close, if `f` is strictly monotone there and
there are enough observations. -/
theorem agreement : Agreement := agreement_of common_knots rigidity

end Rigid
