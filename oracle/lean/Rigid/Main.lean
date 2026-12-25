module

public import Rigid.CommonKnots
public import Rigid.Rigidity
public import Rigid.Agree
public import Rigid.Unique
public import Rigid.SharedKnots

/-! # Agreement between shared knots, and uniqueness

`unique_best`: the best histogram of a smooth, positive, strictly monotone density is unique, up to
a probability of C exp(-c n^(1/6)). -/

@[expose] public section
namespace Rigid

/-- **Agreement.** Let `f > 0` be twice continuously differentiable on [0,1]. Almost surely all best
histograms agree between two shared knots that are close, if `f` is strictly monotone there and
there are enough observations. -/
theorem agreement : Agreement := agreement_of common_knots rigidity

/-- **Uniqueness.** Let `f > 0` be twice continuously differentiable and strictly monotone on [0,1].
Then the best histogram is unique with a probability of at least `1 - C exp(-c n^(1/6))`. -/
theorem unique_best : UniqueBest := unique_of agreement shared_knots

end Rigid
