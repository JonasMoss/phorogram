module

public import OneFunction.Interface

/-!
# The density `2x`: the statement

See `oracle/notes/unique.md`, Lemma H and Theorem 4. For `f(x) = 2x` on [0,1] ties do not happen:
for every number of observations the best histogram is almost surely unique. As a list of knots it is
unique up to knots inside of the empty part in front of the first bin. So the statement is about the
function and about the number of occupied bins.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace LinearZero
open FreeCuts OneFunction

/-- The density `2x` on [0,1]. -/
def ramp : ℝ → ℝ := (Icc 0 1).indicator fun x => 2 * x

/-- **No ties for `2x`.** For every `n`, almost surely all best histograms are the same function and
have the same number of occupied bins. -/
def RampUnique : Prop := ∀ n : ℕ, ∀ᵐ X ∂sampleLaw ramp n,
  (∀ s s', IsOptimal ramp X s → IsOptimal ramp X s' → histogram n s = histogram n s') ∧
    mMin ramp X = mMax ramp X

end LinearZero
