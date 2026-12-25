module

public import Rigid.Interface

/-!
# All best histograms are one function: the statement

See `oracle/notes/unique.md`, Theorem 1. The density is positive and twice continuously
differentiable on [0,1]. Nothing else is asked: it may be constant on intervals, or change its
direction infinitely often. Two best histograms can then still have different knots, but only at
places where a bin is cut into bins of the same height.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OneFunction
open FreeCuts Rigid

/-- The histogram with the knots `s` as a function: at `x` it is the height of the bin `[p, q)`
that contains `x`, and 0 outside of all bins. -/
def histogram (n : ℕ) : List Knot → ℝ → ℝ
  | p :: q :: s, x => if p.1 ≤ x ∧ x < q.1 then height n p q else histogram n (q :: s) x
  | _, _ => 0

/-- **One function.** If `f > 0` is twice continuously differentiable on [0,1], then all best
histograms are the same function, with a probability of at least `1 - C exp(-c n^(1/6))`. The bound
of the probability is for the outer measure. -/
def OneHistogram : Prop := ∀ (f f' f'' : ℝ → ℝ), Smooth2 f f' f'' →
  ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (sampleLaw f n).real
      {X | ¬ ∀ s s', IsOptimal f X s → IsOptimal f X s' → histogram n s = histogram n s'} ≤
        C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))

end OneFunction
