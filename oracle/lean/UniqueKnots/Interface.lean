module

public import OneFunction.Interface

/-!
# One best list of knots: the statements

See `oracle/notes/unique.md`, Theorem 2. By `OneFunction.one_histogram` all best histograms are one
function. They can still differ by free cuts: knots between bins of the same height. At a free cut
`f` has the same mean over both bins, so a turning point of `f` is inside.

* `KnotAtObservation` (Lemma G): with high probability every best histogram has a knot at an
  observation, in each given interval on which `f` is steep.
* A free cut at a turning point is almost surely impossible if the histogram has a knot at an
  observation (Lemma F).
* `OneList`: so with high probability the best histogram is unique as a list of knots.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace UniqueKnots
open FreeCuts Rigid

/-- `f` is strictly monotone between neighbouring points of a finite set. -/
def FiniteTurns (f : ℝ → ℝ) : Prop := ∃ Z : Finset ℝ, ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
  (∀ z ∈ Z, z ∉ Ioo a b) → StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)

/-- **A knot at an observation.** Let `f' ≠ 0` on `[u, v]`, inside of (0,1). With high probability
every best histogram has a knot in `[u, v]` at an observation. The bound of the probability is for
the outer measure. -/
def KnotAtObservation : Prop := ∀ (f f' f'' : ℝ → ℝ), Smooth2 f f' f'' →
  ∀ u v : ℝ, 0 < u → u < v → v < 1 → (∀ x ∈ Icc u v, f' x ≠ 0) →
  ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (sampleLaw f n).real
      {X | ∃ s, IsOptimal f X s ∧ ∀ z ∈ s, z.1 ∈ Icc u v → ∀ i, X i ≠ z.1} ≤
        C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))

/-- **One list of knots.** Let `f > 0` be twice continuously differentiable on [0,1] and strictly
monotone between finitely many turning points. Then the best histogram is unique as a list of knots,
with a probability of at least `1 - C exp(-c n^(1/6))`. -/
def OneList : Prop := ∀ (f f' f'' : ℝ → ℝ), Smooth2 f f' f'' → FiniteTurns f →
  ∃ C c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (sampleLaw f n).real {X | ¬ ∃! s, IsOptimal f X s} ≤
      C * Real.exp (-(c * (n : ℝ) ^ (1/6 : ℝ)))

end UniqueKnots
