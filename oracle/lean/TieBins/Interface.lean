module

public import TameBins.Measurable
import Mathlib.Tactic

/-!
# Two best histograms for a strictly monotone density: statement

A strictly monotone density has no free cuts. Still, two different histograms can both be best with
positive probability, even if the density is analytic. Written proof: `oracle/notes/ties.md`,
Theorem 1, here for `j = n - 1`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TieBins
open TameBins

/-- **Ties exist.** For each `n ≥ 2` there is a positive, strictly decreasing density on [0,1],
equal to a function that is analytic on the whole line, for which with positive probability one best
histogram has one occupied bin and another one has at least two. -/
def TiesExist : Prop := ∀ n : ℕ, 2 ≤ n → ∃ f g : ℝ → ℝ, Density f ∧ IsDomain f (Icc 0 1) ∧
  AnalyticOnNhd ℝ g univ ∧ EqOn f g (Icc 0 1) ∧ StrictAntiOn f (Icc 0 1) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, 0 < f x) ∧
  0 < (samples f n).real {X | least f (Icc 0 1) X = 1 ∧ 2 ≤ greatest f (Icc 0 1) X}

end TieBins
