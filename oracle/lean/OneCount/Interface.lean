module

public import TameBins.Defs

/-!
# One number of bins for large samples: the statement

See `oracle/notes/unique-ends.md` and `oracle/notes/unique.md`. Let `f` be a tame density on the
line, a half-line or an interval `D`. Let it be continuous on `D`, positive inside of `D` and
constant on no interval. Then with probability tending to 1 all best histograms have the same number
of occupied bins. Examples are the normal, logistic, Cauchy and exponential densities, and the Beta
densities with parameters of at least 1 that are not uniform. Poles, jumps inside of `D` and zeros
inside of `D` are excluded.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OneCount
open TameBins

/-- `f` is positive inside of its domain and continuous on it, also at the finite ends, and no piece
of `f` is flat. -/
structure Plain (f : ℝ → ℝ) (D : Set ℝ) : Prop where
  shape : Shape f
  domain : IsDomain f D
  cont : ContinuousOn f D
  pos : ∀ x ∈ interior D, 0 < f x
  noFlat : ∀ J, ¬ IsFlat f J

/-- **One number of bins.** With probability tending to 1 the least and the greatest number of
occupied bins of the best histograms are equal. -/
def OneNumber : Prop := ∀ (f : ℝ → ℝ) (D : Set ℝ), Plain f D →
  Tendsto (fun n : ℕ => (samples f n).real {X | least f D X ≠ greatest f D X}) atTop (𝓝 0)

end OneCount
