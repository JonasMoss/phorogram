module

public import RegularSecond.Aggregate.PhaseExpansion
public import RegularSecond.Aggregate.PhaseDiagMean

/-! # Shifted spline error and simultaneous residual conditions -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases.Moving
open LineSpline

def exc (b : ℕ → ℝ) (f v d : ℝ → ℝ) (c : ℝ) (e : ℝ → ℝ) (r : ℕ → ℝ) (n m : ℕ) : ℝ :=
  2 * crossAt (b m) f (1 / m) e + 2 * r m - sig v d (gap4 c n) / (6 * bestCount (LineSpline.pr v) n ^ 2)

/-- What is used about a sample. e is the error of the pilot. -/
structure Fine (b : ℕ → ℝ) (f v : ℝ → ℝ) (c τ : ℝ) (n : ℕ) (g d : ℝ → ℝ) (r : ℕ → ℝ) : Prop where
  err : Err univ (gap4 c n) f v g d
  slim : nrm d ≤ (n:ℝ) ^ (-(1 / 8) + 1 / 200 : ℝ)
  rand : ∀ m ∈ menu n, |r m| ≤ 2 * (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) + τ * (fac c n m * Shift.spread (b m) f (1 / m))

end OracleCount.RegularSecond.Aggregate.Phases.Moving
