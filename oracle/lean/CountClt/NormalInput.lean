module

public import CountClt.Class
public import CountClt.IntervalMeas
public import Mathlib.Tactic

/-! # The lower bound for the variance as a statement

The interface between section 7 and section 8 of `oracle/notes/clt-lean.md`. `variance_lower`
proves `VarianceLow f`, and the normal limit uses it. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.CLT

/-- **Proposition 13, the lower bound.** The part that is linear in the sample size cannot explain
the variance. -/
def VarianceLow (f : ℝ → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win →
  ∀ β : ℝ, c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]

end OracleCount.CLT
