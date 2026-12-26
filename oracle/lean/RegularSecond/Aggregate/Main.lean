module

public import RegularSecond.Aggregate.Distance
public import RegularSecond.Aggregate.Gain
public import RegularSecond.Aggregate.PhasePaper
public import RegularSecond.Aggregate.PhaseExcess
public import RegularSecond.Aggregate.PhaseExceptional
public import RegularSecond.Aggregate.PhaseLocalizationRate
public import RegularSecond.Aggregate.PhaseAttainment

/-! # Hindsight recovery and gain for the empirical spline ensembles -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

/-- The full empirical spline ensemble on the line or positive half-line,
with fixed anchor, including the trace penalty and cross-validation. -/
theorem exact_empirical_line
    {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) {f f' : ℝ → ℝ}
    (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') (ht : Integrable f' ∨ LogMoment f (1/2))
    {ι : Type} {s : Finset ι} (hne : s.Nonempty) (K : Kernels ι)
    (hk : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      SplineKernel Ω (c * (n:ℝ) ^ (-(1/4) : ℝ)) (K i n)) :
    Exact f (empiricalLine s K) :=
  empiricalLine_exact exact_choice_line hΩ hf hs ht hne K hk

/-- Same theorem for the score without pilot squared norms. -/
theorem exact_cross_line
    {Ω : Set ℝ} (hΩ : Ω ∈ lineDomains) {f f' : ℝ → ℝ}
    (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') (ht : Integrable f' ∨ LogMoment f (1/2))
    {ι : Type} {s : Finset ι} (hne : s.Nonempty) (K : Kernels ι)
    (hk : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      SplineKernel Ω (c * (n:ℝ) ^ (-(1/4) : ℝ)) (K i n)) :
    Exact f (crossScore s K) :=
  cross_exact hf hk (exact_empirical_line hΩ hf hs ht hne K hk)

/-- Only the global component of the bounded selector. For the full rule see
`exact_empirical_unit`. -/
theorem exact_global {f f' : ℝ → ℝ} (hf : UnitDensity f f') : Exact f globalScore :=
  global_exact exact_choice_unit hf

end OracleCount.RegularSecond.Aggregate
