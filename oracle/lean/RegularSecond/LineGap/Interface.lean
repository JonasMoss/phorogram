module

public import RegularSecond.GoalsLineExact

/-! # What the folder on near ties on ℝ and [0,∞) offers

Statements only. `GapLineInteger` is the integer menu: best and second best loss over all integers
$m\ge1$ differ by more than $\theta_n$ with probability tending to 1, whenever
$\theta_n=o(\sqrt{m_0}/(n\sqrt{\log n}))$. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

/-- $\sqrt{m_0}/(n\sqrt{\log n})$ -/
def gapScale (f' : ℝ → ℝ) (n : ℕ) : ℝ := √(lineCount f' n) / (n * √(log n))

/-- m is best among the integers ≥ 1, and k has at most θ more loss. -/
def Second {n : ℕ} (f : ℝ → ℝ) (θ : ℝ) (X : Fin n → ℝ) (m k : ℕ) : Prop :=
  0 < m ∧ 0 < k ∧ m ≠ k ∧ (∀ j, 0 < j → lossAt f m X ≤ lossAt f j X) ∧
    lossAt f k X ≤ lossAt f m X + θ

/-- The gap on the integer menu. -/
def GapLineInteger : Prop := ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → ∀ θ : ℕ → ℝ,
  (∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, θ n ≤ ε * gapScale f' n) →
    Tendsto (fun n : ℕ => sampleLaw f n {X | ∃ m k, Second f (θ n) X m k}) atTop (𝓝 0)

end OracleCount.RegularSecond.LineGap
