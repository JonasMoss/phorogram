module

public import RegularSecond.GoalsLineExact
public import RegularSecond.Formula.Level

/-! # What the folder on the exact choice on ℝ and [0,∞) offers

* `exact_choice_line : ExactChoiceLine`, in `LineSpline.Main`.
* `NoiseUpperLine`, the sharp upper bound for the largest downward deviation of the loss over a small
  set of integers near m₀ (on [0,1] this is `Formula.noise_upper`). It is proved in
  `LineSpline.NoiseMain` as `noise_upper_line`, and used for sets of $m_0^{13/20}$ integers.
* `exists_kernel`, the existence of the spline, in `LineSpline.Exist`.

From other folders: `gap_line` and, for the least loss, `LineH1.sample_lower`. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.RegularSecond.Formula (lev)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

/-- With probability at least 1-ε, $M(m)-L(m)\le(\sqrt{\tfrac43\log|S|/\log m_0}+\varepsilon)\gamma_n$
for all m in S, for every set S of integers within $m_0/T$ of m₀. -/
def NoiseUpperLine : Prop := ∀ Ω ∈ lineDomains, ∀ f f' : ℝ → ℝ, LineH1 Ω f f' → ∀ ε > (0:ℝ),
  ∃ T : ℕ, 0 < T ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ m ∈ S, T * |(m:ℝ) - lineCount f' n| ≤ lineCount f' n) →
    sampleLaw f n {X | ∃ m ∈ S, (lev (lineCount f' n) S.card + ε) * lineScale f f' n <
      riskAt f n m - lossAt f m X} ≤ ENNReal.ofReal ε

end OracleCount.RegularSecond.LineSpline
