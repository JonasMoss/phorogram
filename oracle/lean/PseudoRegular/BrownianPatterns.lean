module

public import PseudoRegular.BrownianFour
public import PseudoRegular.LastZero
import Mathlib.Tactic

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

/-- Critical patterns at a fixed level. The same event works for every
finite list chosen after observing the Brownian path. -/
theorem brownian_patterns {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) (b : ℝ) :
    ∀ᵐ ω ∂P, let Z := {x ∈ Icc (0:ℝ) 1 | W x.toNNReal ω = b}
      NoFour Z ∧
      (∀ z, IsLeast Z z → ∀ s : ℝ, 0 < s → z+s ∈ Z → z+2*s ∉ Z) ∧
      (∀ z, IsGreatest Z z → ∀ s : ℝ, 0 < s → z-s ∈ Z → z-2*s ∉ Z) ∧
      ∀ B, KnotsIn B Z → 2 * runs B = B.card + (singleBins B).card := by
  filter_upwards [brownian_noFour h b,first_zero_exclusion h b,last_zero_exclusion h b]
    with ω hf hl hr
  intro Z
  have hz : NoFour Z := by
    have hi : Z ⊆ {t : ℝ | 0 ≤ t ∧ W t.toNNReal ω = b} := fun _ hx => ⟨hx.1.1,hx.2⟩
    exact fun x s hs h0 h1 h2 h3 => hf x s hs (hi h0) (hi h1) (hi h2) (hi h3)
  exact ⟨hz,hl,hr,fun _ hb => hz.runs_eq hb⟩

end OracleCount.PseudoRegular
