module

public import TwoNormal.Interface
import Mathlib.Tactic

/-!
# The theorem from its parts

`twoVariances_of_stages`: the last step of the proof. `FirstStage` and `SecondStage` follow from
the parts in `TwoNormal.Interface`.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal

/-- **The theorem from the two kinds of stages.** -/
theorem twoVariances_of_stages (hP : PinMoments) (hB : Bumped) (h1 : FirstStage)
    (h2 : ∀ (N : ℕ → ℕ) (s e₁ C : ℝ), StrictMono N → 0 < s → PinLaw N s e₁ C → SecondStage N s)
    (hT : Tower) : TwoVariances := by
  obtain ⟨N, s, e₁, C, hN, hs, hL⟩ := hP
  have hs0 : 0 < s := by linarith [Real.pi_lt_four]
  exact ⟨s, hs, hT N s hN hs0 hB h1 (h2 N s e₁ C hN hs0 hL)⟩

end TwoNormal
