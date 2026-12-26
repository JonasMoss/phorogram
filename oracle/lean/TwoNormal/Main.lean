module

public import TwoNormal.JoinSecond
public import TwoNormal.TowerMain
public import TwoNormal.BumpMain
public import TwoNormal.CountMain
public import TwoNormal.FewEnd
public import TwoNormal.LawMain
public import TwoNormal.LinesMain
public import TwoNormal.NearLaw
public import TwoNormal.OuterMain
public import TwoNormal.PinMMain
public import TwoNormal.PlainCount
public import TwoNormal.TieMain
import Mathlib.Tactic

/-!
# The theorem from its parts

`twoVariances_of_stages`: the last step of the proof. `twoVariances_of_parts`: the theorem from the
parts in `TwoNormal.Interface`, by `firstStage`, `flatCount` and `secondStage`.
`twoVariances_of_rest`: the same with the proved parts put in. Its hypotheses are what is open.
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

/-- **The theorem from all parts.** -/
theorem twoVariances_of_parts (hB : Bumped) (hNL : NearLaw) (hPC : PlainCount) (hO : OuterCount)
    (hF : FlatFew) (hL : FlatLines) (hD : Decision) (hC : LineCount) (hP : PinMoments)
    (hT : NoTie) (hLL : LawLimit) (hTo : Tower) : TwoVariances :=
  twoVariances_of_stages hP hB (firstStage hNL hPC)
    (secondStage hO hF (flatCount hF hL hD hT hC hB) hLL hNL hB) hTo

/-- **The theorem from the part that is still open.** -/
theorem twoVariances_of_rest (hD : Decision) : TwoVariances :=
  twoVariances_of_parts bumped_all nearLaw plainCount outerCount Few.flatFew Lines.flatLines hD
    lineCount pinMoments Ties.noTie lawLimit tower

end TwoNormal
