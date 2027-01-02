module

public import MenuSharp.Gap

/-! # No menu of allowed cuts beats the sharp constant

`menu_gap` (Gap.lean): a normal walk with r allowed cuts per unit length costs at least C + c'/√r per
unit length, for every c' below `lawC`, for all large r and wherever the cuts are. `menu_sharp`: the
same for histograms. `menu_score_attains` (PhiFinite/LawFinal.lean) has menus with the same first
order. The entry is section 3 of oracle/entries/oracle-loss.md, the proof on paper with the steps of
this proof is oracle/notes/uneven-menus.md. -/

open MeasureTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk GeneralPilot GridGeneral ScoreWeight MenuLower PhiFinite

/-- **Every menu, however uneven, pays at least the sharp constant.** M is the set of allowed cuts. It
is fixed before the sample is seen and has at most l n^(1/3) points. The least loss over the
histograms with cuts in M ∪ {0, 1} has the mean on the right. First l is large, then n, for all M at
once. -/
theorem menu_sharp {f : ℝ → ℝ} (hf : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ M : Finset ℝ, (M : Set ℝ) ⊆ Icc 0 1 →
      (M.card : ℝ) ≤ l * (n:ℝ)^(1/3:ℝ) →
      freeConst f + (lawC * (scoreJ f)^(3/2:ℝ) - ε)/√l ≤
        (n:ℝ)^(2/3:ℝ) * ∫ X, knotLoss f X (M ∪ {0,1}) ∂sampleLaw f n :=
  menu_lower_of_gap lawC_pos (fun _ h0 h1 => menu_gap h0 h1) hf hε

end OracleCount.MenuSharp
