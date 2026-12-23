module

public import PhiFinite.SumsUpper
public import PhiFinite.SumsLower
public import PhiFinite.SumsAbove
public import PhiFinite.SumsBelow
public import PhiFinite.EndsSmall
import Mathlib.Tactic

/-! # The sums over the windows, and the law

9.10 and 9.11 of `oracle/notes/phi-law-finite.md`. The three claims of `window_sums` are proved
in `SumsUpper`, `SumsLower`, `SumsAbove` and `SumsBelow`, with the order of the constants fixed
by `InOrder`. With `ends_small_all` they give `LocalLaw` and the law. -/

@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- **The sums over the windows.** -/
theorem window_sums : WindowSums :=
  window_sums_of (kink_half_of kink_upper_of (kink_lower_of level_means))
    (sum_above_of kink_upper_of level_means) (sum_below_of kink_upper_of level_means)

/-- Proposition 4. -/
theorem local_law : LocalLaw := local_law_of window_sums ends_small_all

/-- **The law**, with no hypotheses. -/
theorem phi_law : ∃ c : ℝ, 0 < c ∧ ScoreWeight.PhiLaw c := phi_law_sums window_sums ends_small_all

end OracleCount.PhiFinite
