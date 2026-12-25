module

public import TameBins.CriticalUnif
public import TameBins.CriticalTransportMain
public import TameBins.CriticalWindowMain
public import TameBins.CriticalCross
public import TameBins.CriticalCut
public import TameBins.CriticalCells
public import TameBins.CriticalTailMain
public import TameBins.CriticalShapeLimit
public import TameBins.CriticalRange
public import TameBins.CriticalLaw
public import TameBins.CriticalHigh
public import TameBins.CriticalContents
import Mathlib.Tactic

/-!
# The contents law

For every index `p ≥ 1` there is one law `π p` on the sizes 1, 2, 3, ..., continuous in `p`, such that
the shares of the bins with 1, 2, 3, ... observations in the optimal histogram tend to `π p` for every
density of index `p`. It is the law of the sparse limit at `p = 1` and the Borel law for `p ≥ 3/2`.

`critical_law` is the case of index exactly 3/2 with `∫ (f|f'|)^(1/3) = ∞`.
-/

open scoped ENNReal
noncomputable section
@[expose] public section

namespace OracleCount.LineCount

/-- The count law on the unit interval, uniform over nearby densities. -/
theorem unit_unif : UnitUnif := unit_unif_of transport_goal

end OracleCount.LineCount

namespace TameBins.Profile.Tails
open OracleCount.LineCount

theorem window_cut : WindowCut := window_cut_of unit_unif least_unif

/-- The law of the bins inside a cell with many observations. -/
theorem cell_goal : CellGoal := cell_of window_cut cut_arm no_cross cell_shape

theorem row_goal : RowGoal := row_of cell_goal tail_goal

/-- The Borel law at index 3/2, also when the integral is infinite. -/
theorem critical_law : CriticalLaw := critical_of row_goal range_goal

theorem profile_high : ProfileHigh := high_of row_goal

/-- The laws below 3/2 tend to the Borel law. -/
theorem laws_high : LawsHigh := laws_high_of profile_high

end TameBins.Profile.Tails

namespace TameBins

/-- **The contents law.** -/
theorem contents_law : ContentsLaw := Profile.Tails.contents_of Profile.Tails.critical_law
  Profile.Tails.laws_high

/-- **The contents law for tame densities.** One family of laws serves for all o-minimal structures
with the exponential function. -/
theorem tame_contents_law.{u, v} : ∃ π : ℝ≥0∞ → ℕ → ℝ,
    (∀ p, 1 ≤ p → (∀ k, 0 ≤ π p k) ∧ HasSum (fun k => π p (k + 1)) 1) ∧
    (∀ k, 1 ≤ k → π 1 k = sparse k) ∧
    (∀ p, 3 / 2 ≤ p → ∀ k, 1 ≤ k → π p k = OracleCount.borelMass k) ∧
    (∀ k, 1 ≤ k → ContinuousOn (fun p => π p k) (Set.Ici 1)) ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L → DefinableFun L Real.exp →
      ∀ f D, DefinableFun L f → Density f → IsDomain f D → (∃ x, deriv f x ≠ 0) →
        ∀ ε : ℝ, 0 < ε → Likely f D fun _ c =>
          ∑' k, |share c (k + 1) - π (index f) (k + 1)| ≤ ε :=
  Profile.Tails.tame_contents_of contents_law

end TameBins
