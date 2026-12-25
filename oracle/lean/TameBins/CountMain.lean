module

public import TameBins.WindowLaw
public import TameBins.FewFinal
public import TameBins.ExhaustMain
public import TameBins.FiniteMain
public import TameBins.TameShape

/-!
# The number of bins and the Borel law for finite `∫ (f |f'|)^(1/3)`
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace TameBins

/-- **The count law.** If `f` has finitely many pieces and regular ends, `f' ≠ 0` somewhere, and the
integral of `(f |f'|)^(1/3)` is finite, then all best histograms have about
`κ n^(2/3) ∫ (f |f'|)^(1/3)` bins, and the numbers of observations in them follow the Borel law.
The density may be unbounded, and the line, the half-line and intervals are included. -/
theorem count_law : CountLaw :=
  assembly_goal window_goal few_goal flat_goal exhaust_goal

/-- **The count law for tame densities**: the first hypothesis holds for every density that is
definable in an o-minimal structure. -/
theorem tame_count_law.{u, v} : ∃ κ : ℝ, 0 < κ ∧
    ∀ (L : FirstOrder.Language.{u, v}) [L.Structure ℝ], OMinimal L → ∀ f D, DefinableFun L f →
      Density f → IsDomain f D → (∃ x, deriv f x ≠ 0) → Integrable (rate f) →
        0 < ∫ x, rate f x ∧ ∀ ε : ℝ, 0 < ε → Likely f D fun n c =>
          |(c.length : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) - κ * ∫ x, rate f x| ≤ ε ∧
            ∑' k, |share c (k + 1) - OracleCount.borelMass (k + 1)| ≤ ε := by
  obtain ⟨κ, hκ, h⟩ := count_law
  exact ⟨κ, hκ, fun L _ hL f D hf hd => h f D (tame_shape L hL f hf hd)⟩

end TameBins
