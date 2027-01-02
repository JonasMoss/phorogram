module
public import RegularSecond.Split.Pattern
public import RegularSecond.Split.Transfer

/-! # Joint menu separation

The same increasing sequence of sample sizes witnesses the two value limits
and both cost divergences for every eligible family in a given direction.
All four quantities for the anchored families are identical on the two
line domains when the density is extended by zero. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split

open LineFormula LineValues

variable {f v : ℝ → ℝ}

/-- The four conclusions of the menu comparison along specified sample sizes. -/
def Along (rev : Bool) (B : Family) (f v : ℝ → ℝ) (u : ℕ → ℕ) : Prop :=
  Tendsto (fun i => lineValue (narrow rev B) f v (u i)) atTop (𝓝 0) ∧
  Tendsto (fun i => lineValue (wide rev B) f v (u i)) atTop (𝓝 1) ∧
  Tendsto (fun i => menuCost integerGrids B f v (u i)) atTop atTop ∧
  Tendsto (fun i => ((∫ X, bestLoss integerGrids f X ∂sampleLaw f (u i)) -
    ∫ X, bestLoss B f X ∂sampleLaw f (u i)) / lineScale f v (u i)) atTop atTop

/-- One subsequence for all eligible standard menus in this direction. -/
theorem joint {rev : Bool} (hf : ∀ Ω ∈ lineDomains, LineH1 Ω f v) (hk : HasCompactSupport f)
    (hs : LineValues.Swings f v (fun R d N => ∀ B, Allowed rev B → Both rev B R d N)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ B, Allowed rev B → B ∈ lineFamilies univ → Along rev B f v u := by
  have hΩ : (univ : Set ℝ) ∈ lineDomains := Or.inl rfl
  have h := hf _ hΩ
  have hm := logMoment_of_compact h.integrable hk (show (0:ℝ) ≤ 1/4 by norm_num)
  obtain ⟨u, hu, hcommon⟩ := Transfer.shared (rev := rev) hΩ h hs
  refine ⟨u, hu, fun B ha hB => ?_⟩
  obtain ⟨hp, hb, hc⟩ := hcommon B hB (fun _ _ _ q => q B ha)
  exact ⟨hp, hb, hc, Transfer.expected_of_cost hΩ h hB hm hu hc⟩

end OracleCount.RegularSecond.Split
