module
public import GridCounts.StableVisitCrossJoin
public import GridCounts.StableCrossNested
import Mathlib.Tactic

/-! # Cutting at a nested crossing

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Both sides of a cut use two edges, so the signed price cancels.
At a nested crossing the decrease in bias alone pays for the cut.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_fee_symm (F : ℝ → ℝ → ℝ) (a b c d : ℝ) :
    visitCrossFee F a b c d = visitCrossFee F c d a b := by
  unfold visitCrossFee
  rw [add_comm (F a d),add_comm (F a b)]

theorem visit_nested_fee {W : ℝ → ℝ} {a b c d : ℝ} (p : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hsign : (W b - splitChord W b a d)*(W c - splitChord W c a d) ≤ 0) :
    visitCrossFee (fee W id p) a d b c ≤ 0 := by
  let u := W b - splitChord W b a d
  let v := W c - splitChord W c a d
  change u*v ≤ 0 at hsign
  have h₁ : v^2/(c-a) ≤ v^2/(c-b) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hbc) (by linarith only [hab])
  have h₂ : u^2/(d-b) ≤ u^2/(c-b) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hbc) (by linarith only [hcd])
  have h₃ : v^2/(c-b)+u^2/(c-b) ≤ (v-u)^2/(c-b) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hsign]) (sub_nonneg.mpr hbc.le)
  have h₄ : 0 ≤ (b-a)*(d-c)*((b-a)+2*(c-b)+(d-c))/4 := by
    have hA := sub_pos.mpr hab
    have hB := sub_pos.mpr hbc
    have hC := sub_pos.mpr hcd
    positivity
  have he := nested_eq W hab hbc hcd
  change _ = _ + (v-u)^2/(c-b) - v^2/(c-a) - u^2/(d-b) at he
  unfold visitCrossFee
  unfold fee at he ⊢
  linarith only [he,h₁,h₂,h₃,h₄]

end OracleCount.GridCone
