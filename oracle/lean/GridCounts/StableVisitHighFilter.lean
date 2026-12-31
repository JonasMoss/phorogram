module
public import Mathlib.Tactic

/-! # Selecting ends with a fixed proportion of high vertices

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Pay for all discarded ends at once by applying the subfamily
estimate to exactly those that fail at least one of the two tests.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone




variable {ι : Type} {I : Finset ι} {g w h l : ι → ℝ} {F ζ D E N : ℝ}

/-- The first test requires many high knots. The second limits low
returns on the entire parent piece, relative to those high knots. -/
theorem visit_high_filter (hF : 1 ≤ F) (hz : 0 < ζ)
    (hg : ∀ i ∈ I, g i ≤ w i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hl : ∀ i ∈ I, 0 ≤ l i) (he : ∑ i ∈ I, l i ≤ E)
    (hc : ∀ J ⊆ I, ∑ i ∈ J, w i ≤ D + 2*F*∑ i ∈ J, h i)
    (hn : N + (2*D + (4*F/ζ)*E) ≤ ∑ i ∈ I, g i) :
    N ≤ ∑ i ∈ I with w i ≤ 4*F*h i ∧ l i ≤ ζ*h i, g i := by
  let P i := w i ≤ 4*F*h i ∧ l i ≤ ζ*h i
  let J := I.filter fun i => ¬ P i
  have hJ : J ⊆ I := filter_subset _ _
  have hf := zero_lt_one.trans_le hF
  have h₁ : ∑ i ∈ J, 4*F*h i ≤ ∑ i ∈ J, (w i + (4*F/ζ)*l i) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    by_cases h' : w i ≤ 4*F*h i
    · have hle := le_of_not_ge (show ¬ l i ≤ ζ*h i from fun h => hn ⟨h',h⟩)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4*F/ζ)
      rw [← mul_assoc,div_mul_cancel₀ _ hz.ne'] at hmul
      exact hmul.trans (le_add_of_nonneg_left (hw i hi))
    exact (le_of_not_ge h').trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (hl i hi)))
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hJ
    (fun i hi _ => hl i hi)).trans he) (by positivity : 0 ≤ 4*F/ζ)
  have h₃ := sum_le_sum (s:=J) (fun i hi => hg i (hJ hi))
  have hj : (∑ i ∈ J, g i) ≤ 2*D + (4*F/ζ)*E := by
    linarith only [hc J hJ,h₁,h₂,h₃]
  rw [← sum_filter_add_sum_filter_not I P] at hn
  exact le_of_add_le_add_right (hn.trans (add_le_add le_rfl hj))


end OracleCount.GridCone
