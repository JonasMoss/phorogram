module
public import GridCounts.StableVisitFlipMoment
import Mathlib.Tactic

/-! # Counting exchange masks with a large signed sum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At tilt b/V every mask in the set contributes at least exp (b²/V).
The bound on the sum of squared differences is needed only when at
least one mask qualifies.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_flip_tail {ι : Type*} [Fintype ι] (x : ι → ℝ) (I : Finset (ι → Bool))
    {b V : ℝ} (hb : 0 < b) (hV : 0 < V)
    (h : ∀ f ∈ I, b ≤ (∑ i, if f i then -x i else x i) ∧ (∑ i, (x i)^2) ≤ V) :
    (I.card:ℝ) ≤ (2:ℝ)^Fintype.card ι * exp (-(b^2/(2*V))) := by
  rcases I.eq_empty_or_nonempty with rfl|⟨f,hf⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  let s := b/V
  have hs : 0 < s := by unfold s; positivity
  apply le_of_mul_le_mul_right _ (exp_pos (s*b))
  calc
    _ = ∑ _ ∈ I, exp (s*b) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ g ∈ I, exp (s * ∑ i, if g i then -x i else x i) :=
      sum_le_sum fun g hg => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h g hg).1 hs.le)
    _ ≤ ∑ g : ι → Bool, exp (s * ∑ i, if g i then -x i else x i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ (2:ℝ)^Fintype.card ι * exp (s^2/2 * ∑ i, (x i)^2) := visit_flip_moment x s
    _ ≤ (2:ℝ)^Fintype.card ι * exp (s^2/2 * V) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (h f hf).2 (by positivity))) (by positivity)
    _ = _ := by
      rw [mul_assoc,← exp_add]
      congr 2
      unfold s
      field_simp
      ring

end OracleCount.GridCone
