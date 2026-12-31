module
public import GridCounts.StableVisitCubeMoment
public import GridCounts.StableVisitCubeDistance
import Mathlib.Tactic

/-! # Exchange masks without near complements

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the distance to the family of masks. Its exponential moment
controls all pairs with one mask in the family and the other in the
complemented family. The weights can vanish on inactive sites.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem visit_cube_tail {ι : Type*} [Fintype ι] (A : Finset (ι → Bool)) (w : ι → ℝ)
    {b V : ℝ} (hb : 0 < b) (hV : 0 < V) (hw : ∀ i, 0 ≤ w i)
    (hc : A.Nonempty → ∑ i, (w i)^2 ≤ V)
    (h : ∀ f ∈ A, ∀ g ∈ A, b ≤ ∑ i, if f i = g i then w i else 0) :
    (A.card:ℝ) ≤ (2:ℝ)^Fintype.card ι * exp (-(b^2/(2*V))) := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · rw [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨D,hd,hz,hm⟩ := visit_cube_distance w hw A ha
  let B := A.image visitCompl
  let s := 2*b/V
  have hs : 0 < s := by unfold s; positivity
  have hB (f) (hf : f ∈ B) : b ≤ D f := by
    obtain ⟨f,hfa,rfl⟩ := mem_image.mp hf
    obtain ⟨g,hg,he⟩ := hm (visitCompl f)
    rw [he]
    refine (h f hfa g hg).trans_eq (sum_congr rfl fun i _ => ?_)
    unfold visitCompl
    cases f i <;> cases g i <;> simp
  have hm' : (A.card:ℝ)^2 * exp (s*b) ≤
      ∑ f, ∑ g, exp (s*(D f-D g)) := by
    have he : (A.card:ℝ)^2 * exp (s*b) = ∑ _ ∈ B, ∑ _ ∈ A, exp (s*b) := by
      simp only [B,sum_const,nsmul_eq_mul,card_image_of_injective _ visitCompl_injective]
      ring
    rw [he]
    refine le_trans (sum_le_sum (s:=B) (g:=fun f => ∑ g, exp (s*(D f-D g))) ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
    intro f hf
    refine le_trans (sum_le_sum (s:=A) (g:=fun g => exp (s*(D f-D g))) ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
    intro g hg
    rw [hz g hg,sub_zero,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hB f hf) hs.le
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (exp_pos (s*b))
  refine (hm'.trans (visit_cube_moment D w s hd)).trans ?_
  rw [mul_pow,← Real.exp_natCast_mul,← pow_two]
  rw [mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (hc ha) (by positivity : 0 ≤ s^2/4)).trans_eq ?_
  unfold s
  push_cast
  field_simp
  ring

end OracleCount.GridCone
