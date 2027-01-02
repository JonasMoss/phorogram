module
public import GridCounts.StableVisitCubeInequality
public import GridCounts.StableVisitCubeDistance
import Mathlib.Tactic

/-! # Near complements with different costs on the two masks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge unexchanged bits on either side. A mask may mark a different
subset of its bits from every other mask. Only the sum of squares
on each individual mask enters the exponent.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} [Fintype ι]

theorem visit_cube_adaptive (A : Finset (ι → Bool)) (W : (ι → Bool) → ι → ℝ)
    {b V : ℝ} (hb : 0 < b) (hV : 0 < V)
    (hc : ∀ f ∈ A, ∑ i, (W f i)^2 ≤ V)
    (h : ∀ f ∈ A, ∀ g ∈ A, b ≤ ∑ i, if f i = g i then W f i + W g i else 0) :
    (A.card:ℝ) ≤ (2:ℝ)^Fintype.card ι * exp (-(b^2/(64*V))) := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · rw [card_empty,Nat.cast_zero]
    positivity
  let B := A.image visitCompl
  have hn : B.Nonempty := ha.image _
  have he : B.card = A.card := card_image_of_injective _ visitCompl_injective
  let s := b/(4*V)
  have hs : 0 < s := by unfold s; positivity
  let t := b^2/(16*V)
  have hh : visitSlack A (fun _ => t) + visitSlack B (fun _ => t) ≤ 0 := by
    refine visit_cube_inequality ι A B _ _ (fun f i => s*W f i)
      (fun g i => s*W (visitCompl g) i) ha hn ?_
    intro f hf g hg
    obtain ⟨g,hg',rfl⟩ := mem_image.mp hg
    have ht : visitCompl (visitCompl g) = g := by funext i; simp [visitCompl]
    rw [ht]
    have hm : t+t = s*b - s^2*V - s^2*V := by unfold t s; field_simp; ring
    rw [hm,sum_sub_distrib,sum_sub_distrib]
    apply sub_le_sub
    · apply sub_le_sub
      · refine (mul_le_mul_of_nonneg_left (h f hf g hg') hs.le).trans_eq ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold visitCompl
        cases f i <;> cases g i <;> simp [mul_add]
      simp_rw [mul_pow,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hc f hf) (sq_nonneg _)
    simp_rw [mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc g hg') (sq_nonneg _)
  have hA : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  simp only [visitSlack,visitAvg,sum_const,nsmul_eq_mul,he,mul_div_cancel_left₀ _ hA.ne',
    visitLogCost] at hh
  rw [← exp_log (show 0 < (A.card:ℝ) from hA),← exp_log (show (0:ℝ) < 2 by norm_num),
    ← exp_natCast_mul,← exp_add,exp_le_exp]
  unfold t at hh
  linarith only [hh,show b^2/(16*V) = 4*(b^2/(64*V)) by field_simp; ring]

end OracleCount.GridCone
