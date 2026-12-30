module
public import GridCounts.StableVisitShare
import Mathlib.Tactic

/-! # A variance identity for the share of starts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Coarsening preserves both loads by summation. Thus the weighted
square of the share decreases by the weighted square of its change.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitLoad_refine {b : ℝ} {N r : ℕ} {x : ℕ → ℝ} {j : ℕ} {I : Finset ℕ}
    (h : visitBlocks b N r x j ⊆ I) (M i : ℕ) :
    ∑ a ∈ I.filter (fun a => a/M = i), visitLoad b N r x j a = visitLoad b (N*M) r x j i := by
  rw [visitLoad_sum,visitLoad]
  congr 2
  refine filter_congr fun l hl => ?_
  have hf : visitBlock b N r (x l) ∈ I := h (mem_image_of_mem _ hl)
  rw [mem_filter,and_iff_right hf]
  simp only [visitBlock,Nat.div_div_eq_div_mul]

theorem visitWeight_mul_share (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) :
    visitWeight b N r x j y m i * visitShare b N r x j y m i = visitLoad b N r y m i := by
  unfold visitShare
  by_cases h : visitWeight b N r x j y m i = 0
  · have h' : visitLoad b N r y m i = 0 := by
      unfold visitWeight at h
      have hx : 0 ≤ visitLoad b N r x j i := Nat.cast_nonneg _
      have hy : 0 ≤ visitLoad b N r y m i := Nat.cast_nonneg _
      linarith only [h,hx,hy]
    rw [h,zero_mul,h']
  exact mul_div_cancel₀ _ h

theorem visitPower_nonneg (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    0 ≤ visitPower b N r x j y m := by
  exact sum_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem visitSpread_nonneg (b : ℝ) (N M r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    0 ≤ visitSpread b N M r x j y m := by
  exact sum_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)

theorem visitPower_le (b : ℝ) (N r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    visitPower b N r x j y m ≤ (m:ℝ) := by
  have hy : visitBlocks b N r y m ⊆ visitIndices b N r x j y m := subset_union_right
  refine le_trans ?_ (visitLoad_total hy).le
  refine sum_le_sum fun i _ => ?_
  rw [sq,← mul_assoc,visitWeight_mul_share]
  apply mul_le_of_le_one_right (show 0 ≤ visitLoad b N r y m i from Nat.cast_nonneg _)
  unfold visitShare
  exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem visitBlocks_parent {b : ℝ} {N r : ℕ} {x : ℕ → ℝ} {j i : ℕ}
    (h : i ∈ visitBlocks b N r x j) (M : ℕ) : i/M ∈ visitBlocks b (N*M) r x j := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨l,hl,by simp only [visitBlock,Nat.div_div_eq_div_mul]⟩

theorem visitSpread_eq (b : ℝ) (N M r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    visitSpread b N M r x j y m = visitPower b N r x j y m - visitPower b (N*M) r x j y m := by
  let I := visitIndices b N r x j y m
  have hx : visitBlocks b N r x j ⊆ I := subset_union_left
  have hy : visitBlocks b N r y m ⊆ I := subset_union_right
  have hf : ∀ l ∈ I, (fun a : ℕ => a/M) l ∈ visitIndices b (N*M) r x j y m := by
    intro l hl
    exact mem_union.mpr ((mem_union.mp hl).imp (fun h => visitBlocks_parent h M)
      (fun h => visitBlocks_parent h M))
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,visitPower,visitPower,
    visitSpread,← sum_sub_distrib,← sum_fiberwise_of_maps_to hf]
  refine Eq.symm (sum_congr rfl fun i _ => ?_)
  let s := visitShare b (N*M) r x j y m i
  let J := I.filter (fun a => a/M = i)
  calc
    _ = ∑ l ∈ J, (visitLoad b N r y m l * (2*s) - visitWeight b N r x j y m l * s^2) := by
      refine sum_congr rfl fun l hl => ?_
      have hp : l/M = i := (mem_filter.mp hl).2
      rw [hp,← visitWeight_mul_share b N r x j y m l]
      unfold s
      ring
    _ = _ := by
      rw [sum_sub_distrib,← sum_mul,← sum_mul]
      have hw : ∑ l ∈ J, visitWeight b N r x j y m l = visitWeight b (N*M) r x j y m i := by
        unfold visitWeight J
        rw [sum_add_distrib,visitLoad_refine hx,visitLoad_refine hy]
      rw [hw,show ∑ l ∈ J, visitLoad b N r y m l = visitLoad b (N*M) r y m i from
        visitLoad_refine hy M i,← visitWeight_mul_share b (N*M) r x j y m i]
      unfold s
      ring

end OracleCount.GridCone
