module
public import GridCounts.StableVisitShare
public import GridCounts.StableSideRare
import Mathlib.Tactic

/-! # Removing blocks that touch marked bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The first bin is not tested. Remove both its endpoint blocks and the
blocks of both endpoints of every marked bin. The total weight of the
removed light blocks is bounded uniformly over all shifts.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitUnmarked (b : ℝ) (P r : ℕ) (Q : BinTest) (W : ℝ → ℝ)
    (x : ℕ → ℝ) (j i : ℕ) : Prop :=
  ∀ l < j, visitBlock b P r (x l) = i →
    1 < l ∧ ¬Q W (x (l-1)) (x l) ∧ ¬Q W (x l) (x (l+1))

theorem visitUnmarked_cover (b : ℝ) (P r : ℕ) (Q : BinTest) (W : ℝ → ℝ)
    (x : ℕ → ℝ) (j : ℕ) :
    ∃ U : Finset ℕ, U.card ≤ 2+2*(ruleMarks Q W x j).card ∧
      ∀ i ∉ U, visitUnmarked b P r Q W x j i := by
  let f (l : ℕ) := visitBlock b P r (x l)
  let M := ruleMarks Q W x j
  let T := M.image (fun n => f (n+1)) ∪ M.image (fun n => f (n+2))
  refine ⟨(range 2).image f ∪ T,?_,?_⟩
  · have ht : T.card ≤ M.card + M.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range 2).le) ht)
  intro i hi l hl he
  have h : 1 < l := by
    by_contra! hle
    exact hi (mem_union_left _ (mem_image.mpr ⟨l,mem_range.mpr (by omega),he⟩))
  refine ⟨h,fun hq => ?_,fun hq => ?_⟩
  · have hm : l-2 ∈ M := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rwa [show l-2+1 = l-1 by omega,show l-2+2 = l by omega]
    exact hi (mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨l-2,hm,by rw [show l-2+2 = l by omega]; exact he⟩)))
  · have hm : l-1 ∈ M := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rwa [show l-1+1 = l by omega,show l-1+2 = l+1 by omega]
    exact hi (mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨l-1,hm,by rw [show l-1+1 = l by omega]; exact he⟩)))

theorem visitUnmarked_loss {b K : ℝ} {P r j m : ℕ} {Q : BinTest} {W : ℝ → ℝ}
    {x y : ℕ → ℝ} (hK : 0 < K) (I : Finset ℕ) :
    (∑ i ∈ I with visitWeight b P r x j y m i ≤ K ∧
        ¬(visitUnmarked b P r Q W x j i ∧ visitUnmarked b P r Q W y m i),
        visitWeight b P r x j y m i) ≤
      K*(4+2*((ruleMarks Q W x j).card:ℝ)+2*((ruleMarks Q W y m).card:ℝ)) := by
  obtain ⟨U,hU,hu⟩ := visitUnmarked_cover b P r Q W x j
  obtain ⟨V,hV,hv⟩ := visitUnmarked_cover b P r Q W y m
  let J := I.filter fun i => visitWeight b P r x j y m i ≤ K ∧
    ¬(visitUnmarked b P r Q W x j i ∧ visitUnmarked b P r Q W y m i)
  have hs : J ⊆ U ∪ V := by
    intro i hi
    by_contra h
    rw [mem_union,not_or] at h
    exact (mem_filter.mp hi).2.2 ⟨hu i h.1,hv i h.2⟩
  have hc := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hU hV)))
  push_cast at hc
  refine (sum_le_sum (fun i (hi : i ∈ J) => (mem_filter.mp hi).2.1)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hc]) hK.le

end OracleCount.GridCone
