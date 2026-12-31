module
public import GridCounts.TieSite
import Mathlib.Tactic

/-! # Counting disputed knots

For oracle/notes/ratio-one-general.md, §5, Step 3a(a,b,e).
An unshared knot either belongs to the near-tie set or touches a long
bin of its own fit. Each long bin contributes at most two endpoints.
-/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def longBins (x : ℕ → ℝ) (j : ℕ) (d : ℝ) : Finset ℕ :=
  (range j).filter fun i => d < x (i+1) - x i

variable {S : Set ℝ} {F G : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {j k : ℕ}
  {N : Finset ℝ} {d : ℝ}

private theorem tie_count_one (hx : BestPath S F x j) (hl : x 0 = y 0) (hr : x j = y k)
    (hN : ∀ p, ShortAt x j p d → ¬ UsesSite y k p → p ∈ N) :
    j ≤ k + N.card + 2 * (longBins x j d).card := by
  let B := longBins x j d
  let ends := B.image x ∪ B.image (fun i => x (i+1))
  have hends : ends.card ≤ 2 * B.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hsub : (range (j+1)).image x ⊆ (range (k+1)).image y ∪ N ∪ ends := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hij := mem_range.mp hi
    simp only [ends,mem_union,mem_image]
    by_cases hy : UsesSite y k (x i)
    · obtain ⟨m,hm,he⟩ := hy
      exact .inl (.inl ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),he⟩)
    have h0 : i ≠ 0 := fun h => hy ⟨0,Nat.zero_le _,by rw [h,hl]⟩
    have hj : i ≠ j := fun h => hy ⟨k,le_rfl,by rw [h,hr]⟩
    obtain _|i := i
    · contradiction
    by_cases ha : d < x (i+1) - x i
    · have hm : i ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩
      exact .inr (.inr ⟨i,hm,rfl⟩)
    by_cases hb : d < x (i+2) - x (i+1)
    · have hm : i+1 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩
      exact .inr (.inl ⟨i+1,hm,rfl⟩)
    exact .inl (.inr (hN _ ⟨i,by omega,rfl,le_of_not_gt ha,le_of_not_gt hb⟩ hy))
  have hm : StrictMonoOn x ↑(range (j+1)) := by
    intro a _ b hb hab
    exact hx.mono hab (Nat.le_of_lt_succ (mem_range.mp hb))
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) hends))
  rw [card_image_of_injOn hm.injOn,card_range,card_range] at hc
  change j ≤ k + N.card + 2 * B.card
  omega

/-- The bound holds simultaneously for all choices of optimal paths if
the same set covers their disputed knots with two short neighbors. -/
theorem tie_count (hx : BestPath S F x j) (hy : BestPath S G y k)
    (hl : x 0 = y 0) (hr : x j = y k)
    (hN : ∀ p, (ShortAt x j p d ∧ ¬ UsesSite y k p) ∨
      (ShortAt y k p d ∧ ¬ UsesSite x j p) → p ∈ N) :
    |(j:ℝ)-k| ≤ N.card + 2 * (((longBins x j d).card:ℝ) + (longBins y k d).card) := by
  have ha := tie_count_one hx hl hr (fun p hp hq => hN p (.inl ⟨hp,hq⟩))
  have hb := tie_count_one hy hl.symm hr.symm (fun p hp hq => hN p (.inr ⟨hp,hq⟩))
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

end OracleCount.GridCone
