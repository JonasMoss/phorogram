module
public import GridCounts.StableDetourDef
import Mathlib.Tactic

/-! # Net count difference between two routes

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Both endpoints belong to each route. Cancelling all
common knots leaves the differences of near and far counts.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {l r p : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

private def detourSites (x : ℕ → ℝ) (j : ℕ) := (range (j+1)).image x

private theorem mem_detourSites : p ∈ detourSites x j ↔ UsesSite x j p := by
  simp only [detourSites,mem_image,mem_range,Nat.lt_succ_iff,UsesSite]

private theorem detourSites_card (hx : Route S l r x j) :
    (detourSites x j).card = j+1 := by
  unfold detourSites
  rw [card_image_of_injOn,card_range]
  exact hx.mono.injOn.mono fun i hi => Nat.lt_succ_iff.mp (mem_range.mp hi)

private theorem missedKnots_card (hx : Route S l r x j) (hy : Route S l r y m) :
    (missedKnots x j y m).card = (detourSites x j \ detourSites y m).card := by
  refine card_bij (fun i _ => x (i+1)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨_,hij,h⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_detourSites.mpr ⟨i+1,by omega,rfl⟩,mt mem_detourSites.mp h⟩
  · intro i hi k hk he
    exact Nat.succ.inj (hx.mono.injOn (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hk).1) he)
  · intro p hp
    rw [mem_sdiff,mem_detourSites,mem_detourSites] at hp
    obtain ⟨⟨_|i,hi,rfl⟩,h⟩ := hp
    · exact (h ⟨0,Nat.zero_le m,hy.left.trans hx.left.symm⟩).elim
    have hij : i+1 ≠ j := by
      rintro rfl
      exact h ⟨m,le_rfl,hy.right.trans hx.right.symm⟩
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by omega,h⟩,rfl⟩

private theorem detour_sum (hx : Route S l r x j) (hy : Route S l r y m) (M : ℕ) :
    ((nearKnots M x j y m).card:ℝ) + (farKnots M x j y m).card +
      (detourSites x j ∩ detourSites y m).card = j+1 := by
  norm_cast
  rw [nearKnots,farKnots,card_filter_add_card_filter_not,missedKnots_card hx hy,
    card_sdiff_add_card_inter,detourSites_card hx]

theorem route_count_detour (hx : Route S l r x j) (hy : Route S l r y m) (M : ℕ) :
    (j:ℝ) - m = ((nearKnots M x j y m).card:ℝ) - (nearKnots M y m x j).card +
      (((farKnots M x j y m).card:ℝ) - (farKnots M y m x j).card) := by
  have h := detour_sum hy hx M
  rw [inter_comm] at h
  linarith only [detour_sum hx hy M,h]

end OracleCount.GridCone
