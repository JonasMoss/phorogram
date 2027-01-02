module
public import GridCounts.StableVisitLayout
import Mathlib.Tactic

/-! # Marking all noninitial knots on a lattice path

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The positive lattice times index the heights at the right endpoints
of increments. Marking the whole route costs at most one mark per bin.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitRouteMarks {k : ℕ} (u : ℝ) (x : ℕ → ℝ) (j : ℕ) : Finset (Fin k) :=
  univ.filter fun n => ∃ i ≤ j, x i = visitTime u n

theorem visitTime_injective {k : ℕ} {u : ℝ} (hu : 0 < u) :
    Function.Injective (visitTime (k:=k) u) := by
  intro i n h
  apply Fin.ext
  exact Nat.add_right_cancel (Nat.cast_injective (mul_left_cancel₀ hu.ne' h) :
    i.val+1 = n.val+1)

theorem Route.visit_marks {k j : ℕ} {u : ℝ} {x : ℕ → ℝ}
    (hx : Route (latticeSites 0 u) 0 (u*k) x j) (hu : 0 < u) :
    (visitRouteMarks (k:=k) u x j).card ≤ j ∧
      ∀ i ≤ j, 0 < i → ∃ n ∈ visitRouteMarks (k:=k) u x j, x i = visitTime u n := by
  constructor
  · have hs : (visitRouteMarks (k:=k) u x j).image (visitTime u) ⊆ (Icc 1 j).image x := by
      intro z hz
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,he⟩ := (mem_filter.mp hn).2
      refine mem_image.mpr ⟨i,mem_Icc.mpr ⟨?_,hi⟩,he⟩
      have hp : 0 < visitTime u n := by unfold visitTime; positivity
      exact (hx.mono.lt_iff_lt (Nat.zero_le _) hi).mp (by rwa [hx.left,he])
    have hc := (card_le_card hs).trans card_image_le
    rwa [card_image_of_injective _ (visitTime_injective hu),Nat.card_Icc,Nat.add_sub_cancel] at hc
  intro i hi hi'
  obtain ⟨n,hn⟩ := jump_site_index hu (hx.site hi)
  cases n using Fin.cases with
  | zero =>
    have hp := hx.mono (Nat.zero_le _) hi hi'
    rw [hx.left] at hp
    simp at hn
    exact (hp.ne hn).elim
  | succ n =>
    have he : x i = visitTime u n := hn.symm
    exact ⟨n,mem_filter.mpr ⟨mem_univ _,i,hi,he⟩,he⟩

end OracleCount.GridCone
