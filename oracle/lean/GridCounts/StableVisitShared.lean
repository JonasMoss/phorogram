module
public import GridCounts.StableVisitClean
import Mathlib.Tactic

/-! # Shared starts in a block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A start shared with the other route is still a start there, since
it precedes the common terminal knot. It belongs to the same block.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {L b h : ℝ} {x y : ℕ → ℝ} {j m M P r i : ℕ} {W : ℝ → ℝ}

private theorem shared_start (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hs : visitShared b P r x j y m i) {l : ℕ} (hl : l < j) (hi : visitBlock b P r (x l) = i) :
    ∃ a < m, y a = x l ∧ visitBlock b P r (y a) = i := by
  obtain ⟨a,ha,he⟩ := hs l hl hi
  refine ⟨a,ha.lt_of_ne ?_,he,by rwa [he]⟩
  rintro rfl
  exact (hx.mono hl.le (le_refl j) hl).ne (he.symm.trans (hy.right.trans hx.right.symm))

private theorem clean_of_shared (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hs : visitShared b P r x j y m i) (hc : visitClean b P r W h M y m x j i) :
    visitClean b P r W h M x j y m i := by
  intro l hl hi
  obtain ⟨a,ha,he,hb⟩ := shared_start hx hy hs hl hi
  obtain ⟨k,hk,rfl⟩ := hc a ha hb
  exact False.elim ((mem_filter.mp (mem_filter.mp hk).1).2.2 ⟨l,hl.le,he.symm⟩)

private theorem shared_load_le (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hs : visitShared b P r x j y m i) : visitLoad b P r x j i ≤ visitLoad b P r y m i := by
  unfold visitLoad
  apply Nat.cast_le.mpr
  rw [← card_image_of_injOn (f := x) (hx.mono.injOn.mono
    (fun l hl => (mem_range.mp (mem_filter.mp hl).1).le))]
  refine (card_le_card ?_).trans (card_image_le (f := y))
  intro z hz
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
  obtain ⟨hl,hi⟩ := mem_filter.mp hl
  obtain ⟨a,ha,he,hb⟩ := shared_start hx hy hs (mem_range.mp hl) hi
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr ha,hb⟩,he⟩

theorem visit_clean_or_eq (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (h₁ : visitClean b P r W h M x j y m i ∨ visitShared b P r x j y m i)
    (h₂ : visitClean b P r W h M y m x j i ∨ visitShared b P r y m x j i) :
    (visitClean b P r W h M x j y m i ∧ visitClean b P r W h M y m x j i) ∨
      visitLoad b P r x j i = visitLoad b P r y m i := by
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact .inl ⟨h₁,h₂⟩
  · exact .inl ⟨h₁,clean_of_shared hy hx h₂ h₁⟩
  · exact .inl ⟨clean_of_shared hx hy h₁ h₂,h₂⟩
  · exact .inr (le_antisymm (shared_load_le hx hy h₁) (shared_load_le hy hx h₂))

end OracleCount.GridCone
