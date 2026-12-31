module
public import GridCounts.TieCount
public import GridCounts.WindowVisits
import Mathlib.Tactic

/-! # Long bins visit distinct cells

For oracle/notes/ratio-one-general.md, §5, Step 3a(a).
A bin longer than w in natural units keeps the next left endpoint
out of the cell containing its own left endpoint.
-/

open Finset Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {x : ℕ → ℝ} {j : ℕ} {A B T w : ℝ}
  {S : Set ℝ} {F : ℝ → ℝ → ℝ}

theorem BestPath.longBins_le_visits (hx : BestPath S F x j) (hl : x 0 = A)
    (hr : x j = B) (ht : 0 < T) (hw : 0 < w) :
    (longBins x j (w/T)).card ≤ knotVisits x j A B T w := by
  let cell (i : ℕ) := ⌊T*(x i-A)/w⌋
  have hsep {i k : ℕ} (hi : i ∈ longBins x j (w/T)) (hik : i < k) (hk : k ≤ j) :
      cell i ≠ cell k := by
    intro he
    have h₁ := (div_lt_iff₀' ht).mp (mem_filter.mp hi).2
    have h₂ := mul_le_mul_of_nonneg_left (hx.ordered hik hk) ht.le
    have h₃ : (cell i:ℝ)*w ≤ T*(x i-A) := (le_div_iff₀ hw).mp (Int.floor_le _)
    have h₄ : T*(x k-A) < ((cell k:ℝ)+1)*w := (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)
    rw [he] at h₃
    linarith
  apply Finset.card_le_card_of_injOn cell
  · intro i hi
    have hij := (mem_range.mp (mem_filter.mp hi).1).le
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,rfl⟩
    rw [← hl,← hr]
    exact ⟨hx.ordered (Nat.zero_le i) hij,hx.ordered hij le_rfl⟩
  · intro i hi k hk he
    rcases lt_trichotomy i k with h|h|h
    · exact (hsep hi h (mem_range.mp (mem_filter.mp hk).1).le he).elim
    · exact h
    · exact (hsep hk h (mem_range.mp (mem_filter.mp hi).1).le he.symm).elim

theorem BestPath.longBins_empty (hx : BestPath S F x j) (hl : x 0 = A)
    (hr : x j = B) (ht : 0 < T) (h : T*(B-A) ≤ w) :
    longBins x j (w/T) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi,hw⟩ := mem_filter.mp hi
  have hij := mem_range.mp hi
  rw [← hl,← hr] at h
  exact hw.not_ge ((sub_le_sub (hx.ordered hij le_rfl) (hx.ordered (Nat.zero_le i) hij.le)).trans
    ((le_div_iff₀' ht).mpr h))

end OracleCount.GridCone
