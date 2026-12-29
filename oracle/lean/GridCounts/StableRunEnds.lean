module
public import GridCounts.StableDetourDef
import Mathlib.Tactic

/-! # Ends of runs of missed knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The last missed knot in each run precedes a shared knot. Unless
the surrounding shared knots are near, this endpoint is more than
M bins after every earlier shared knot.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

def lastMissed (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (missedKnots x j y m).filter fun i => i+1 ∉ missedKnots x j y m

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m i M : ℕ}

private theorem Route.lastMissed_next (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ lastMissed x j y m) : UsesSite y m (x (i+2)) := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  have hij := (mem_filter.mp hi).2.1
  rcases hij.eq_or_lt with he|hlt
  · exact ⟨m,le_rfl,by rw [he,hx.right,hy.right]⟩
  exact by_contra fun h => hn (mem_filter.mpr ⟨mem_range.mpr (by omega),hlt,h⟩)

private theorem Route.lastMissed_spacing (hx : Route S l r x j) (hy : Route S l r y m)
    (hi : i ∈ lastMissed x j y m) (hf : i ∉ nearKnots M x j y m)
    {a : ℕ} (ha : a < i+2) (hs : UsesSite y m (x a)) : a+M < i+2 := by
  have hm := (mem_filter.mp hi).1
  obtain ⟨_,hij,hn⟩ := mem_filter.mp hm
  have hne : a ≠ i+1 := by rintro rfl; exact hn hs
  obtain ⟨c,hc,he⟩ := hs
  obtain ⟨d,hd,he'⟩ := hx.lastMissed_next hy hi
  have hcd : c < d := (hy.mono.lt_iff_lt hc hd).mp (by
    rw [he,he']
    exact hx.mono (ha.le.trans hij) hij ha)
  by_contra! h
  exact hf (mem_filter.mpr ⟨hm,a,i+2,c,d,by omega,le_rfl,hij,by omega,hcd.le,hd,
    he.symm,he'.symm⟩)

theorem Route.lastMissed_le (hx : Route S l r x j) (hy : Route S l r y m)
    {M : ℕ} (hM : 0 < M) :
    ((lastMissed x j y m).card:ℝ) ≤ (nearKnots M x j y m).card + (j:ℝ)/M := by
  let F := lastMissed x j y m \ nearKnots M x j y m
  have pack (I : Finset ℕ) (b : ℕ) (h : ∀ i ∈ I, i ∈ F ∧ i+2 ≤ b) :
      I.card*M ≤ b := by
    induction I using Finset.induction_on_max generalizing b with
    | empty => simp
    | insert k I lt ih =>
      obtain ⟨hk,hb⟩ := h k (mem_insert_self _ _)
      obtain ⟨hk,hf⟩ := mem_sdiff.mp hk
      have h₀ := hx.lastMissed_spacing hy hk hf (show 0 < k+2 by omega)
        ⟨0,Nat.zero_le _,hy.left.trans hx.left.symm⟩
      have hp := ih (k+2-M) (by
        intro i hi
        have hi' := (h i (mem_insert_of_mem hi)).1
        have ht := lt i hi
        have hi₀ := hx.lastMissed_next hy (mem_sdiff.mp hi').1
        have hd := hx.lastMissed_spacing hy hk hf (show i+2 < k+2 by omega) hi₀
        exact ⟨hi',by omega⟩)
      rw [card_insert_of_notMem (fun h => (lt k h).false),add_mul,one_mul]
      omega
  have hb : (F.card:ℝ) ≤ (j:ℝ)/M := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
    exact_mod_cast pack F j (fun i hi =>
      ⟨hi,(mem_filter.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).2.1⟩)
  have hcov : lastMissed x j y m ⊆ nearKnots M x j y m ∪ F := by
    intro i hi
    by_cases h : i ∈ nearKnots M x j y m
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hcov).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  exact hc.trans (add_le_add le_rfl hb)

end OracleCount.GridCone
