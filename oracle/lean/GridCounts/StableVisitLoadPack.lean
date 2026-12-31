module
public import GridCounts.StableVisitBlockCount
public import GridCounts.StableVisitLoad
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! # Packing starts in selected shifted blocks

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A shifted block lies in the unshifted cell with the same index and
its predecessor. Charge the clipping loss only once for their union.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem Route.visit_load_pack {S : Set ℝ} {L b d : ℝ} {x : ℕ → ℝ} {j P r : ℕ}
    (hx : Route S 0 L x j) (hb : 0 < b) (hd : 0 < d) (hP : 0 < P) (hr : r < P)
    (t : ℝ) (U : Finset ℕ) :
    ∑ i ∈ U, visitLoad b P r x j i ≤
      ((j:ℝ) - bridgeClip t d x j) + (1+(P*b)*t^2/d)*(2*(U.card:ℝ)) := by
  let C := U ∪ U.image (·-1)
  have hc : (C.card:ℝ) ≤ 2*(U.card:ℝ) := by
    rw [two_mul]
    exact_mod_cast (card_union_le U (U.image (·-1))).trans (Nat.add_le_add le_rfl card_image_le)
  rw [visitLoad_sum]
  refine (hx.visit_pack_of_cells t (show 0 < (P:ℝ)*b by positivity) hd
    (filter_subset _ _) (C:=C) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by positivity)))
  intro i hi
  let p := ⌊x i/b⌋₊
  have hu : (p+r)/P ∈ U := (mem_filter.mp hi).2
  rw [mul_comm (P:ℝ),← div_div,Nat.floor_div_natCast]
  have hl : p/P ≤ (p+r)/P := Nat.div_le_div_right (Nat.le_add_right _ _)
  have hu' : (p+r)/P ≤ p/P+1 := by
    rw [← Nat.add_div_right p hP]
    exact Nat.div_le_div_right (Nat.add_le_add_left hr.le _)
  change p/P ∈ C
  rcases hl.eq_or_lt with he|he
  · exact mem_union_left _ (he.symm ▸ hu)
  exact mem_union_right _ (mem_image.mpr ⟨_,hu,by rw [le_antisymm hu' he,Nat.add_sub_cancel]⟩)

end OracleCount.GridCone
