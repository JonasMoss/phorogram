module
public import GridCounts.StableVisitEndBound
public import GridCounts.StableVisitPieceCard
import Mathlib.Tactic

/-! # Counting starts on pieces with no opposite knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On each such piece, an opposite knot near a start must be outside the
span of the piece. Charge nearby starts to the two extremes and pay for
all other starts at once.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem VisitSections.one_side {ι : Type} [Fintype ι] {X Y : VisitSections ι}
    {Z : Finset ℝ} {S : Set ℝ} {L A G : ℝ}
    (hx : Route S 0 L X.x X.j)
    (hd : Pairwise (fun i l => Disjoint (Icc (X.a i) (X.b i)) (Icc (X.a l) (X.b l))))
    (hj : ∀ i, X.b i < X.j)
    (hcapture : ∀ s : ι × VisitRegion Z, ∀ i ∈ X.piece Z s, ∀ i' ∈ X.piece Z s,
      ∀ n ≤ Y.j, X.x i ≤ Y.x n → Y.x n ≤ X.x i' → n ∈ Y.piece Z s)
    (hb : X.endBound Y Z A G) (hA : 0 ≤ A) :
    (∑ s ∈ univ.filter (fun s => Y.piece Z s = ∅), ((X.piece Z s).card:ℝ)) ≤
      G + A*(2*((Fintype.card ι:ℝ)+Z.card)) := by
  let I := univ.filter fun s => Y.piece Z s = ∅
  let B := I.filter fun s => (X.piece Z s).Nonempty
  have heq : (∑ s ∈ I, ((X.piece Z s).card:ℝ)) = ∑ s ∈ B, ((X.piece Z s).card:ℝ) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro s hi hn
    have hh := not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    simp [hh]
  have hs : B ⊆ univ.filter fun s => (X.piece Z s).Nonempty :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have hcard := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    (piece_card hx hd (fun i => (hj i).le) Z))
  rw [Nat.cast_add] at hcard
  have hy : (∑ s ∈ B, ((Y.piece Z s).card:ℝ)) = 0 := sum_eq_zero fun i hi => by
    have hh : Y.piece Z i = ∅ := (mem_filter.mp (mem_filter.mp hi).1).2
    simp [hh]
  rw [heq]
  refine (hb (X.piece Z) (Y.piece Z) B (fun _ _ => Subset.rfl)
    (fun i _ => hcapture i)).trans ?_
  rw [hy,add_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcard (by norm_num)) hA)

end OracleCount.GridCone
