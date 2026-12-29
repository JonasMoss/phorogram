module
public import GridCounts.StableTriple
public import GridCounts.StableTurnCover
import Mathlib.Tactic

/-! # Charging all disputed knots at the price of one bin

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
When the whole route is within the tolerance for the turning test,
the other path itself witnesses avoidance at every missed knot.
This comparison has no restriction on the lengths of detours.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local Finset

variable {k j m : ℕ} {u s a d : ℝ} {p : Path × Path} {N : Finset ℝ} {x y : ℕ → ℝ}

theorem turnNear.micro_missed (hx : turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) x j)
    (hy : turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m)
    (hN : TurnCover k u s a d p N) :
    (missedKnots x j y m).card ≤ (badTriple (linePath p) s a x j).card + N.card := by
  let I := missedKnots x j y m
  let P := fun i => i ∈ badTriple (linePath p) s a x j
  rw [← card_filter_add_card_filter_not (s := I) P]
  refine Nat.add_le_add (card_le_card fun i hi => (mem_filter.mp hi).2) ?_
  refine card_le_card_of_injOn (fun i => x (i+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨_,hij,hmiss⟩ := mem_filter.mp hi
    have hgood : x (i+1)-x i ≤ s ∧
        a ≤ |linePath p (x (i+1)) - splitChord (linePath p) (x (i+1)) (x i) (x (i+2))| :=
      Classical.byContradiction fun h => hn (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
    exact localDisputed_covered hx.1 hij hN hgood.2 fun σ hσ =>
      ⟨⟨x,j,hx,i,hij,rfl,hgood.1,hσ⟩,y,m,hy,hmiss⟩
  · intro i hi r hr he
    have h₁ := (mem_filter.mp (mem_filter.mp hi).1).2.1
    have h₂ := (mem_filter.mp (mem_filter.mp hr).1).2.1
    exact Nat.succ.inj (hx.1.mono.injOn (show i+1 ≤ j by omega) (show r+1 ≤ j by omega) he)

theorem turnNear.micro_count (hx : turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) x j)
    (hy : turnNear (latticeSites 0 u) 0 (u*k) d (linePath p) y m)
    (hN : TurnCover k u s a d p N) :
    (j:ℝ)-m ≤ (badTriple (linePath p) s a x j).card + (N.card:ℝ) := by
  have he := route_count_detour hx.1 hy.1 0
  rw [sub_add_sub_comm,← Nat.cast_add,← Nat.cast_add,nearKnots,nearKnots,farKnots,farKnots,
    card_filter_add_card_filter_not,card_filter_add_card_filter_not] at he
  rw [he,← Nat.cast_add]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (hx.micro_missed hy hN))

end OracleCount.GridCone
