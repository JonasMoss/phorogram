module
public import GridCounts.StableVisitResetCharge
import Mathlib.Tactic

/-! # The number of cuts needed to reset the price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Minimize at zero through the endpoints of the disjoint witnesses.
The marked turns and the total prices of the two complete routes pay
for all the cuts, independently of the maximum segment length.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}

theorem visitTurnCover.reset (hc : visitTurnCover S l r v s R γ W N)
    (hs : (S ∩ Icc l r).Finite) (hg : 0 < γ)
    (hx : Route S l r x j) (ox : BestPath S (fee W id v) x j) :
    ∃ y m, Route S l r y m ∧ pathCost (fee W id 0) y 0 m ≤ pathCost (fee W id 0) x 0 j ∧
      ∃ C : Finset ℝ, visitReset S W x j C ∧
        (C.card:ℝ) ≤ N.card + ((badTriple W s R x j).card:ℝ) + (badTriple W s R y m).card +
          ((j:ℝ)+m)*|v|/γ := by
  obtain ⟨I,hi,hd,hreset⟩ := hx.visit_reset_select W
  let L (i : ℕ × ℕ) := x i.1
  let U (i : ℕ × ℕ) := x i.2
  let P := I.image L ∪ I.image U
  have hl (i) (h : i ∈ I) : L i < U i :=
    hx.mono ((hi i h).1.le.trans (hi i h).2.1) (hi i h).2.1 (hi i h).1
  have hp : viaSites P x j := by
    intro p h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi₀,rfl⟩ := mem_image.mp h
      exact ⟨i.1,(hi i hi₀).1.le.trans (hi i hi₀).2.1,rfl⟩
    obtain ⟨i,hi₀,rfl⟩ := mem_image.mp h
    exact ⟨i.2,(hi i hi₀).2.1,rfl⟩
  obtain ⟨y,m,hy,hpy,hle,ho⟩ := hx.visit_reset_pins hs hp (fee W id 0)
  refine ⟨y,m,hy,hle,_,hreset,?_⟩
  let A := N ∪ visitFaultTimes W s R x j ∪ visitFaultTimes W s R y m
  let X := (range j).image x
  let Y := (range m).image y
  let count (D : Finset ℝ) (i : ℕ × ℕ) := ((visitInside D (L i) (U i)).card:ℝ)
  have hh (i) (h : i ∈ I) : γ ≤ count A i * γ + (count X i + count Y i)*|v| := by
    obtain ⟨c,hc',he⟩ := hpy (L i) (mem_union_left _ (mem_image_of_mem L h))
    obtain ⟨d,hd',he'⟩ := hpy (U i) (mem_union_right _ (mem_image_of_mem U h))
    have hcd := (hy.mono.le_iff_le hc' hd').mp ((he.trans_lt (hl i h)).trans_eq he'.symm).le
    refine hc.reset_charge hs hg hx ox hy (hi i h).1.le (hi i h).2.1 hcd hd' he he'
      (ho c d hcd hd' ?_) (hi i h).2.2
    intro p hmem
    rw [he,he']
    rcases mem_union.mp hmem with hmem|hmem
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
      by_cases heq : i = k
      · exact .inl (by rw [heq])
      exact (hd i h k hk heq).elim (fun h => .inr h.le) (fun h => .inl ((hl k hk).trans h).le)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
    by_cases heq : i = k
    · exact .inr (by rw [heq])
    exact (hd i h k hk heq).elim (fun h => .inr (h.trans (hl k hk)).le) (fun h => .inl h.le)
  have hsum := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul,← sum_mul,sum_add_distrib] at hsum
  have ht (D : Finset ℝ) : ∑ i ∈ I, count D i ≤ D.card := visitInside.sum (L:=L) (U:=U) hd D
  have hx' : X.card ≤ j := card_image_le.trans (card_range _).le
  have hy' : Y.card ≤ m := card_image_le.trans (card_range _).le
  have hA : A.card ≤ N.card + (badTriple W s R x j).card + (badTriple W s R y m).card :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  have hA' := (ht A).trans (Nat.cast_le.mpr hA)
  push_cast at hA'
  have hu := hsum.trans (add_le_add (mul_le_mul_of_nonneg_right hA' hg.le)
    (mul_le_mul_of_nonneg_right (add_le_add ((ht X).trans (Nat.cast_le.mpr hx'))
      ((ht Y).trans (Nat.cast_le.mpr hy'))) (abs_nonneg _)))
  refine le_trans (Nat.cast_le.mpr (card_image_le (f:=U) (s:=I))) ?_
  rw [← sub_le_iff_le_add',le_div_iff₀ hg]
  linarith only [hu]

end OracleCount.GridCone
