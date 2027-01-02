module
public import GridCounts.StableVisitLongEnds
public import GridCounts.StableVisitLargeTerms
public import GridCounts.StableVisitPieceCard
import Mathlib.Tactic

/-! # Keep large differences after subdividing

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of nonempty pieces controls the absolute cutoff.
Charge the relative cutoff to the original counts, independently
of the number or width of the new pieces.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {ι : Type} [Fintype ι] {X Y : VisitSections ι} {Z : Finset ℝ} {W W' : ℝ → ℝ}
    {S : Set ℝ} {L b B E G F ζ M σ A η N T : ℝ}
    {Z' : Finset ℝ} {K t ρ d : ℝ} {P : ℕ}


theorem VisitSections.subcount
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))))
    (hj : ∀ i, X.b i < X.j) {U : ι × VisitRegion Z → Finset ℕ}
    (hu : ∀ i, U i ⊆ X.piece Z i) : ∑ i, ((U i).card:ℝ) ≤ X.j := by
  have h : univ.biUnion U ⊆ range X.j := by
    intro n hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    exact mem_range.mpr ((mem_Icc.mp (mem_filter.mp (hu i hi)).1).2.trans_lt (hj i.1))
  have he := card_le_card h
  rw [card_range,card_biUnion (fun i _ j _ h =>
    (X.piece_disjoint hd Z h).mono (hu i) (hu j))] at he
  rwa [← Nat.cast_sum,Nat.cast_le]

theorem VisitSections.select_refined
    (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hd : Pairwise (fun i l => Disjoint (Finset.Icc (X.a i) (X.b i)) (Finset.Icc (X.a l) (X.b l))))
    (he : Pairwise (fun i l => Disjoint (Finset.Icc (Y.a i) (Y.b i)) (Finset.Icc (Y.a l) (Y.b l))))
    (hj : ∀ i, X.b i < X.j) (hm : ∀ i, Y.b i < Y.j)
    (hb : (Fintype.card ι:ℝ) + Z.card ≤ b)
    (hF : 1 ≤ F) (hM : 0 ≤ M) (hσ : |σ| ≤ 1) (hη : 0 ≤ η)
    (h₁ : X.endBound Y Z F G) (h₂ : Y.endBound X Z F G)
    {U V : ι × VisitRegion Z → Finset ℕ}
    (hu : ∀ i, U i ⊆ X.piece Z i) (hv : ∀ i, V i ⊆ Y.piece Z i)
    (hf : ∀ i, visitContains X.x Y.x Y.j (U i) (V i) ∧ visitContains Y.x X.x X.j (V i) (U i) ∧
      ((U i).Nonempty → (V i).Nonempty → visitFreeEnd W X.x Y.x X.j Y.j (U i) (V i)))
    (hn : T + 8*G + 2*b*(16*F*(M+1)) + η/2*((X.j:ℝ)+Y.j) ≤
      σ*∑ i, visitVertexGap (U i) (V i)) :
    visitLongEnds W X Y Z σ M F η T := by
  let g i := visitVertexGap (U i) (V i)
  let w i := ((U i).card:ℝ)+(V i).card
  let A := univ.filter fun i => (X.piece Z i).Nonempty
  let B := univ.filter fun i => (Y.piece Z i).Nonempty
  have hsub : (univ.filter fun i => g i ≠ 0) ⊆ A ∪ B := by
    intro i hi
    by_contra h
    have hx' : U i = ∅ := not_nonempty_iff_eq_empty.mp (fun h' =>
      h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'.mono (hu i)⟩)))
    have hy' : V i = ∅ := not_nonempty_iff_eq_empty.mp (fun h' =>
      h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h'.mono (hv i)⟩)))
    exact (mem_filter.mp hi).2 (by simp [g,hx',hy',visitVertexGap])
  have hs := (card_le_card hsub).trans ((card_union_le A B).trans
    (Nat.add_le_add (X.piece_card hx hd (fun i => (hj i).le) Z)
      (Y.piece_card hy he (fun i => (hm i).le) Z)))
  have hc := (Nat.cast_le (α:=ℝ)).mpr hs
  push_cast at hc
  have hw : ∑ i, w i ≤ (X.j:ℝ)+Y.j := by
    unfold w
    rw [sum_add_distrib]
    exact add_le_add (X.subcount hd hj hu) (Y.subcount he hm hv)
  have hF' := zero_lt_one.trans_le hF
  have h := visit_large_relative (g:=g) (w:=w) (by positivity : 0 ≤ 16*F*(M+1))
    (show 0 ≤ η/2 by positivity)
    (hc.trans ((add_le_add hb hb).trans_eq (two_mul b).symm))
    (fun i => by unfold w; positivity) hw hn
  rw [show T + 8*G + 2*b*(16*F*(M+1)) + η/2*((X.j:ℝ)+Y.j) - 2*b*(16*F*(M+1)) -
      η/2*((X.j:ℝ)+Y.j) = T+8*G by ring] at h
  refine long_of_contains U V _ hF hM hσ h₁ h₂ ?_ h
  intro i hi
  obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
  exact ⟨hu i,hv i,hf i,by unfold g at hl; linarith only [hl],hr⟩

end OracleCount.GridCone
