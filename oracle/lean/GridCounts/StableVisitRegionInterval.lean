module
public import GridCounts.StableVisitRegion
import Mathlib.Tactic

/-! # The index intervals left after cutting at missed times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The time order fills in each interval between its extreme indices.
A knot determines both its original section and its region.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitPiece.interval {x : ℕ → ℝ} {a b j : ℕ} {S : Set ℝ} {L U : ℝ}
    {Z : Finset ℝ} {r : VisitRegion Z} (hx : Route S L U x j) (hb : b ≤ j)
    (hn : (visitPiece Z x a b r).Nonempty) :
    ∃ l h : ℕ, a ≤ l ∧ l ≤ h ∧ h ≤ b ∧ visitPiece Z x a b r = Finset.Icc l h := by
  let P := visitPiece Z x a b r
  let l := P.min' hn
  let h := P.max' hn
  have hl : l ∈ P := min'_mem P hn
  have hh : h ∈ P := max'_mem P hn
  obtain ⟨hl',_,hel⟩ := mem_filter.mp hl
  obtain ⟨hh',hz,heh⟩ := mem_filter.mp hh
  have ha := (mem_Icc.mp hl').1
  have hd := (mem_Icc.mp hh').2
  refine ⟨l,h,ha,le_max' P _ hl,hd,?_⟩
  ext n
  constructor
  · exact fun h => mem_Icc.mpr ⟨min'_le P _ h,le_max' P _ h⟩
  intro hi
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have hj := hd.trans hb
  have hm := h₂.trans hj
  obtain ⟨hn',he⟩ := visitRegion.between
    (hx.mono.monotoneOn (h₁.trans hm) hm h₁) (hx.mono.monotoneOn hm hj h₂)
    hz (hel.trans heh.symm)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans h₁,h₂.trans hd⟩,hn',he.trans hel⟩

theorem VisitSections.piece_disjoint {ι : Type} {X : VisitSections ι}
    (hd : Pairwise (fun i k => Disjoint (Finset.Icc (X.a i) (X.b i))
      (Finset.Icc (X.a k) (X.b k)))) (Z : Finset ℝ) :
    Pairwise (fun s t : ι × VisitRegion Z => Disjoint (X.piece Z s) (X.piece Z t)) := by
  intro s t hst
  refine disjoint_left.mpr fun n hs ht => ?_
  obtain ⟨hs',_,he⟩ := mem_filter.mp hs
  obtain ⟨ht',_,hf⟩ := mem_filter.mp ht
  exact hst (Prod.ext (by_contra fun h => disjoint_left.mp (hd h) hs' ht') (he.symm.trans hf))

end OracleCount.GridCone
