module
public import GridCounts.StableVisitSparseComparison
import Mathlib.Tactic

/-! # Cutting a pair of ends without meetings into smaller intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each refined interval lies in one original region. A cut removes
all vertices at its time from both routes. The remaining intervals
still contain every opposite vertex between two of their own.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {ι : Type} [Fintype ι] {X Y : VisitSections ι} {S : Set ℝ} {L : ℝ}
    {Z Z' : Finset ℝ} {W : ℝ → ℝ} {U V : ι × VisitRegion Z → Finset ℕ}

private def visitCoarseIndex (Z : Finset ℝ) (j : ι × VisitRegion Z') : ι × VisitRegion Z :=
  (j.1,⟨Z ∩ j.2.val,mem_powerset.mpr inter_subset_left⟩)

private theorem visit_refine_piece
    (hd : Pairwise (fun i k => Disjoint (Finset.Icc (X.a i) (X.b i))
      (Finset.Icc (X.a k) (X.b k))))
    (hz : Z ⊆ Z') (hu : ∀ i, U i ⊆ X.piece Z i) (j : ι × VisitRegion Z') :
    X.piece Z' j ∩ univ.biUnion U =
      (U (visitCoarseIndex Z j)).filter fun n =>
        X.x n ∉ Z' ∧ visitRegion Z' (X.x n) = j.2 := by
  let i := visitCoarseIndex Z j
  ext n
  constructor
  · intro h
    obtain ⟨hn,hU⟩ := mem_inter.mp h
    obtain ⟨hn',hm,he⟩ := mem_filter.mp hn
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hU
    have hi : n ∈ X.piece Z i := by
      refine mem_filter.mpr ⟨hn',fun h => hm (hz h),Subtype.ext ?_⟩
      change Z.filter (· < X.x n) = Z ∩ j.2.val
      rw [← he]
      ext z
      change z ∈ Z.filter (· < X.x n) ↔ z ∈ Z ∩ Z'.filter (· < X.x n)
      simp only [mem_filter,mem_inter]
      exact ⟨fun h => ⟨h.1,hz h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    have hki : k = i := by
      by_contra hne
      exact disjoint_left.mp (VisitSections.piece_disjoint hd Z hne) (hu k hk) hi
    subst k
    exact mem_filter.mpr ⟨hk,hm,he⟩
  · intro h
    obtain ⟨hu',hm,he⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hu i hu')).1,hm,he⟩,
      mem_biUnion.mpr ⟨i,mem_univ _,hu'⟩⟩

private theorem visitContains.refine_region {x y : ℕ → ℝ} {m : ℕ}
    {P Q : Finset ℕ} (h : visitContains x y m P Q) (r : VisitRegion Z') :
    visitContains x y m
      (P.filter fun n => x n ∉ Z' ∧ visitRegion Z' (x n) = r)
      (Q.filter fun n => y n ∉ Z' ∧ visitRegion Z' (y n) = r) := by
  intro a ha b hb n hn hl hr
  obtain ⟨ha,_,he⟩ := mem_filter.mp ha
  obtain ⟨hb,hz,hf⟩ := mem_filter.mp hb
  obtain ⟨hz',hg⟩ := visitRegion.between hl hr hz (he.trans hf.symm)
  exact mem_filter.mpr ⟨h a ha b hb n hn hl hr,hz',hg.trans he⟩

theorem visit_refine_end (hx : Route S 0 L X.x X.j) (hy : Route S 0 L Y.x Y.j)
    (hj : ∀ i, X.b i ≤ X.j) (hm : ∀ i, Y.b i ≤ Y.j)
    (hd : Pairwise (fun i k => Disjoint (Finset.Icc (X.a i) (X.b i))
      (Finset.Icc (X.a k) (X.b k))))
    (he : Pairwise (fun i k => Disjoint (Finset.Icc (Y.a i) (Y.b i))
      (Finset.Icc (Y.a k) (Y.b k))))
    (hz : Z ⊆ Z') (hu : ∀ i, U i ⊆ X.piece Z i) (hv : ∀ i, V i ⊆ Y.piece Z i)
    (hf : ∀ i, (U i = ∅ ∧ V i = ∅) ∨ visitFreeEnd W X.x Y.x X.j Y.j (U i) (V i))
    (j : ι × VisitRegion Z') :
    let P := X.piece Z' j ∩ univ.biUnion U
    let Q := Y.piece Z' j ∩ univ.biUnion V
    visitContains X.x Y.x Y.j P Q ∧ visitContains Y.x X.x X.j Q P ∧
      (P.Nonempty → Q.Nonempty → visitFreeEnd W X.x Y.x X.j Y.j P Q) := by
  rw [visit_refine_piece hd hz hu,visit_refine_piece he hz hv]
  let i := visitCoarseIndex Z j
  rcases hf i with ⟨hu',hv'⟩|⟨hc,hc',a,b,c,d,hab,hcd,hU,hV,hfree⟩
  · simp [i] at hu' hv'
    simp [hu',hv',visitContains]
  have hb : b ≤ X.j := by
    have hb' : b ∈ U i := hU.symm ▸ mem_Icc.mpr ⟨hab,le_rfl⟩
    exact (mem_Icc.mp (mem_filter.mp (hu i hb')).1).2.trans (hj i.1)
  have hd' : d ≤ Y.j := by
    have hd' : d ∈ V i := hV.symm ▸ mem_Icc.mpr ⟨hcd,le_rfl⟩
    exact (mem_Icc.mp (mem_filter.mp (hv i hd')).1).2.trans (hm i.1)
  have h₁ := hc.refine_region j.2
  have h₂ := hc'.refine_region j.2
  refine ⟨h₁,h₂,fun hp hq => ⟨h₁,h₂,?_⟩⟩
  dsimp only [i] at hU hV
  rw [hU] at hp
  rw [hV] at hq
  obtain ⟨l,r,hal,hlr,hrb,hp'⟩ := visitPiece.interval hx hb
    (show (visitPiece Z' X.x a b j.2).Nonempty from hp)
  obtain ⟨s,t,hcs,hst,htd,hq'⟩ := visitPiece.interval hy hd'
    (show (visitPiece Z' Y.x c d j.2).Nonempty from hq)
  refine ⟨l,r,s,t,hlr,hst,?_,?_,?_⟩
  · rw [hU]
    exact hp'
  · rw [hV]
    exact hq'
  exact fun k hk hk' n hn hn' => hfree k (hal.trans hk) (hk'.trans_le hrb)
    n (hcs.trans hn) (hn'.trans_le htd)

end OracleCount.GridCone
