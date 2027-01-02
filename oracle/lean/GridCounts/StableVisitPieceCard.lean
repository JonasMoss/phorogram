module
public import GridCounts.StableVisitRealizedWindow
import Mathlib.Tactic

/-! # The number of nonempty pieces after cutting at missed times

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A piece is either in the initial region of its parent or follows a last
cut inside its parent. A cut determines the parent and the region.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

private theorem visitRegion.last_cut {Z : Finset ℝ} {a b : ℝ}
    (hab : a ≤ b) (hne : visitRegion Z b ≠ visitRegion Z a) :
    ∃ z ∈ Z, a ≤ z ∧ z < b ∧ (visitRegion Z b).val = Z.filter (· ≤ z) := by
  let U := Z.filter (· < b)
  have h : ∃ y ∈ U, a ≤ y := by
    by_contra! hh
    apply hne
    exact Subtype.ext (Subset.antisymm
      (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,hh y hy⟩)
      (fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans_le hab⟩))
  obtain ⟨y,hy,hya⟩ := h
  have hu : U.Nonempty := ⟨y,hy⟩
  obtain ⟨hz,hb⟩ := mem_filter.mp (max'_mem U hu)
  refine ⟨_,hz,hya.trans (le_max' _ _ hy),hb,Subset.antisymm ?_ ?_⟩
  · exact fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,le_max' _ _ hw⟩
  exact fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.trans_lt hb⟩

theorem VisitSections.piece_card {ι : Type} [Fintype ι] {X : VisitSections ι}
    {S : Set ℝ} {L R : ℝ} (hx : Route S L R X.x X.j)
    (hd : Pairwise (fun i l => Disjoint (Icc (X.a i) (X.b i)) (Icc (X.a l) (X.b l))))
    (hb : ∀ i, X.b i ≤ X.j) (Z : Finset ℝ) :
    (univ.filter (fun s : ι × VisitRegion Z => (X.piece Z s).Nonempty)).card ≤
      Fintype.card ι + Z.card := by
  let U := univ.filter (fun s : ι × VisitRegion Z => (X.piece Z s).Nonempty)
  let P (s : ι × VisitRegion Z) := s.2 = visitRegion Z (X.x (X.a s.1))
  let V := U.filter fun s => ¬ P s
  rw [← card_filter_add_card_filter_not (s:=U) P,← card_univ]
  refine Nat.add_le_add ?_ ?_
  · refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
    intro s hs t ht he
    refine Prod.ext he ?_
    exact (mem_filter.mp hs).2.trans ((congrArg (fun i => visitRegion Z (X.x (X.a i))) he).trans
      (mem_filter.mp ht).2.symm)
  have hc (s) (hs : s ∈ V) : ∃ z ∈ Z, X.a s.1 ≤ X.j ∧
      X.x (X.a s.1) ≤ z ∧ z < X.x (X.b s.1) ∧ s.2.val = Z.filter (· ≤ z) := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hs
    obtain ⟨n,h⟩ := (mem_filter.mp hs).2
    obtain ⟨hm,_,he⟩ := mem_filter.mp h
    obtain ⟨ha,hb'⟩ := mem_Icc.mp hm
    have hj := hb'.trans (hb s.1)
    have h₁ := hx.mono.monotoneOn (ha.trans hj) hj ha
    have h₂ := hx.mono.monotoneOn hj (hb s.1) hb'
    obtain ⟨z,hz,hl,hr,hf⟩ := visitRegion.last_cut (Z:=Z) h₁ (fun e => hn (he.symm.trans e))
    exact ⟨z,hz,ha.trans hj,hl,hr.trans_le h₂,by rw [← he,hf]⟩
  choose! z hz hj hl hr hf using hc
  refine card_le_card_of_injOn z (fun s hs => hz s hs) ?_
  intro s hs t ht he
  refine Prod.ext ?_ (Subtype.ext (by rw [hf s hs,hf t ht,he]))
  have h (s) (hs : s ∈ V) (t) (ht : t ∈ V) (he : z s = z t) : X.a s.1 ≤ X.b t.1 :=
    ((hx.mono.lt_iff_lt (hj s hs) (hb t.1)).mp (((hl s hs).trans_eq he).trans_lt (hr t ht))).le
  by_contra hne
  rcases le_total (X.a s.1) (X.a t.1) with hst|hts
  · exact disjoint_left.mp (hd hne) (mem_Icc.mpr ⟨hst,h t ht s hs he.symm⟩)
      (mem_Icc.mpr ⟨le_rfl,h t ht t ht rfl⟩)
  exact disjoint_left.mp (hd hne) (mem_Icc.mpr ⟨le_rfl,h s hs s hs rfl⟩)
    (mem_Icc.mpr ⟨hts,h s hs t ht he⟩)

end OracleCount.GridCone
