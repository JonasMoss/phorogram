module
public import GridCounts.StableVisitRegion
import Mathlib.Tactic

/-! # Counting the knots left between cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every remaining knot belongs to exactly one section and one region.
Strict increase makes the removed knots inject into the cut times.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem VisitSections.piece_loss {ι : Type} [Fintype ι] {X : VisitSections ι}
    {S : Set ℝ} {L U : ℝ} (hx : Route S L U X.x X.j)
    (ha : ∀ i, X.a i ≤ X.b i) (hb : ∀ i, X.b i ≤ X.j)
    (hd : Pairwise (fun i k => Disjoint (Icc (X.a i) (X.b i)) (Icc (X.a k) (X.b k))))
    (Z : Finset ℝ) {Z₀ : Finset ℝ} (hs : ∀ n ≤ X.j, X.x n ∈ Z → X.x n ∈ Z₀) :
    let F := ∑ s : ι × VisitRegion Z, ((X.piece Z s).card:ℝ)
    0 ≤ X.total + Fintype.card ι - F ∧ X.total + Fintype.card ι - F ≤ Z₀.card := by
  intro F
  let I := univ.biUnion fun i => Icc (X.a i) (X.b i)
  have hI : (I.card:ℝ) = X.total + Fintype.card ι := by
    unfold I
    rw [card_biUnion (fun i _ k _ h => hd h),Nat.cast_sum]
    have h (i : ι) : ((Icc (X.a i) (X.b i)).card:ℝ) = ((X.b i-X.a i:ℕ):ℝ)+1 := by
      have hi := ha i
      rw [Nat.card_Icc,show X.b i + 1 - X.a i = X.b i - X.a i + 1 by omega]
      push_cast
      rfl
    simp only [h,sum_add_distrib,total]
    simp
  have hP : (I.filter (fun n => X.x n ∉ Z)) = univ.biUnion (X.piece Z) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hm,hz⟩ := mem_filter.mp hn
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
      exact mem_biUnion.mpr ⟨(i,visitRegion Z (X.x n)),mem_univ _,mem_filter.mpr ⟨hi,hz,rfl⟩⟩
    intro hn
    obtain ⟨⟨i,r⟩,_,hm⟩ := mem_biUnion.mp hn
    obtain ⟨hi,hz,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hi⟩,hz⟩
  have hF : ((I.filter (fun n => X.x n ∉ Z)).card:ℝ) = F := by
    rw [hP,card_biUnion,Nat.cast_sum]
    intro s _ t _ h
    refine disjoint_left.mpr fun n hn hm => ?_
    obtain ⟨hi,_,hr⟩ := mem_filter.mp hn
    obtain ⟨hk,_,hs⟩ := mem_filter.mp hm
    apply h
    refine Prod.ext ?_ (hr.symm.trans hs)
    exact Classical.byContradiction fun he => disjoint_left.mp (hd he) hi hk
  let J := I.filter fun n => X.x n ∈ Z
  have hj (n : ℕ) (hn : n ∈ J) : n ≤ X.j := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp hn).1
    exact (mem_Icc.mp hi).2.trans (hb i)
  have hJ : J.card ≤ Z₀.card :=
    card_le_card_of_injOn X.x (fun n hn => hs n (hj n hn) (mem_filter.mp hn).2)
      (fun n hn m hm he => hx.mono.injOn (hj n hn) (hj m hm) he)
  have he : X.total + Fintype.card ι - F = (J.card:ℝ) := by
    rw [← hI,← hF,← card_filter_add_card_filter_not (s:=I) (fun n => X.x n ∈ Z),
      Nat.cast_add,add_sub_cancel_right]
  rw [he]
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hJ⟩

theorem VisitSections.piece_count {ι : Type} [Fintype ι] {X : VisitSections ι}
    {S : Set ℝ} {L U : ℝ} (hx : Route S L U X.x X.j)
    (ha : ∀ i, X.a i ≤ X.b i) (hb : ∀ i, X.b i ≤ X.j)
    (hd : Pairwise (fun i k => Disjoint (Icc (X.a i) (X.b i)) (Icc (X.a k) (X.b k))))
    (Z : Finset ℝ) :
    let F := ∑ s : ι × VisitRegion Z, ((X.piece Z s).card:ℝ)
    0 ≤ X.total + Fintype.card ι - F ∧ X.total + Fintype.card ι - F ≤ Z.card := by
  exact X.piece_loss hx ha hb hd Z (fun _ _ h => h)

end OracleCount.GridCone
