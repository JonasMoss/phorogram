module
public import GridCounts.StableVisitNearPack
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
    {Z : Finset ℝ} {S : Set ℝ} {L b d G : ℝ}
    (hx : Route S 0 L X.x X.j)
    (hd : Pairwise (fun i l => Disjoint (Icc (X.a i) (X.b i)) (Icc (X.a l) (X.b l))))
    (hj : ∀ i, X.b i < X.j)
    (hcapture : ∀ s : ι × VisitRegion Z, ∀ i ∈ X.piece Z s, ∀ i' ∈ X.piece Z s,
      ∀ n ≤ Y.j, X.x i ≤ Y.x n → Y.x n ≤ X.x i' → n ∈ Y.piece Z s)
    (hfar : ∀ I : Finset ℕ, I ⊆ range X.j → (∀ i ∈ I, ∃ s, i ∈ X.piece Z s) →
      (∀ i ∈ I, ∀ n ≤ Y.j, b < |X.x i - Y.x n|) → (I.card:ℝ) ≤ G)
    (hb : 0 < b) (hd' : 0 < d) (t : ℝ) :
    (∑ s ∈ univ.filter (fun s => Y.piece Z s = ∅), ((X.piece Z s).card:ℝ)) ≤
      G + ((X.j:ℝ) - bridgeClip t d X.x X.j +
        (1+2*b*t^2/d)*(4*((Fintype.card ι:ℝ)+Z.card))) := by
  let A := univ.filter fun s => Y.piece Z s = ∅
  let I := A.biUnion (X.piece Z)
  let B := univ.filter fun s => (X.piece Z s).Nonempty
  have he (s) (hs : s ∈ B) : ∃ l r, l ∈ X.piece Z s ∧ r ∈ X.piece Z s ∧
      ∀ i ∈ X.piece Z s, X.x l ≤ X.x i ∧ X.x i ≤ X.x r := by
    obtain ⟨l,hl,hl'⟩ := exists_min_image (X.piece Z s) X.x (mem_filter.mp hs).2
    obtain ⟨r,hr,hr'⟩ := exists_max_image (X.piece Z s) X.x (mem_filter.mp hs).2
    exact ⟨l,r,hl,hr,fun i hi => ⟨hl' i hi,hr' i hi⟩⟩
  choose! l r hl hr he using he
  let U := B.image (fun s => X.x (l s)) ∪ B.image (fun s => X.x (r s))
  have hU : 2*(U.card:ℝ) ≤ 4*((Fintype.card ι:ℝ)+Z.card) := by
    have h₁ : U.card ≤ B.card + B.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have h₂ : B.card ≤ Fintype.card ι + Z.card := piece_card hx hd (fun i => (hj i).le) Z
    have h : 2*U.card ≤ 4*(Fintype.card ι + Z.card) := by omega
    exact_mod_cast h
  have hi : I ⊆ range X.j := by
    intro i hi
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hi
    exact mem_range.mpr (((mem_Icc.mp (mem_filter.mp hs).1).2).trans_lt (hj s.1))
  let P (i : ℕ) := ∀ n ≤ Y.j, b < |X.x i - Y.x n|
  have hf : ((I.filter P).card:ℝ) ≤ G := by
    refine hfar _ ((filter_subset _ _).trans hi) ?_ (fun i h => (mem_filter.mp h).2)
    intro i h
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp (mem_filter.mp h).1
    exact ⟨s,hs⟩
  have hc : ∀ i ∈ I.filter (fun i => ¬ P i), ∃ z ∈ U, |X.x i-z| ≤ b := by
    intro i h
    obtain ⟨hi,hn⟩ := mem_filter.mp h
    obtain ⟨s,ha,hs⟩ := mem_biUnion.mp hi
    have hs' : s ∈ B := mem_filter.mpr ⟨mem_univ _,i,hs⟩
    obtain ⟨h₁,h₂⟩ := he s hs' i hs
    unfold P at hn
    push Not at hn
    obtain ⟨n,hn,hclose⟩ := hn
    rw [abs_le] at hclose
    by_cases hleft : X.x (l s) ≤ Y.x n
    · have hright : ¬ Y.x n ≤ X.x (r s) := by
        intro hright
        have hm := hcapture s _ (hl s hs') _ (hr s hs') n hn hleft hright
        rw [(mem_filter.mp ha).2] at hm
        exact notMem_empty _ hm
      refine ⟨_,mem_union_right _ (mem_image_of_mem _ hs'),?_⟩
      rw [abs_le]
      constructor <;> linarith only [h₂,hclose,hright,hb]
    refine ⟨_,mem_union_left _ (mem_image_of_mem _ hs'),?_⟩
    rw [abs_le]
    constructor <;> linarith only [h₁,hclose,hleft,hb]
  have hn := hx.visit_near_pack hb hd' t ((filter_subset _ _).trans hi) hc
  rw [← Nat.cast_sum,← card_biUnion (s:=A) (t:=X.piece Z)
    (fun _ _ _ _ h => X.piece_disjoint hd Z h)]
  change (I.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  exact add_le_add hf (hn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (by positivity))))

end OracleCount.GridCone
