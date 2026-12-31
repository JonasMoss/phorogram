module
public import GridCounts.StableVisitNearPack
import Mathlib.Tactic

/-! # Packing starts by the opposite knots and two extremes per section

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each nearby opposite knot lies inside the section's time span or beyond
one of its extremes. The clipping loss is common to all sections.
-/

open Real Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

theorem visit_end_pack {ι : Type} {S : Set ℝ} {x y : ℕ → ℝ} {j m : ℕ}
    {L b d G : ℝ} {U V : ι → Finset ℕ} {I : Finset ι}
    (hx : Route S 0 L x j)
    (hd : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (U i) (U i'))
    (hj : ∀ i ∈ I, U i ⊆ range j)
    (hcapture : ∀ i ∈ I, ∀ l ∈ U i, ∀ r ∈ U i, ∀ n ≤ m, x l ≤ y n → y n ≤ x r → n ∈ V i)
    (hfar : ∀ A : Finset ℕ, A ⊆ range j → (∀ l ∈ A, ∃ i ∈ I, l ∈ U i) →
      (∀ l ∈ A, ∀ n ≤ m, b < |x l-y n|) → (A.card:ℝ) ≤ G)
    (hb : 0 < b) (hd' : 0 < d) (t : ℝ) :
    (∑ i ∈ I, ((U i).card:ℝ)) ≤ G + ((j:ℝ) - bridgeClip t d x j +
      (1+2*b*t^2/d)*2*(2*(I.card:ℝ)+∑ i ∈ I, ((V i).card:ℝ))) := by
  let A := I.biUnion U
  have he (i) (hi : (U i).Nonempty) : ∃ l r, l ∈ U i ∧ r ∈ U i ∧
      ∀ k ∈ U i, x l ≤ x k ∧ x k ≤ x r := by
    obtain ⟨l,hl,hl'⟩ := exists_min_image (U i) x hi
    obtain ⟨r,hr,hr'⟩ := exists_max_image (U i) x hi
    exact ⟨l,r,hl,hr,fun k hk => ⟨hl' k hk,hr' k hk⟩⟩
  choose! l r hl hr he using he
  let B := I.image (fun i => x (l i)) ∪ I.image (fun i => x (r i))
  let C := B ∪ (I.biUnion V).image y
  have hC : (C.card:ℝ) ≤ 2*(I.card:ℝ) + ∑ i ∈ I, ((V i).card:ℝ) := by
    have h₁ : B.card ≤ I.card + I.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have h₂ : C.card ≤ I.card + I.card + ∑ i ∈ I, (V i).card :=
      (card_union_le _ _).trans (Nat.add_le_add h₁ (card_image_le.trans card_biUnion_le))
    rw [two_mul]
    exact_mod_cast h₂
  have ha : A ⊆ range j := by
    intro k hk
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hk
    exact hj i hi h
  let P (k : ℕ) := ∀ n ≤ m, b < |x k-y n|
  have hf : ((A.filter P).card:ℝ) ≤ G :=
    hfar _ ((filter_subset _ _).trans ha) (fun _ h => mem_biUnion.mp (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  have hc : ∀ k ∈ A.filter (fun k => ¬ P k), ∃ z ∈ C, |x k-z| ≤ b := by
    intro k h
    obtain ⟨hk,hn⟩ := mem_filter.mp h
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hk
    have hne : (U i).Nonempty := ⟨k,hu⟩
    obtain ⟨h₁,h₂⟩ := he i hne k hu
    unfold P at hn
    push Not at hn
    obtain ⟨n,hn,hclose⟩ := hn
    by_cases hleft : x (l i) ≤ y n
    · by_cases hright : y n ≤ x (r i)
      · have hm := hcapture i hi _ (hl i hne) _ (hr i hne) n hn hleft hright
        exact ⟨y n,mem_union_right _ (mem_image_of_mem _ (mem_biUnion.mpr ⟨i,hi,hm⟩)),hclose⟩
      refine ⟨_,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi)),?_⟩
      rw [abs_le] at hclose ⊢
      constructor <;> linarith only [h₂,hclose,hright,hb]
    refine ⟨_,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hi)),?_⟩
    rw [abs_le] at hclose ⊢
    constructor <;> linarith only [h₁,hclose,hleft,hb]
  have hn := hx.visit_near_pack hb hd' t ((filter_subset _ _).trans ha) hc
  rw [← Nat.cast_sum,← card_biUnion (s:=I) (t:=U) (fun i hi i' hi' => hd i hi i' hi')]
  change (A.card:ℝ) ≤ _
  rw [← card_filter_add_card_filter_not P,Nat.cast_add,mul_assoc _ 2]
  exact add_le_add hf (hn.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hC (by norm_num)) (by positivity))))

end OracleCount.GridCone
