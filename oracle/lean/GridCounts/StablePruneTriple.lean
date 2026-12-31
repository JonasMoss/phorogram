module
public import GridCounts.StablePrune
import Mathlib.Tactic

/-! # Preserving consecutive triples under pruning

For oracle/notes/ratio-one-general.md §8, the zero-price stability
criterion. Charge a lost consecutive triple to one of its deleted sites.
Any site can appear in at most three original triples.
-/

noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open Finset
open scoped Classical

variable {S : Set ℝ} {l r : ℝ} {x y : ℕ → ℝ} {j m : ℕ}

private theorem deleted_card (hx : Route S l r x j) (hy : Route S l r y m)
    (h : ∀ i ≤ m, y i ∈ x '' Set.Iic j) :
    ((range (j+1)).filter (fun i => ¬ UsesSite y m (x i))).card = j-m := by
  have he : ((range (j+1)).filter (fun i => UsesSite y m (x i))).card = m+1 := by
    rw [← card_range (m+1)]
    symm
    choose! f hf hf' using h
    refine card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hf i hi')),
        i,hi',(hf' i hi').symm⟩
    · intro i hi k hk he
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
      exact hy.mono.injOn hi' hk' ((hf' i hi').symm.trans ((congrArg x he).trans (hf' k hk')))
    · intro a ha
      obtain ⟨ha',i,hi,e⟩ := mem_filter.mp ha
      exact ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr hi),hx.mono.injOn (hf i hi)
        (Nat.lt_succ_iff.mp (mem_range.mp ha')) ((hf' i hi).trans e)⟩
  have hn := card_filter_add_card_filter_not (s := range (j+1)) (fun i => UsesSite y m (x i))
  rw [he,card_range] at hn
  omega

private theorem prune_next (hx : Route S l r x j) (hy : Route S l r y m)
    (h : ∀ i ≤ m, y i ∈ x '' Set.Iic j) {i a b : ℕ} (hi : i < j) (ha : a ≤ m) (hb : b ≤ m)
    (h₀ : y a = x i) (h₁ : y b = x (i+1)) : b = a+1 := by
  have hab : a < b := by
    by_contra! hba
    have hle := hy.mono.monotoneOn hb ha hba
    rw [h₀,h₁] at hle
    exact (hx.inc _ hi).not_ge hle
  by_contra hne
  have hmid : a+1 < b := by omega
  obtain ⟨p,hp,he⟩ := h (a+1) (by omega)
  have hl : i < p := by
    by_contra! hpi
    have hle := hx.mono.monotoneOn hp hi.le hpi
    rw [he,← h₀] at hle
    exact (hy.inc a (by omega)).not_ge hle
  have hle := hx.mono.monotoneOn (show i+1 ≤ j from hi) hp hl
  rw [he,← h₁] at hle
  exact (hy.mono (show a+1 ≤ m by omega) hb hmid).not_ge hle

theorem prune_triple (hx : Route S l r x j) (hy : Route S l r y m)
    (h : ∀ i ≤ m, y i ∈ x '' Set.Iic j) (Q : ℝ → ℝ → ℝ → Prop) :
    ((range (j-1)).filter (fun i => Q (x i) (x (i+1)) (x (i+2)))).card ≤
      ((range (m-1)).filter (fun i => Q (y i) (y (i+1)) (y (i+2)))).card + 3*(j-m) := by
  let X := (range (j-1)).filter (fun i => Q (x i) (x (i+1)) (x (i+2)))
  let Y := (range (m-1)).filter (fun i => Q (y i) (y (i+1)) (y (i+2)))
  let D := (range (j+1)).filter (fun i => ¬ UsesSite y m (x i))
  let P (i : ℕ) := UsesSite y m (x i) ∧ UsesSite y m (x (i+1)) ∧ UsesSite y m (x (i+2))
  have hg : (X.filter P).image x ⊆ Y.image y := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi',⟨a,ha,h₀⟩,⟨b,hb,h₁⟩,c,hc,h₂⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hq⟩ := mem_filter.mp hi'
    have hiv := mem_range.mp hi₀
    obtain rfl := prune_next hx hy h (by omega) ha hb h₀ h₁
    obtain rfl := prune_next hx hy h (by omega) hb hc h₁ h₂
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),
      by rw [h₀,h₁,h₂]; exact hq⟩,h₀⟩
  have h₁ : (X.filter P).card ≤ Y.card := by
    refine le_trans (le_of_eq (card_image_of_injOn (f := x) ?_).symm)
      ((card_le_card hg).trans card_image_le)
    intro i hi k hk
    have hi' := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have hk' := mem_range.mp (mem_filter.mp (mem_filter.mp hk).1).1
    exact hx.mono.injOn (show i ≤ j by omega) (show k ≤ j by omega)
  have hd : X.filter (fun i => ¬P i) ⊆ D ∪ D.image (· - 1) ∪ D.image (· - 2) := by
    intro i hi
    obtain ⟨hi',hp⟩ := mem_filter.mp hi
    have hij := mem_range.mp (mem_filter.mp hi').1
    by_cases h₀ : UsesSite y m (x i)
    · by_cases h₁ : UsesSite y m (x (i+1))
      · exact mem_union_right _ (mem_image.mpr ⟨i+2,
          mem_filter.mpr ⟨mem_range.mpr (by omega),fun h₂ => hp ⟨h₀,h₁,h₂⟩⟩,rfl⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i+1,
          mem_filter.mpr ⟨mem_range.mpr (by omega),h₁⟩,rfl⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h₀⟩))
  have h₂ : (X.filter (fun i => ¬P i)).card ≤ 3*(j-m) := by
    have he : D.card = j-m := deleted_card hx hy h
    rw [← he,show 3*D.card = D.card+D.card+D.card by omega]
    exact (card_le_card hd).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le))
  exact (card_filter_add_card_filter_not (s := X) P).symm.le.trans (Nat.add_le_add h₁ h₂)

open Set

/-- A test on consecutive triples loses at most three hits per deletion. -/
theorem turnNear.test_count_le {W : ℝ → ℝ} {u t γ B : ℝ}
    (hx : turnNear S l r γ W x j) (hs : (S ∩ Set.Icc l r).Finite)
    (ht : 0 < t) (hut : u*t^5 = 1) (Q : ℝ → ℝ → ℝ → Prop)
    (h : ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, turnNear S l r γ W y m →
      BestPath (x '' Set.Iic j) (fee W id (linePrice u (-1))) y m →
      (((range (m-1)).filter (fun i => Q (y i) (y (i+1)) (y (i+2)))).card:ℝ) ≤ B) :
    (((range (j-1)).filter (fun i => Q (x i) (x (i+1)) (x (i+2)))).card:ℝ) ≤ B + 3*(γ*t^6) := by
  obtain ⟨y,m,hy,hb,hm,hd⟩ := hx.prune hs ht hut
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (prune_triple hx.1 hy.1 hb.mem Q)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_ofNat] at hc
  exact hc.trans (add_le_add (h hy hb) (mul_le_mul_of_nonneg_left hd (by norm_num)))

end OracleCount.GridCone
