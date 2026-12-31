module
public import GridCounts.StableVisitClean
import Mathlib.Tactic

/-! # Mixed blocks cost an exception to order

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each ordered start is missed, and so is its successor. The missed
starts omitted by either of these lists cost at most twice the
loss. Outside their blocks, adjacent starts have the same status.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {L b h : ℝ} {x y : ℕ → ℝ} {j m M : ℕ} {W : ℝ → ℝ}

private theorem ordered_next (hx : Route S 0 L x j) (hy : Route S 0 L y m) (hM : 0 < M) :
    (orderedKnots W h M x j y m).image Nat.succ ⊆ missedKnots x j y m := by
  intro a ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
  obtain ⟨_,hj,σ,_,hr⟩ := mem_filter.mp hk
  obtain ⟨l,hl,hl₁,hl₂,_⟩ := (hr 0 hM).2.1
  have hu : ¬ UsesSite y m (x (k+2)) := by
    rintro ⟨n,hn,hn'⟩
    rw [← hn'] at hl₁ hl₂
    have h₁ := (hy.mono.lt_iff_lt hl.le hn).mp hl₁
    have h₂ := (hy.mono.lt_iff_lt hn hl).mp hl₂
    omega
  have hk' : k+2 < j := lt_of_le_of_ne (by omega) fun he =>
    hu ⟨m,le_rfl,by rw [he,hx.right,hy.right]⟩
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hu⟩

private theorem visit_status {f : ℕ → ℕ} {i : ℕ} {A : ℕ → Prop}
    (hf : ∀ l k : ℕ, l ≤ k → k < j → f l ≤ f k)
    (hs : ∀ l : ℕ, l+1 < j → f l = i → f (l+1) = i → (A l ↔ A (l+1)))
    (l k : ℕ) (hl : l < j) (hk : k < j) (hl' : f l = i) (hk' : f k = i) : A l ↔ A k := by
  have aux (a c : ℕ) (hac : a ≤ c) (hc : c < j) (ha' : f a = i) (hc' : f c = i) : A a ↔ A c := by
    induction c, hac using Nat.le_induction with
    | base => rfl
    | succ c hac ih =>
      have he : f c = i := le_antisymm ((hf c _ (Nat.le_succ c) hc).trans_eq hc')
        (ha'.symm.trans_le (hf a c hac (by omega)))
      exact (ih (by omega) he).trans (hs c hc he hc')
  rcases le_total l k with h|h
  · exact aux l k h hk hl' hk'
  exact (aux k l h hl hk' hl').symm

theorem visit_clean_cover (hx : Route S 0 L x j) (hy : Route S 0 L y m)
    (hb : 0 < b) (hM : 0 < M) (P r : ℕ) :
    ∃ U : Finset ℕ, U.card ≤ 2*(visitLoss W h M x j y m).card ∧
      ∀ i ∉ U, visitClean b P r W h M x j y m i ∨ visitShared b P r x j y m i := by
  let O := orderedKnots W h M x j y m
  let K := missedKnots x j y m
  let T := O.image Nat.succ
  let f := fun l => visitBlock b P r (x l)
  let U := ((K \ O) ∪ (K \ T)).image (fun k => f (k+1))
  have ho : O ⊆ K := filter_subset _ _
  have ht : T ⊆ K := ordered_next hx hy hM
  have hc : (K \ T).card = (K \ O).card := by
    rw [card_sdiff_of_subset ho,card_sdiff_of_subset ht,
      show T.card = O.card from card_image_of_injective _ Nat.succ_injective]
  refine ⟨U,card_image_le.trans ((card_union_le _ _).trans ?_),?_⟩
  · rw [hc,two_mul]
    exact le_rfl
  intro i hi
  have hf (l k : ℕ) (hl : l ≤ k) (hk : k < j) : f l ≤ f k := by
    have hle := hx.mono.monotoneOn (hl.trans hk.le) hk.le hl
    exact Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.floor_mono (div_le_div_of_nonneg_right hle hb.le)) _)
  have hk (l : ℕ) (hl : l < j) (he : f l = i) (hu : ¬ UsesSite y m (x l)) :
      ∃ k ∈ O, k ∈ T ∧ l = k+1 := by
    cases l with
    | zero => exact (hu ⟨0,Nat.zero_le _,hy.left.trans hx.left.symm⟩).elim
    | succ k =>
      have hmem : k ∈ K := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hu⟩
      have hn : k ∉ (K \ O) ∪ (K \ T) := fun h => hi (mem_image.mpr ⟨k,h,he⟩)
      exact ⟨k,by_contra fun h => hn (mem_union_left _ (mem_sdiff.mpr ⟨hmem,h⟩)),
        by_contra fun h => hn (mem_union_right _ (mem_sdiff.mpr ⟨hmem,h⟩)),rfl⟩
  have hs (l : ℕ) (hl : l+1 < j) (he : f l = i) (he' : f (l+1) = i) :
      (¬ UsesSite y m (x l)) ↔ ¬ UsesSite y m (x (l+1)) := by
    constructor
    · intro h
      obtain ⟨k,hk',_,rfl⟩ := hk l (by omega) he h
      exact (mem_filter.mp (ht (mem_image_of_mem Nat.succ hk'))).2.2
    · intro h
      obtain ⟨k,_,hk',heq⟩ := hk _ hl he' h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk'
      rw [show l = n+1 by omega]
      exact (mem_filter.mp (ho hn)).2.2
  by_cases hshared : visitShared b P r x j y m i
  · exact Or.inr hshared
  unfold visitShared at hshared
  push Not at hshared
  obtain ⟨l,hl,he,hu⟩ := hshared
  left
  intro k hk' he'
  have h := (visit_status (A:=fun n => ¬ UsesSite y m (x n)) hf hs l k hl hk' he he').mp hu
  obtain ⟨n,hn,_,hen⟩ := hk k hk' he' h
  exact ⟨n,hn,hen⟩

end OracleCount.GridCone
