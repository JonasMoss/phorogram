module
public import GridCounts.StableRunBin
import Mathlib.Tactic

/-! # Retaining a prescribed set of edges

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sort selected knots with both endpoints and the first positive knot.
An original edge survives whenever both ends survive.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {r : ℝ} {x : ℕ → ℝ} {j : ℕ}

theorem Route.sparse_sites (hx : Route S 0 r x j) (A : Finset ℝ) :
    ∃ (y : ℕ → ℝ) (m : ℕ), Route S 0 r y m ∧ (∀ i ≤ m, y i ∈ x '' Set.Iic j) ∧
      m ≤ A.card+3 ∧ UsesSite y m (x (min 1 j)) ∧
      ∀ z ∈ A, UsesSite x j z → UsesSite y m z := by
  let B := A.filter (UsesSite x j)
  let F := insert (x 0) (insert (x j) (insert (x (min 1 j)) B))
  have hf : ∀ z ∈ F, UsesSite x j z := by
    intro z hz
    simp only [F,mem_insert] at hz
    rcases hz with rfl|rfl|rfl|hz
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · exact ⟨j,le_rfl,rfl⟩
    · exact ⟨_,min_le_right _ _,rfl⟩
    · exact (mem_filter.mp hz).2
  have hf₀ : 0 < F.card := card_pos.mpr ⟨x 0,mem_insert_self _ _⟩
  let m := F.card-1
  let e := F.orderEmbOfFin rfl
  let k (i : ℕ) : Fin F.card := ⟨min i m,by unfold m; omega⟩
  let y (i) := e (k i)
  have hs : Set.range e = ↑F := F.range_orderEmbOfFin rfl
  have hxy (i) : y i ∈ x '' Set.Iic j := hf _ (show y i ∈ (F : Set ℝ) by
    rw [← hs]; exact Set.mem_range_self (k i))
  have hv (z) (hz : z ∈ F) : UsesSite y m z := by
    obtain ⟨i,rfl⟩ : z ∈ Set.range e := hs.symm ▸ hz
    have hi : i.val ≤ m := by unfold m; omega
    exact ⟨_,hi,congrArg e (show k i.val = i from Fin.ext (min_eq_left hi))⟩
  have hy : Monotone y := fun _ _ hij => e.monotone (show k _ ≤ k _ from min_le_min hij le_rfl)
  have hsite (i) : y i ∈ S ∩ Set.Icc 0 r := by
    obtain ⟨a,ha,ea⟩ := hxy i
    exact ea ▸ hx.site ha
  refine ⟨y,m,⟨?_,?_,fun i _ => (hsite i).1,?_⟩,fun i _ => hxy i,?_,
    hv _ (by simp [F]),fun z hz hu => hv z ?_⟩
  · obtain ⟨i,_,hi⟩ := hv (x 0) (by simp [F])
    exact le_antisymm ((hy (Nat.zero_le i)).trans_eq (hi.trans hx.left)) (hsite 0).2.1
  · obtain ⟨i,hi,he⟩ := hv (x j) (by simp [F])
    exact le_antisymm (hsite m).2.2 ((he.trans hx.right).symm.trans_le (hy hi))
  · intro i hi
    exact e.strictMono (show k i < k (i+1) from
      show min i m < min (i+1) m by omega)
  · have hB : B.card ≤ A.card := card_filter_le _ _
    have h₁ := card_insert_le (x (min 1 j)) B
    have h₂ := card_insert_le (x j) (insert (x (min 1 j)) B)
    have h₃ := card_insert_le (x 0) (insert (x j) (insert (x (min 1 j)) B))
    unfold m F
    omega
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hz,hu⟩)))

theorem Route.sparse_edges (hx : Route S 0 r x j) {E : Finset (ℝ × ℝ)}
    (hE : E ⊆ routeEdges x j) :
    ∃ (y : ℕ → ℝ) (m : ℕ), Route S 0 r y m ∧ (∀ i ≤ m, y i ∈ x '' Set.Iic j) ∧
      m ≤ 2*E.card+3 ∧ E ⊆ routeEdges y m := by
  let A := E.image Prod.fst ∪ E.image Prod.snd
  obtain ⟨y,m,hy,hxy,hm,_,hv⟩ := hx.sparse_sites A
  have hc : A.card ≤ 2*E.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine ⟨y,m,hy,hxy,by omega,?_⟩
  intro e he
  obtain ⟨n,hn,rfl⟩ := mem_image.mp (hE he)
  have hn' := (mem_Ico.mp hn).2
  obtain ⟨i,hi,a,b,ha,hn₁,hb,hl,hr⟩ := hy.coarse_cover hx hxy hn'
  have ha' : a = n := by
    refine ha.eq_or_lt.resolve_right fun h => hy.coarse_interior hx hi hb hl hr h hn₁ ?_
    exact hv _ (mem_union_left _ (mem_image_of_mem Prod.fst he)) ⟨n,hn'.le,rfl⟩
  have hb' : b = n+1 := by
    refine ((show n+1 ≤ b from hn₁).eq_or_lt.resolve_right fun h =>
      hy.coarse_interior hx hi hb hl hr (show a < n+1 by omega) h ?_).symm
    exact hv _ (mem_union_right _ (mem_image_of_mem Prod.snd he)) ⟨n+1,hn',rfl⟩
  exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,hi⟩,by rw [← hl,← hr,ha',hb']⟩

end OracleCount.GridCone
