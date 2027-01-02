module
public import GridCounts.StableVisitFault
public import GridCounts.StableVisitSmooth
import Mathlib.Tactic

/-! # Size and regularity of the candidate sites in an unmarked block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Each visit contributes a start and fewer than N contacts. At a start
use the two adjacent bins, and at a contact use its outgoing bin.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u D A H C b L : ℝ} {hu : 0 < u} {W : ℝ → ℝ} {x : ℕ → ℝ} {P r N j i : ℕ}

theorem visitUnmarked.smooth (h : visitUnmarked b P r (visitFault hu D A H N) W x j i)
    (hx : Route (latticeSites 0 u) 0 L x j) (hH : 0 < H) (hA : 0 ≤ A)
    (hs : ∀ n ≤ j, ∀ l ≤ j, |W (x n)-W (x l)| ≤ C*|x n-x l|) :
    ∀ z ∈ visitPool hu D A b P r W x j i, visitSmooth u (H+C*u+A) W z := by
  intro z hz
  obtain ⟨l,hl,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hl,hi⟩ := mem_filter.mp hl
  replace hl := mem_range.mp hl
  obtain ⟨hp,he,hf⟩ := h l hl hi
  have hs' := hs (l+1) hl l hl.le
  rcases mem_insert.mp hz with rfl|hz
  · have sep (n : ℕ) (hn : n < j) : x n + u ≤ x (n+1) :=
      le_sub_iff_add_le'.mp
        (lattice_sep 0 hu _ (hx.mem n hn.le) _ (hx.mem _ hn) (hx.inc n hn))
    have h₁ := sep (l-1) (by omega)
    rw [show l-1+1 = l by omega] at h₁
    have hk := visitSmooth_knot hu hH h₁ (sep l hl) (hs l hl.le (l-1) (by omega)) hs'
      (fun hh => he (.inl hh)) (fun hh => hf (.inl hh))
    exact ⟨hk.1.trans (le_add_of_nonneg_right hA),hk.2.trans (le_add_of_nonneg_right hA)⟩
  · by_cases hd : x (l+1)-x l ≤ D
    · rw [ite_eq_left hd] at hz
      obtain ⟨hg,hz⟩ := mem_filter.mp hz
      exact visitSmooth_contact hu hH (stripGrid_mem hu (mem_filter.mp hg).1) hd hs' hz
        (fun hh => hf (.inr (.inl hh)))
    · simp [hd] at hz

theorem visitUnmarked.pool_card (h : visitUnmarked b P r (visitFault hu D A H N) W x j i) :
    ((visitPool hu D A b P r W x j i).card:ℝ) ≤ visitLoad b P r x j i * N := by
  let S := (range j).filter fun l => visitBlock b P r (x l) = i
  suffices (visitPool hu D A b P r W x j i).card ≤ S.card * N by
    unfold visitLoad
    exact_mod_cast this
  calc
    _ ≤ ∑ l ∈ S, (visitPieces hu D A W x l).card := card_biUnion_le
    _ ≤ ∑ _l ∈ S, N := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hl,hi⟩ := mem_filter.mp hl
      have hf := (h l (mem_range.mp hl) hi).2.2
      have hm : (rimPoints hu D A W (x l) (x (l+1))).card < N :=
        lt_of_not_ge fun hn => hf (.inr (.inr hn))
      unfold visitPieces
      refine (card_insert_le _ _).trans ?_
      split
      · exact hm
      · rw [card_empty]
        omega
    _ = _ := by rw [sum_const,smul_eq_mul]

end OracleCount.GridCone
