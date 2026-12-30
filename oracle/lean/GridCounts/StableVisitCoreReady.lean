module
public import GridCounts.StableVisitCoreGap
import Mathlib.Tactic

/-! # Signed counts on interior blocks ready for exchange

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Charge the absolute differences on failed blocks first. Each remaining
block touching an endpoint costs at most the common count cap.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_core_ready {b u D K J H κ e : ℝ} {x y : ℕ → ℝ} {j m : ℕ} {W : ℝ → ℝ}
    (hK : 0 < K) (L : ℝ)
    (h : ∀ I : Finset ℕ, (∑ i ∈ I with ¬visitReady u b 1 0 W D K J H κ x j y m i,
      |visitLoad b 1 0 y m i - visitLoad b 1 0 x j i|) ≤ e) :
    ∃ I ⊆ visitIndices b 1 0 x j y m, (∀ i ∈ I, visitBlock b 1 0 0 ≠ i ∧
      visitBlock b 1 0 L ≠ i ∧ visitReady u b 1 0 W D K J H κ x j y m i) ∧
      |((j:ℝ)-m) - ∑ i ∈ I, (visitLoad b 1 0 x j i - visitLoad b 1 0 y m i)| ≤ e + 2*K := by
  let A := visitIndices b 1 0 x j y m
  let F := visitReady u b 1 0 W D K J H κ x j y m
  let G (i : ℕ) := visitBlock b 1 0 0 ≠ i ∧ visitBlock b 1 0 L ≠ i
  let f (i : ℕ) := visitLoad b 1 0 x j i - visitLoad b 1 0 y m i
  let B := A.filter F
  let C := B.filter fun i => ¬G i
  refine ⟨B.filter G,(filter_subset _ _).trans (filter_subset _ _),?_,?_⟩
  · intro i hi
    obtain ⟨hb,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨h₁,h₂,(mem_filter.mp hb).2⟩
  have he : |(j:ℝ)-m - ∑ i ∈ B, f i| ≤ e := by
    have ht : (∑ i ∈ A, f i) = (j:ℝ)-m := by
      unfold f
      rw [sum_sub_distrib,visitLoad_total (I:=A) subset_union_left,
        visitLoad_total (I:=A) subset_union_right]
    rw [← ht,← sum_filter_add_sum_filter_not A F,add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold f
    simp_rw [abs_sub_comm (visitLoad b 1 0 x j _)]
    exact h A
  have hc : (C.card:ℝ) ≤ 2 := by
    have hs : C ⊆ {visitBlock b 1 0 0,visitBlock b 1 0 L} := by
      intro i hi
      have hn := (mem_filter.mp hi).2
      simp only [G,not_and,ne_eq,not_not] at hn
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr fun h => (hn (Ne.symm h)).symm
    have hh := (card_le_card hs).trans (card_insert_le _ _)
    rw [card_singleton] at hh
    exact_mod_cast hh
  have hk : |(∑ i ∈ B, f i) - ∑ i ∈ B with G i, f i| ≤ 2*K := by
    rw [← sum_filter_add_sum_filter_not B G,add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _i ∈ C, K) ?_ ?_)
    · refine sum_le_sum fun i hi => ?_
      have hi' : F i := (mem_filter.mp (mem_filter.mp hi).1).2
      have ha : 0 ≤ visitLoad b 1 0 x j i := Nat.cast_nonneg _
      have hb : 0 ≤ visitLoad b 1 0 y m i := Nat.cast_nonneg _
      have hw := hi'.1.1
      unfold visitWeight at hw
      exact abs_sub_le_iff.mpr ⟨by linarith only [hw,hb],by linarith only [hw,ha]⟩
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hK.le
  exact (abs_sub_le _ (∑ i ∈ B, f i) _).trans (add_le_add he hk)

end OracleCount.GridCone
