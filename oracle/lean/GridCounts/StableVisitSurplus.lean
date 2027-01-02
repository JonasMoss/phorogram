module
public import GridCounts.StableVisitRatio
import Mathlib.Tactic

/-! # The count surplus on blocks with comparable masses

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the uniform mass bound once to all small reference blocks and
once to all blocks where the rival exceeds twice the comparison factor.
Every remaining positive excess below the cutoff costs at most c X.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def surplusBlocks (I : Finset ℕ) (X Y : ℕ → ℝ) (s A c : ℝ) :=
  I.filter fun i => s ≤ X i ∧ (1+c)*X i ≤ Y i ∧ Y i ≤ 2*A*X i

variable {I : Finset ℕ} {X Y : ℕ → ℝ} {s A c e : ℝ}

theorem visit_surplus (hs : 0 ≤ s) (ha : 0 < A) (hc : 0 < c) (_he : 0 ≤ e)
    (hx : ∀ i ∈ I, 0 ≤ X i) (hy : ∀ i ∈ I, 0 ≤ Y i)
    (h : ∀ J : Finset ℕ, J ⊆ I → ∑ i ∈ J, Y i ≤ e + A * ∑ i ∈ J, X i) :
    ∑ i ∈ I, (Y i-X i) ≤ ∑ i ∈ surplusBlocks I X Y s A c, (Y i-X i) +
      (3*e + A*s*I.card + c * ∑ i ∈ I, X i) := by
  let J := I.filter fun i => X i < s
  let K := I.filter fun i => 2*A*X i < Y i
  have hJ : ∑ i ∈ J, Y i ≤ e + A*s*I.card := by
    refine (h J (filter_subset _ _)).trans (add_le_add le_rfl ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    calc
      _ ≤ ∑ _i ∈ J, s := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
      _ = s*J.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
        (show J ⊆ I from filter_subset _ _))) hs
  have hK : ∑ i ∈ K, Y i ≤ 2*e := by
    have ht : 2*A*(∑ i ∈ K, X i) ≤ ∑ i ∈ K, Y i := by
      rw [mul_sum]
      exact sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    linarith only [ht,h K (filter_subset _ _)]
  have hp : ∑ i ∈ I, (Y i-X i) ≤
      ∑ i ∈ I, ((if s ≤ X i ∧ (1+c)*X i ≤ Y i ∧ Y i ≤ 2*A*X i then Y i-X i else 0) +
        ((if X i < s then Y i else 0) + (if 2*A*X i < Y i then Y i else 0) + c*X i)) := by
    refine sum_le_sum fun i hi => ?_
    have h₁ := hx i hi
    have h₂ := hy i hi
    have h₃ := mul_nonneg hc.le h₁
    split_ifs <;> grind
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    ← sum_filter,← mul_sum] at hp
  refine hp.trans (add_le_add le_rfl (add_le_add ?_ le_rfl))
  linarith only [hJ,hK]

theorem visit_surplus_lower (I : Finset ℕ) (X Y : ℕ → ℝ) (s A c : ℝ) :
    c * (∑ i ∈ surplusBlocks I X Y s A c, X i) ≤
      ∑ i ∈ surplusBlocks I X Y s A c, (Y i-X i) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  linarith only [(mem_filter.mp hi).2.2.1]

end OracleCount.GridCone
