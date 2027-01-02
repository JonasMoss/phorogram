module
public import GridCounts.StableTollPeakRate
import Mathlib.Tactic

/-! # A one-sided bound for rapid increases in prefix savings

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Discarding the marked starts controls the forward slope at all scales.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}

def tollSurges (G : ℕ → ℝ) (j : ℕ) (C : ℝ) :=
  (range j).filter fun i => ∃ k ≤ j, i ≤ k ∧ C*↑(k-i) < G k - G i

/-- One-sided maximal inequality. On every marked index the running
maximum of future savings, discounted back to the present, rises by C. -/
theorem tollSurges.bound (hm : ∀ i k, i ≤ k → k ≤ j → G i ≤ G k) (hC : 0 ≤ C) :
    C*((tollSurges G j C).card:ℝ) ≤ G j - G 0 := by
  choose! b hb using fun i (hi : i ≤ j) => tollPeak.exists G C hi
  let H (i : ℕ) := G (b i) - C*b i + C*i
  have h₀ (i : ℕ) (hi : i ≤ j) : G i ≤ H i := by
    unfold H
    linarith only [((hb i hi).2.2 i le_rfl hi).1]
  have hstep (i : ℕ) (hi : i < j) (hlt : i < b i) : C ≤ H (i+1)-H i := by
    have h := ((hb (i+1) hi).2.2 _ hlt (hb i hi.le).2.1).1
    unfold H
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [h]
  have ht : H j = G j := by
    have he := le_antisymm (hb j le_rfl).2.1 (hb j le_rfl).1
    simp [H,he]
  calc
    _ = ∑ _i ∈ tollSurges G j C, C := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ tollSurges G j C, (H (i+1)-H i) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi,k,hk,hik,h⟩ := mem_filter.mp hi
      have hij := mem_range.mp hi
      apply hstep i hij
      apply lt_of_le_of_ne (hb i hij.le).1
      intro he
      have h' := ((hb i hij.le).2.2 k hik hk).1
      rw [← he] at h'
      rw [Nat.cast_sub hik] at h
      linarith only [h,h']
    _ ≤ ∑ i ∈ range j, (H (i+1)-H i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro i hi _
      have hij := mem_range.mp hi
      rcases (hb i hij.le).1.eq_or_lt with he|he
      · apply sub_nonneg.mpr
        have he' : H i = G i := by simp [H,← he]
        rw [he']
        exact (hm i (i+1) i.le_succ hij).trans (h₀ _ hij)
      exact hC.trans (hstep i hij he)
    _ ≤ G j - G 0 := by
      rw [sum_range_sub,ht]
      exact sub_le_sub_left (h₀ _ (Nat.zero_le _)) _

end OracleCount.GridCone
