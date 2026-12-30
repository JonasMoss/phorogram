module
public import GridCounts.StableVisitPower
public import GridCounts.StableVisitCoherence
import Mathlib.Tactic

/-! # Summing changes in count shares across nested scales

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of stages depends only on the target error and a total
count bound. Subdivision factors can be prescribed independently.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def visitStage (N : ℕ) (M : ℕ → ℕ) (i : ℕ) := N * ∏ k ∈ range i, M k

theorem visitStage_succ (N : ℕ) (M : ℕ → ℕ) (i : ℕ) :
    visitStage N M (i+1) = visitStage N M i * M i := by
  rw [visitStage,visitStage,prod_range_succ,mul_assoc]

theorem visitStage_dvd (N : ℕ) (M : ℕ → ℕ) (i : ℕ) : N ∣ visitStage N M i :=
  dvd_mul_right _ _

theorem visitStage_pos {N : ℕ} {M : ℕ → ℕ} (hN : 0 < N) (hM : ∀ i, 0 < M i) (i : ℕ) :
    0 < visitStage N M i :=
  Nat.mul_pos hN (prod_pos fun k _ => hM k)

theorem visitSpread_sum (b : ℝ) (N : ℕ) (M : ℕ → ℕ) (r : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m D : ℕ) :
    ∑ i ∈ range D, visitSpread b (visitStage N M i) (M i) r x j y m ≤ (m:ℝ) := by
  let g (i : ℕ) := visitPower b (visitStage N M i) r x j y m
  have he (i : ℕ) : visitSpread b (visitStage N M i) (M i) r x j y m = g i - g (i+1) := by
    unfold g
    rw [visitStage_succ,visitSpread_eq]
  simp_rw [he]
  rw [sum_range_sub']
  exact (sub_le_self _ (visitPower_nonneg ..)).trans (visitPower_le ..)

theorem visitSpread_small {D : ℕ} {I : Finset ℕ} {t J e η : ℝ} {m : ℕ}
    (b : ℝ) (N : ℕ) (M : ℕ → ℕ) (r : ℕ) (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ)
    (ht : 0 < t) (he : 0 < e) (hη : 0 < η) (hm : (m:ℝ) ≤ J*t)
    (hD : 2*J < (D:ℝ)*(e*η)) (hi : I ⊆ range D) (hi' : (D:ℝ) ≤ 2*I.card) :
    ∃ i ∈ I, visitSpread b (visitStage N M i) (M i) r x j y m ≤ e*t*η := by
  by_contra! hf
  have hv : ∑ _i ∈ I, e*t*η ≤ (m:ℝ) := by
    refine (sum_le_sum fun i h => (hf i h).le).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hi ?_).trans (visitSpread_sum b N M r x j y m D)
    exact fun i _ _ => visitSpread_nonneg ..
  rw [sum_const,nsmul_eq_mul] at hv
  have he' := hD.trans_le (mul_le_mul_of_nonneg_right hi' (mul_nonneg he.le hη.le))
  linarith only [hm,hv,mul_lt_mul_of_pos_right he' ht]

end OracleCount.GridCone
