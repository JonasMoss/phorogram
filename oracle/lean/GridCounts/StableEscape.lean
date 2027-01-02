module
public import GridCounts.StableBoundedBoth
import Mathlib.Tactic

/-! # Repeated large discrepancies in an ordered stretch

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Divide an ordered stretch into N pieces of M bins each. Keep its
start only if a strict majority of the pieces leave the strip. The
number lost is at most twice the number of bounded starts, with no
factor depending on the number of pieces.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def escapeKnots (W : ℝ → ℝ) (h H : ℝ) (M N : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (y : ℕ → ℝ) (m : ℕ) :=
  (orderedKnots W h (N*M) x j y m).filter fun i =>
    2*((range N).filter fun v => i+v*M ∈ boundedStarts W H M x j y m).card < N

variable {k M N : ℕ} {u d h H a : ℝ} {E : Set (Path × Path)}

private theorem escape_loss (I T : Finset ℕ) (M : ℕ) (hn : 0 < N) :
    I.card ≤ (I.filter fun i => 2*((range N).filter fun v => i+v*M ∈ T).card < N).card +
      2*T.card := by
  let P := fun i => 2*((range N).filter fun v => i+v*M ∈ T).card < N
  let U := I.filter fun i => ¬ P i
  have h (v : ℕ) : (∑ i ∈ U, if i+v*M ∈ T then 1 else 0) ≤ T.card := by
    rw [sum_boole, Nat.cast_id]
    exact card_le_card_of_injOn (fun i => i+v*M)
      (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ e => Nat.add_right_cancel e)
  have hu : U.card*N ≤ 2*T.card*N := by
    calc
      _ = ∑ _i ∈ U, N := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ U, 2*(∑ v ∈ range N, if i+v*M ∈ T then 1 else 0) := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_boole,Nat.cast_id]
        exact le_of_not_gt (mem_filter.mp hi).2
      _ ≤ _ := by
        rw [← mul_sum,sum_comm]
        refine (Nat.mul_le_mul_left 2 (sum_le_sum (fun v _ => h v))).trans_eq ?_
        rw [sum_const,smul_eq_mul,card_range]
        ring
  exact (card_filter_add_card_filter_not P).symm.trans_le
    (Nat.add_le_add_left (Nat.le_of_mul_le_mul_right hu hn) _)

theorem escapeKnots_count (W : ℝ → ℝ) (h H : ℝ) (M : ℕ) (hn : 0 < N)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :
    let r := ((orderedKnots W h (N*M) x j y m).card:ℝ) -
      (escapeKnots W h H M N x j y m).card
    0 ≤ r ∧ r ≤ 2*((boundedStarts W H M x j y m).card:ℝ) := by
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (card_filter_le _ _)),sub_le_iff_le_add'.mpr ?_⟩
  have hc := (Nat.cast_le (α := ℝ)).mpr
    (escape_loss (orderedKnots W h (N*M) x j y m) (boundedStarts W H M x j y m) M hn)
  push_cast at hc
  exact hc

end OracleCount.GridCone
