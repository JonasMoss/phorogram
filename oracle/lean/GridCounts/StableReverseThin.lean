module
public import GridCounts.StableBlockCover
import Mathlib.Tactic

/-! # Counting intervals with many thin bins

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Every thin bin lies in at most N+1 closed intervals of length N.
Double counting removes the dependence on N from the bound on starts.
-/

open Finset
@[expose] public section
namespace OracleCount.GridCone

theorem many_thin_le {U T : Finset ℕ} {N : ℕ} (hn : 0 < N)
    (h : ∀ i ∈ U, N ≤ 2*((Icc i (i+N) ∩ T).card)) : U.card ≤ 4*T.card := by
  have hsum : (∑ i ∈ U, (Icc i (i+N) ∩ T).card) ≤ T.card * (2*N) := by
    have he (i) : (Icc i (i+N) ∩ T).card =
        ∑ k ∈ T, if k ∈ Icc i (i+N) then 1 else (0:ℕ) := by
      rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm]
    simp_rw [he]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => ?_
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card (t := Icc (k-N) k) ?_).trans ?_
    · intro i hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hi).2
      exact mem_Icc.mpr ⟨by omega,hl⟩
    · rw [Nat.card_Icc]
      omega
  have hc := sum_le_sum h
  rw [sum_const,smul_eq_mul,← mul_sum] at hc
  exact Nat.le_of_mul_le_mul_right
    (hc.trans ((Nat.mul_le_mul_left 2 hsum).trans_eq (by ring))) hn

end OracleCount.GridCone
