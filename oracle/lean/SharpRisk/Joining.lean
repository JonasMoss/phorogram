module

public import SharpRisk.Scales
public import H1Counts.Local

/-! # Joining optimal mesh partitions of the blocks

The best mesh partitions of the blocks fit together to one partition of [0,1]. So the oracle
loss is at most the sum of the block optima, for every sample. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot
variable {f g : ℝ → ℝ} {n N m : ℕ}

/-- No bins on an interval of length zero. -/
theorem patch_empty (x : ℝ) : Patch (fun _ => True) x x ∅ := by
  constructor <;> simp

/-- A chain of cells is a partition of its interval, and its cost is the scaled loss. -/
theorem opt_patch (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (J j : ℕ) :
    ∃ C, Patch (fun _ => True) (node N m J 0) (node N m J j) C ∧
      n * lossOf f X C = opt (blockCost f X N m J) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨∅, patch_empty _, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (blockCost f X N m J) hj
      obtain ⟨C, hC, hl⟩ := ih i hi
      have hlt := node_strict hN hm J hi
      have hs := Patch.singleton (allowed := fun _ => True) hlt trivial trivial
      refine ⟨_, hC.append hs (node_mono N m J (Nat.zero_le i)) hlt.le, ?_⟩
      rw [hC.lossOf_append hs, mul_add, hl, he, lossOf, Finset.sum_singleton, blockCost]

/-- The first J blocks together. -/
theorem blocks_patch (f : ℝ → ℝ) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (J : ℕ) :
    ∃ C, Patch (fun _ => True) 0 ((J:ℝ)/N) C ∧
      n * lossOf f X C = ∑ i ∈ Finset.range J, blockOpt f X N m i := by
  induction J with
  | zero => exact ⟨∅, by simpa using patch_empty 0, by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C, hC, hl⟩ := ih
    obtain ⟨C', hC', hl'⟩ := opt_patch f X hN hm J m
    rw [node_first, node_end N J hm] at hC'
    have h1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (by positivity) h1, ?_⟩
    rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_range_succ, blockOpt]

/-- **Joining.** The oracle is at least as good as the best mesh partitions of all blocks. -/
theorem oracle_le_blocks {f g : ℝ → ℝ} (hD : Dens f g) {n : ℕ} (X : Fin n → ℝ) {N m : ℕ}
    (hN : 0 < N) (hm : 0 < m) :
    n * oracleLoss f X ≤ ∑ J ∈ Finset.range N, blockOpt f X N m J := by
  obtain ⟨C, hC, hl⟩ := blocks_patch f X hN hm N
  rw [div_self (by positivity : (N:ℝ) ≠ 0)] at hC
  have hP : FreePartition C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hl, ← hP.histLoss_cont X hD.cont]
  exact mul_le_mul_of_nonneg_left (oracleLoss_le f X hP) (Nat.cast_nonneg n)

end OracleCount.SharpRisk
