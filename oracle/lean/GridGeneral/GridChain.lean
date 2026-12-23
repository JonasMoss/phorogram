module

public import GridGeneral.BlockLower
public import SharpRisk.GridStep

/-! # Grid partitions as chains of cells

A chain of cells on [k/G, (k+j)/G] is a partition of this interval with knots on the grid, and its
cost is n times its loss. So n times the smallest grid loss is at most the optimum over all G
cells, and the optimum is subadditive over blocks. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m G k : ℕ}

/-- The cost on a shifted window. -/
theorem cellCost_shift (f : ℝ → ℝ) (X : Fin n → ℝ) (G k l i j : ℕ) :
    cellCost f X ((k:ℝ)/G) (1/G) (l+i) (l+j) = cellCost f X (((k+l:ℕ):ℝ)/G) (1/G) i j := by
  simp only [cellCost, pt_grid, ← add_assoc]

/-- A least cost chain is a patch with knots on the grid. -/
theorem chain_patch (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G) (j : ℕ) (hj : k + j ≤ G) :
    ∃ C, Patch (OnGrid G) ((k:ℝ)/G) (pt ((k:ℝ)/G) (1/G) j) C ∧
      n * lossOf f X C = opt (cellCost f X ((k:ℝ)/G) (1/G)) j := by
  have hG' : (0:ℝ) < 1/G := by positivity
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨∅, by rw [pt_zero]; constructor <;> simp, by simp [lossOf, opt_zero]⟩
    · obtain ⟨i, hi, he⟩ := opt_eq (cellCost f X ((k:ℝ)/G) (1/G)) hj0
      obtain ⟨C, hC, hl⟩ := ih i hi (by omega)
      have hlt := pt_strict ((k:ℝ)/G) hG' hi
      have hs := Patch.singleton (allowed := OnGrid G) hlt ⟨k+i, by omega, pt_grid G k i⟩
        ⟨k+j, hj, pt_grid G k j⟩
      refine ⟨_, hC.append hs ((pt_zero _ _).symm.trans_le (pt_mono _ hG'.le (Nat.zero_le i)))
        hlt.le, ?_⟩
      rw [hC.lossOf_append hs, mul_add, hl, he, lossOf, Finset.sum_singleton, cellCost]

/-- The best grid histogram is at least as good as the best chain. -/
theorem gridLoss_le_opt (hf : Continuous f) (X : Fin n → ℝ) (hG : 0 < G) :
    n * gridLoss f X G ≤ opt (cellCost f X (((0:ℕ):ℝ)/G) (1/G)) G := by
  obtain ⟨C, hC, hl⟩ := chain_patch (k := 0) f X hG G (by omega)
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  rw [pt_grid, zero_add, div_self hG', Nat.cast_zero, zero_div] at hC
  have hP : PartitionOn (OnGrid G) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
  rw [← hl, ← hP.histLoss_cont X hf]
  exact mul_le_mul_of_nonneg_left (gridLoss_le f X hP) (Nat.cast_nonneg n)

/-- The optimum over consecutive blocks. -/
theorem opt_blocks (f : ℝ → ℝ) (X : Fin n → ℝ) (G m N : ℕ) :
    opt (cellCost f X (((0:ℕ):ℝ)/G) (1/G)) (N*m) ≤
      ∑ J ∈ Finset.range N, opt (cellCost f X (((J*m:ℕ):ℝ)/G) (1/G)) m := by
  induction N with
  | zero => simp [opt_zero]
  | succ N ih =>
    have h := opt_add (cellCost f X (((0:ℕ):ℝ)/G) (1/G)) (N*m) m
    simp only [cellCost_shift, zero_add] at h
    rw [Finset.sum_range_succ, Nat.succ_mul]
    linarith

/-- **Upper bound.** Complete blocks, and the r cells that remain. -/
theorem gridLoss_le_sum (hf : Continuous f) (X : Fin n → ℝ) (hG : 0 < G) {N r : ℕ}
    (h : N*m + r = G) :
    n * gridLoss f X G ≤ ∑ J ∈ Finset.range N, opt (cellCost f X (((J*m:ℕ):ℝ)/G) (1/G)) m +
      opt (cellCost f X (((N*m:ℕ):ℝ)/G) (1/G)) r := by
  refine (gridLoss_le_opt hf X hG).trans ?_
  have h1 := opt_add (cellCost f X (((0:ℕ):ℝ)/G) (1/G)) (N*m) r
  simp only [cellCost_shift, zero_add, h] at h1
  linarith [opt_blocks f X G m N]

/-- **Lower bound.** The complete blocks cost at most the loss of any grid histogram plus the end
errors. -/
theorem sum_le_gridLoss (hD : Dens f g) (X : Fin n → ℝ) (hG : 0 < G) (hm : 0 < m) {N : ℕ}
    (h : N*m ≤ G) : ∑ J ∈ Finset.range N, opt (cellCost f X (((J*m:ℕ):ℝ)/G) (1/G)) m ≤
      n * gridLoss f X G + ∑ J ∈ Finset.range N, endErr f X (((J*m:ℕ):ℝ)/G) (1/G) m := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have : Nonempty ↥(gridPartitions G) := ⟨⟨_, mem_gridPartitions.mpr (unit_partition hG)⟩⟩
  rw [← sub_le_iff_le_add, gridLoss, Real.mul_iInf_of_nonneg n.cast_nonneg]
  refine le_ciInf fun B => ?_
  have hB := mem_gridPartitions.mp B.2
  rw [sub_le_iff_le_add]
  let z (J : ℕ) : ℝ := ((J*m:ℕ):ℝ)/G
  have hz (J : ℕ) : pt (z J) (1/G) m = z (J+1) := by simp only [z, pt_grid, Nat.succ_mul]
  have hz01 (J : ℕ) (hJ : J ≤ N) : 0 ≤ z J ∧ z J ≤ 1 := by
    refine ⟨by positivity, (div_le_one hG').2 ?_⟩
    exact_mod_cast (Nat.mul_le_mul_right m hJ).trans h
  have hzm (J : ℕ) : z J ≤ z (J+1) := by
    simp only [z]; gcongr; omega
  -- the squared error on the first J blocks
  have hs (J : ℕ) (hJ : J ≤ N) :
      ∑ i ∈ Finset.range J, sqErr f X B (z i) (z (i+1)) = sqErr f X B 0 (z J) := by
    induction J with
    | zero => simp [z, sqErr]
    | succ J ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      exact sqErr_add hD.cont hB.free le_rfl (hz01 J (by omega)).1 (hzm J) (hz01 (J+1) hJ).2
  have h1 : ∀ J ∈ Finset.range N, opt (cellCost f X (z J) (1/G)) m ≤
      n * sqErr f X B (z J) (z (J+1)) + endErr f X (z J) (1/G) m := fun J hJ => by
    have h2 : (J+1)*m ≤ G := (Nat.mul_le_mul_right m (Finset.mem_range.1 hJ)).trans h
    rw [← hz]
    exact block_lower hD hG hB (by linarith [add_mul J 1 m]) hm
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs N le_rfl]
  gcongr
  exact sqErr_mono hD.cont hB.free le_rfl le_rfl (hz01 N le_rfl).1 (hz01 N le_rfl).2 le_rfl

end OracleCount.GridGeneral
