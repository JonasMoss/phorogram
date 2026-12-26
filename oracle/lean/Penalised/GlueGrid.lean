module
public import Penalised.ErrorGrid
public import Penalised.BoundaryBlocks
import Mathlib.Tactic

/-! Complete patch blocks and the cut family containing their endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {a b w : ℝ} {J : ℕ}

private theorem start_gap (a : ℝ) (J : ℕ) (hw : 0 < w) {i j : ℕ} (h : i < j) :
    gridStart a w J i + w*J ≤ gridStart a w J j := by
  have hi : (i : ℝ)+1 ≤ j := by exact_mod_cast h
  unfold gridStart
  linarith [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ w*J)]

theorem patchGrid_disjoint (hw : 0 < w) (i j : Fin (gridCount a b w J)) (hij : i ≠ j) :
    patchGrid a b w J i + w*J ≤ patchGrid a b w J j ∨
      patchGrid a b w J j + w*J ≤ patchGrid a b w J i :=
  (lt_or_gt_of_ne hij).imp (fun h => start_gap a J hw (i := i.val) (j := j.val) h)
    (fun h => start_gap a J hw (i := j.val) (j := i.val) h)

theorem gridStart_bounds (hab : a ≤ b) (hw : 0 < w) (hJ : 0 < J)
    {i : ℕ} (hi : i ≤ gridCount a b w J) :
    a ≤ gridStart a w J i ∧ gridStart a w J i ≤ b := by
  have hd : 0 < w*J := by positivity
  have h : (i:ℝ) ≤ (b-a)/(w*J) :=
    (Nat.cast_le.mpr hi).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hd.le))
  unfold gridStart
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(le_div_iff₀ hd).mp h]⟩

private theorem start_succ (a w : ℝ) (J i : ℕ) :
    gridStart a w J (i+1) = gridStart a w J i + w*J := by
  simp [gridStart,add_mul,add_assoc]

theorem patchGrid_bounds (hab : a ≤ b) (hw : 0 < w) (hJ : 0 < J)
    (i : Fin (gridCount a b w J)) :
    a ≤ patchGrid a b w J i ∧ patchGrid a b w J i + w*J ≤ b := by
  refine ⟨(gridStart_bounds hab hw hJ i.isLt.le).1,?_⟩
  rw [patchGrid, ← start_succ]
  exact (gridStart_bounds hab hw hJ (i := i.val+1) i.isLt).2

theorem patchGrid_cuts (hab : a ≤ b) (hw : 0 < w) (ha : w ≤ a) (hb : w ≤ 1-b)
    (hJ : 0 < J) :
    ∃ Z, BlockCuts w J Z ∧ ∀ i,
      patchGrid a b w J i ∈ Z ∧ patchGrid a b w J i + w*J ∈ Z := by
  let Z := (Finset.range (gridCount a b w J + 1)).image (gridStart a w J)
  refine ⟨Z,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hl,hr⟩ := gridStart_bounds hab hw hJ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact ⟨ha.trans hl,by linarith⟩
  · intro z hz y hy hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hne (congrArg _ h)) with h|h
    · apply le_abs.mpr
      right
      linarith [start_gap a J hw h]
    · apply le_abs.mpr
      left
      linarith [start_gap a J hw h]
  · intro i
    unfold patchGrid
    rw [← start_succ]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt i.isLt)),
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_lt_succ i.isLt))⟩

end OracleCount.Penalised.Local
