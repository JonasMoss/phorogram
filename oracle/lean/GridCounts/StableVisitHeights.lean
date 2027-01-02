module
public import GridCounts.PriceUnitLaw
public import GridCounts.StableVisitMove
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Grid heights as volume-preserving coordinates

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep every grid height except the fixed initial value. The change
from increments has unit lower triangular matrix, and a change of
heights telescopes under reconstruction.
-/

open MeasureTheory Finset
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitHeights {k : ℕ} (v : Fin k → ℝ) (i : Fin k) := gridPath v i.succ

private def heightMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

private theorem heightMatrix_det (k : ℕ) : (heightMatrix k).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [heightMatrix]
  intro i j hij
  change i < j at hij
  simp [heightMatrix,not_le.mpr hij]

private theorem visitHeights_eq (k : ℕ) :
    visitHeights (k:=k) = (heightMatrix k).mulVecLin := by
  funext v i
  have hs (n : Fin (k+1)) :
      gridPath v n = ∑ j, if j.val < n.val then v j else 0 := by
    induction n using Fin.induction with
    | zero => simp [gridPath]
    | succ l ih =>
      rw [gridPath,Fin.partialSum_succ,← gridPath,ih]
      have hl : v l = ∑ j, if j = l then v j else 0 := by simp
      conv_lhs => rhs; rw [hl]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Fin.val_castSucc,Fin.val_succ]
      split_ifs <;> simp <;> omega
  rw [visitHeights,hs,Matrix.mulVecLin_apply]
  simp [Matrix.mulVec,dotProduct,heightMatrix]

theorem visitHeights_preserving (k : ℕ) :
    MeasurePreserving (visitHeights (k:=k)) volume volume := by
  rw [visitHeights_eq]
  refine ⟨by fun_prop,?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [heightMatrix_det]; exact one_ne_zero)]
  simp [heightMatrix_det]

theorem visitHeights_bijective (k : ℕ) : Function.Bijective (visitHeights (k:=k)) := by
  rw [visitHeights_eq]
  have hi : Function.Injective (heightMatrix k).mulVecLin :=
    Matrix.mulVec_injective_of_det_ne_zero (by rw [heightMatrix_det]; exact one_ne_zero)
  exact ⟨hi,LinearMap.surjective_of_injective hi⟩

theorem visitHeights_move {k : ℕ} (v : Fin k → ℝ) (z : ℕ → ℝ)
    (hz : z 0 = 0) (i : Fin k) :
    visitHeights (visitMove v z) i = visitHeights v i + z (i.val+1) := by
  have h (n : Fin (k+1)) : gridPath (visitMove v z) n = gridPath v n + z n.val := by
    unfold gridPath
    induction n using Fin.induction with
    | zero => simp [hz]
    | succ l ih =>
      rw [Fin.partialSum_succ,Fin.partialSum_succ,ih,visitMove,Fin.val_succ,Fin.val_castSucc]
      ring
  exact h i.succ

end OracleCount.GridCone
