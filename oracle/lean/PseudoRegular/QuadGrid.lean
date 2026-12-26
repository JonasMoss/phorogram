module

public import PseudoRegular.QuadTail
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Finset

/-- Lower triangular storage with lag zero on the diagonal. -/
def lagMatrix (m : ℕ) (F : ℕ → ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => F (max i.val j.val) (max i.val j.val - min i.val j.val)

theorem lagMatrix_symm (m : ℕ) (F : ℕ → ℕ → ℝ) : (lagMatrix m F).IsHermitian := by
  ext i j
  simp [lagMatrix,max_comm,min_comm]

variable {m j : ℕ}

def ScanRun.rows (r : ScanRun m j) (δ : ℝ) (k d : ℕ) :=
  if r.i ≤ k ∧ k < r.i+r.q*r.w then
    tent (scanWidth δ) d - lagBin r.w ((k-r.i)%r.w) d else 0

def ScanRun.mat (r : ScanRun m j) (δ : ℝ) := lagMatrix m (r.rows δ)

end OracleCount.PseudoRegular
