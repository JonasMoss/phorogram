module

public import PseudoRegular.QuadRun
public import PseudoRegular.PhaseBoxes
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

open Finset
variable {m j : ℕ}

def ScanRun.onRow (r : ScanRun m j) (k : ℕ) : ℝ :=
  if r.i ≤ k ∧ k < r.i+r.q*r.w then 1 else 0

private theorem seg_sum {i t : ℕ} (ht : i+t ≤ m) :
    (∑ k ∈ range m, if i ≤ k ∧ k < i+t then (1:ℝ) else 0) = t := by
  rw [← sum_filter,show (range m).filter (fun k => i ≤ k ∧ k < i+t) = Finset.Ico i (i+t) by
    ext k; simp; omega]
  simp

theorem ScanRun.sum_onRow (r : ScanRun m j) :
    (∑ k ∈ range m, r.onRow k) = ↑(r.q*r.w) := seg_sum r.fit

theorem ScanRun.distance_eq (r s : ScanRun m j) (δ : ℝ) :
    r.distance s δ = ∑ k ∈ range m,
      lagEnergy k (fun d => r.rows δ k d - s.rows δ k d) :=
  lagMatrix_energy m (fun k d => r.rows δ k d - s.rows δ k d)

end OracleCount.PseudoRegular
