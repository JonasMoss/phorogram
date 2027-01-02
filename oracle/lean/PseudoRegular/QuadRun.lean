module

public import PseudoRegular.QuadGaussian
public import PseudoRegular.QuadRow
public import PseudoRegular.QuadScan
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

variable {m j : ℕ}

theorem ScanRun.noise_continuous (r : ScanRun m j) (δ : ℝ) : Continuous (r.noise δ) := by
  rw [show r.noise δ = quadValue (r.mat δ) from (funext (r.mat_value δ)).symm]
  exact quadValue_continuous _

theorem ScanRun.noise_tail (r : ScanRun m j) {δ V u : ℝ} (hd : 0 < δ)
    (hv : 0 < V) (he : r.energy δ ≤ V) (hu : 0 < u) :
    gaussLaw.real {g | 2*√(V*u)+2*5*u ≤ r.noise δ g} ≤ exp (-u) := by
  have h := quad_gaussian (r.mat δ) (lagMatrix_symm _ _) (by norm_num : (0:ℝ) ≤ 5)
    (r.row_bound hd) hv ((r.mat_energy δ).le.trans he) hu
  simpa only [r.mat_value] using h

def ScanRun.distance (r s : ScanRun m j) (δ : ℝ) :=
  ∑ a, ∑ b, (r.mat δ a b - s.mat δ a b)^2


theorem ScanRun.noise_diff_tail (r s : ScanRun m j) {δ V u : ℝ} (hd : 0 < δ)
    (hv : 0 < V) (he : r.distance s δ ≤ V) (hu : 0 < u) :
    gaussLaw.real {g | 2*√(V*u)+2*10*u ≤ r.noise δ g - s.noise δ g} ≤ exp (-u) := by
  let A := r.mat δ - s.mat δ
  have hh : A.IsHermitian := (lagMatrix_symm _ _).sub (lagMatrix_symm _ _)
  have hr (i) : ∑ k, |A i k| ≤ 10 := by
    refine (Finset.sum_le_sum (fun k _ => abs_sub (r.mat δ i k) (s.mat δ i k))).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [r.row_bound hd i,s.row_bound hd i]
  have ht := quad_gaussian A hh (by norm_num : (0:ℝ) ≤ 10) hr hv he hu
  have h (g) : quadValue A g = r.noise δ g - s.noise δ g := by
    rw [← r.mat_value,← s.mat_value]
    simp only [quadValue,A,Matrix.sub_mulVec,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
      Matrix.trace_sub]
    ring
  simpa only [h] using ht

end OracleCount.PseudoRegular
