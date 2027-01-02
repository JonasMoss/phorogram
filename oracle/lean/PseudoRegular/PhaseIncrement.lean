module

public import PseudoRegular.PhaseMetric
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

variable {m j : ℕ}

theorem ScanRun.fine_tail (r s : ScanRun m j) {δ V u : ℝ} (hd : 0 < δ)
    (hv : 0 < V) (he : r.distance s δ ≤ V) (hu : 1 ≤ u) :
    gaussLaw.real {g | 4*√V*u ≤ r.noise δ g - s.noise δ g} ≤ exp (-u) := by
  let A := r.mat δ - s.mat δ
  have hh : A.IsHermitian := (lagMatrix_symm _ _).sub (lagMatrix_symm _ _)
  have hr (i) : ∑ k, |A i k| ≤ 10 := by
    refine (Finset.sum_le_sum (fun k _ => abs_sub (r.mat δ i k) (s.mat δ i k))).trans ?_
    rw [Finset.sum_add_distrib]
    linarith [r.row_bound hd i,s.row_bound hd i]
  have ht := quad_gaussian_min A hh (by norm_num : (0:ℝ) ≤ 10) hr hv he (zero_lt_one.trans_le hu)
  have h (g) : quadValue A g = r.noise δ g - s.noise δ g := by
    rw [← r.mat_value,← s.mat_value]
    simp only [quadValue,A,Matrix.sub_mulVec,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
      Matrix.trace_sub]
    ring
  refine (measureReal_mono ?_).trans ht
  intro g hg
  simp only [Set.mem_ofPred_eq,h,sqrt_mul hv.le] at hg ⊢
  have hu0 := zero_lt_one.trans_le hu
  have hl : √u ≤ u := sqrt_le_iff.mpr ⟨hu0.le,by nlinarith⟩
  linarith [mul_le_mul_of_nonneg_left hl (sqrt_nonneg V),
    mul_le_mul_of_nonneg_right (min_le_right (10:ℝ) (√V)) hu0.le]

end OracleCount.PseudoRegular
