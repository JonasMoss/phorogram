module

public import PseudoRegular.QuadRun
import Mathlib.Tactic

open Finset Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
variable {m j : ℕ}

/-- Squared matrix distances across two successive changes. -/
theorem ScanRun.distance_triangle (r s t : ScanRun m j) (δ : ℝ) :
    r.distance t δ ≤ 2*(r.distance s δ+s.distance t δ) := by
  unfold distance
  simp_rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  linarith [sq_nonneg (r.mat δ a b + t.mat δ a b - 2*s.mat δ a b)]

theorem ScanRun.distance_symm (r s : ScanRun m j) (δ : ℝ) :
    r.distance s δ = s.distance r δ := by
  unfold distance
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Convergence in the squared matrix distance implies pointwise convergence
of the centered Gaussian quadratic forms, for every input sequence. -/
theorem ScanRun.noise_limit (r : ScanRun m j) (δ : ℝ) (s : ℕ → ScanRun m j)
    (h : Tendsto (fun k => r.distance (s k) δ) atTop (𝓝 0)) (g : ℕ → ℝ) :
    Tendsto (fun k => (s k).noise δ g) atTop (𝓝 (r.noise δ g)) := by
  have hm (a b : Fin m) : Tendsto (fun k => (s k).mat δ a b) atTop (𝓝 (r.mat δ a b)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := h.sqrt
    rw [sqrt_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun k => dist_nonneg) (fun k => ?_)
    rw [dist_comm,Real.dist_eq]
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    unfold distance
    apply le_trans _ (single_le_sum (f := fun i => ∑ j, (r.mat δ i j - (s k).mat δ i j)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
    exact single_le_sum (f := fun j => (r.mat δ a j - (s k).mat δ a j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ b)
  simp_rw [← mat_value]
  unfold quadValue Matrix.mulVec dotProduct Matrix.trace
  refine Tendsto.sub (tendsto_finsetSum _ fun a _ => ?_) (tendsto_finsetSum _ fun a _ => hm a a)
  exact Tendsto.const_mul _ (tendsto_finsetSum _ fun b _ => (hm a b).mul_const _)

end OracleCount.PseudoRegular
