module
public import GridCounts.LocalGeometry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic

/-! # Smooth cutoffs for separated pilot scores

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Use a smooth
bump centered at each evaluation point. Its plateau contains the
smoothing interval, and its support stays away from the other window.
-/

open scoped ContDiff
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure LocalCutoff (ζ x : ℝ) (χ : ℝ → ℝ) : Prop where
  meas : Measurable χ
  bound : ∀ t, |χ t| ≤ 1
  near : ∀ t, |x-t| ≤ ζ/8 → χ t = 1
  far : ∀ t, ζ/4 ≤ |x-t| → χ t = 0

theorem smooth_local_cutoff {ζ : ℝ} (hz : 0 < ζ) (x : ℝ) :
    ∃ χ, LocalCutoff ζ x χ ∧ ContDiff ℝ ∞ χ := by
  let φ : ContDiffBump x := ⟨ζ/8,ζ/4,by positivity,by linarith⟩
  refine ⟨φ,⟨φ.continuous.measurable,?_,?_,?_⟩,φ.contDiff⟩
  · intro t
    rw [abs_of_nonneg φ.nonneg]
    exact φ.le_one
  · intro t ht
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_sub_comm]
    exact ht
  · intro t ht
    apply φ.zero_of_le_dist
    rw [Real.dist_eq,abs_sub_comm]
    exact ht

end OracleCount.GridCone
