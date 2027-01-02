module
public import GridCounts.WindowAdjacent
public import GridCounts.PathRate
import Mathlib.Tactic

/-! # The linear target and its slope error

For oracle/notes/ratio-one-general.md, §5, Step 1, (5.1). The
window oscillation and the truncation error together bound the
difference from the slope of the linear target in problem B.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def stepOmega (A : ℝ) (n : ℕ) := A*√(log (n:ℝ))/cubeTime n + 1/(n:ℝ)^10

def stepLine (f : ℝ → ℝ) (x s t : ℝ) := f x + s*(t-x)

theorem stepOmega_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 ≤ stepOmega A n := by
  unfold stepOmega cubeTime
  positivity

theorem stepOmega_tendsto (A : ℝ) : Tendsto (stepOmega A) atTop (𝓝 0) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs : Tendsto (fun n : ℕ => √(log (n:ℝ))/cubeTime n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => by unfold cubeTime; positivity) ?_
      (path_scale_tendsto 1)
    filter_upwards [(tendsto_log_atTop.comp hc).eventually_ge_atTop 1] with n hn
    change 1 ≤ log (n:ℝ) at hn
    refine div_le_div_of_nonneg_right ?_ (by unfold cubeTime; positivity)
    rw [one_mul]
    nlinarith [sq_sqrt (zero_le_one.trans hn)]
  have hp : Tendsto (fun n : ℕ => 1/(n:ℝ)^10) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp hc)
  unfold stepOmega
  simpa only [mul_div_assoc,mul_zero,add_zero] using (hs.const_mul A).add hp

theorem stepLine_deriv (f : ℝ → ℝ) (x s t : ℝ) : HasDerivAt (stepLine f x s) s t := by
  unfold stepLine
  simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const x).const_mul s).const_add (f x))

theorem step_line_slopes {g : ℝ → ℝ} (f : ℝ → ℝ) {x l r s D ω : ℝ}
    (hg : BoundedSlope l r D g) (hs : |s| ≤ D) (ho : 0 ≤ ω)
    (hclose : ∀ t ∈ Ioo l r, |deriv g t-s| ≤ ω) :
    BoundedSlope l r D (stepLine f x s) ∧ BoundedSlope l r ω (g-stepLine f x s) := by
  have hd : Differentiable ℝ (stepLine f x s) := fun t => (stepLine_deriv f x s t).differentiableAt
  have hq : BoundedSlope l r D (stepLine f x s) :=
    ⟨hg.nonneg,hd.continuous.continuousOn,hd.differentiableOn,fun t _ => by
      rw [(stepLine_deriv f x s t).deriv]; exact hs⟩
  refine ⟨hq,ho,hg.cont.sub hq.cont,hg.diff.sub hq.diff,?_⟩
  intro t ht
  have h₁ := (hg.diff.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  rw [(h₁.sub (stepLine_deriv f x s t)).deriv]
  exact hclose t ht

end OracleCount.GridCone
