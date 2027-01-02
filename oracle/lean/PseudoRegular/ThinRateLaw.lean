module

public import PseudoRegular.ThinIntegral
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {W : ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ψ → ℝ}

/-- The integrated thinning cost per unit length is independent of the
choice of probability space and version of the Brownian motion. -/
theorem thinRate_eq (h : IsBrownianReal W P) (h' : IsBrownianReal B Q)
    (r : Bool) {N : ℝ} (hN : 0 < N) : thinRate W P r N = thinRate B Q r N := by
  have hm : P.map (windowMk h 0 N) = Q.map (windowMk h' 0 N) := by
    rw [windowMk_law h le_rfl hN,windowMk_law h' le_rfl hN]
    rw [window_unit_law h.toIsPreBrownianReal h'.toIsPreBrownianReal
      (brownianWindow_meas h 0 1) (brownianWindow_meas h' 0 1)
      (brownianWindow_unit h) (brownianWindow_unit h')]
  apply mul_left_cancel₀ hN.ne'
  rw [← thinCost_levelBlock_shift h r (le_refl (0:ℝ)) hN,
    ← thinCost_levelBlock_shift h' r (le_refl (0:ℝ)) hN,
    thinCost_levelBlock_integral h r le_rfl hN,thinCost_levelBlock_integral h' r le_rfl hN,hm]

theorem thinRate_tendsto_congr (h : IsBrownianReal W P) (h' : IsBrownianReal B Q)
    {r : Bool} {x : ℝ} (ht : Tendsto (thinRate W P r) atTop (𝓝 x)) :
    Tendsto (thinRate B Q r) atTop (𝓝 x) :=
  ht.congr' ((eventually_gt_atTop 0).mono fun _ hd => thinRate_eq h h' r hd)

end OracleCount.PseudoRegular
