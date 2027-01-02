module

public import PseudoRegular.BrownianSegments
public import PseudoRegular.SegmentLaw
import Mathlib.Tactic

/-! # Rescaled bridges on deterministic windows -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

open scoped Real
open ContinuousMap

local notation "Path" => C(unitInterval, ℝ)

/-- Remove the linear interpolation from the starting value 0 to the final value. -/
def unitBridge (x : Path) : Path :=
  ⟨fun u => x u - u.val * x 1, by fun_prop⟩

theorem unitBridge_meas : Measurable unitBridge := by
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  exact (measurable_eval u).sub (measurable_const.mul (measurable_eval (1 : unitInterval)))

theorem unitBridge_smul (x : Path) (r : ℝ) : unitBridge (r • x) = r • unitBridge x := by
  ext u
  simp [unitBridge, smul_apply]
  ring

/-- The centered, unit-time and unit-variance bridge from the window [a,a+d]. -/
def bridgeWindow (h : IsBrownianReal W P) (a d : ℝ) (ω : Ω) : Path :=
  (√d)⁻¹ • unitBridge (windowMk h a d ω)

theorem bridgeWindow_meas (h : IsBrownianReal W P) (a d : ℝ) :
    Measurable (bridgeWindow h a d) :=
  (unitBridge_meas.comp (windowMk_meas h a d)).const_smul (√d)⁻¹

theorem bridgeWindow_law (h : IsBrownianReal W P) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    P.map (bridgeWindow h a d) = (P.map (brownianWindow W 0 1)).map unitBridge := by
  let g : Path → Path := fun x => (√d)⁻¹ • unitBridge x
  have hg : Measurable g := unitBridge_meas.const_smul (√d)⁻¹
  change P.map (g ∘ windowMk h a d) = _
  rw [← Measure.map_map hg (windowMk_meas _ _ _), windowMk_law h ha hd,
    Measure.map_map hg (by fun_prop)]
  congr 1
  funext x
  simp [g,unitBridge_smul,smul_smul,Real.sqrt_ne_zero'.mpr hd]

theorem bridgeWindow_ae (h : IsBrownianReal W P) (a d : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : unitInterval, bridgeWindow h a d ω u =
      (√d)⁻¹ * (W (a+d*u.val).toNNReal ω - W a.toNNReal ω -
        u.val * (W (a+d).toNNReal ω - W a.toNNReal ω)) := by
  filter_upwards [windowMk_ae h a d] with ω hw u
  simp [bridgeWindow, unitBridge, smul_apply, hw]

theorem bridgeWindow_interpolation (h : IsBrownianReal W P) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂P, ∀ u : unitInterval, W (a+d*u.val).toNNReal ω =
      (1-u.val) * W a.toNNReal ω + u.val * W (a+d).toNNReal ω +
      √d * bridgeWindow h a d ω u := by
  filter_upwards [bridgeWindow_ae h a d] with ω hw u
  rw [hw, mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr hd)]
  ring

theorem bridgeWindow_indep (h : IsBrownianReal W P) {ι : Type*} {a d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hs : ∀ i j, i ≠ j → a i + d i ≤ a j ∨ a j + d j ≤ a i) :
    iIndepFun (fun i => bridgeWindow h (a i) (d i)) P :=
  (windowMk_indep h hd hs).comp (fun i x => (√(d i))⁻¹ • unitBridge x)
    (fun i => unitBridge_meas.const_smul (√(d i))⁻¹)

end OracleCount.PseudoRegular
